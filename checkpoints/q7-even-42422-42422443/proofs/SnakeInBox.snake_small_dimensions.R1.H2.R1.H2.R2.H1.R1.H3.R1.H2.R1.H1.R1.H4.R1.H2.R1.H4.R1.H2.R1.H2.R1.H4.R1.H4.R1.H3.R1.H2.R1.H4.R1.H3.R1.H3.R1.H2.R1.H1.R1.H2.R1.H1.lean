import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s29869 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457393) (lf 1044949476047650886) (lf 57349)) (node (lf 6509830173) (lf 1080943082922901520) (lf 6509830173) (lf 6509830173)) (node (lf 112713566560397) (lf 119853210615880) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846315731) (lf 7748542312855034740744) (lf 16846315731) (lf 16846315731))) (node (node (lf 9597722763) (lf 927831143905607708) (lf 9597722763) (lf 9597722763)) (node (lf 1581201) (lf 8855355975473992138780) (lf 1581201) (lf 1581201)) (node (lf 67626072694859) (lf 14966423564) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792889672658419772) (lf 9932865556) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 114908697059465) (lf 100066497855542) (lf 114908697059465) (lf 114908697059465)) (node (lf 4362543157) (lf 7527109350565335220276) (lf 4362543157) (lf 4362543157)) (node (lf 7852630117) (lf 15570108511) (lf 7852630117) (lf 7852630117)) (node (lf 3457287) (lf 111063828348996) (lf 3457287) (lf 3457287))) (node (node (lf 1515681) (lf 10939531350) (lf 1515681) (lf 1515681)) (node (lf 1613893) (lf 864793391090106426) (lf 1613893) (lf 1613893)) (node (lf 13429788191944845590604) (lf 1062972121699680338) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3260741) (lf 1044936275599523896) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1204363) (lf 3219847) (lf 127557308317788) (lf 1204363)) (node (lf 1368103) (lf 783712101901647900) (lf 1368103) (lf 1368103)) (node (lf 12322920488879339913230) (lf 9298140910026889052236) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104664461493) (lf 101164465455116) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9887797105876965343236) (lf 837765199141748782) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 6863008549520194945170) (lf 1080949680529866780) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 68725987057741) (lf 1004393986301149204) (lf 68725987057741) (lf 68725987057741)) (node (lf 1007735) (lf 1044916484390486036) (lf 1007735) (lf 1007735))) (node (node (lf 12013707411) (lf 1135009371618508858) (lf 12013707411) (lf 12013707411)) (node (lf 102816351084699) (lf 927840484519903284) (lf 102816351084699) (lf 102816351084699)) (node (lf 15638257863) (lf 1004411580500721714) (lf 15638257863) (lf 15638257863)) (node (lf 3326229) (lf 129755928952906) (lf 3326229) (lf 3326229))) (node (node (lf 14698373275) (lf 138549404860536) (lf 14698373275) (lf 14698373275)) (node (lf 98531217821732469624815622) (lf 9298239979323086733370) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584211051) (lf 6567707497755597504520) (lf 7584211051) (lf 7584211051)) (node (lf 3391821) (lf 8707773031077955321912) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10000375941) (lf 810737552788455440) (lf 10000375941) (lf 10000375941)) (node (lf 1333122668064718856) (lf 9297969746852769595420) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 114912791199888) (lf 9298239996915272777818) (lf 114912791199888) (lf 114912791199888)) (node (lf 66528306077753) (lf 828739303424589836) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13758472325) (lf 819754099167117364) (lf 13758472325) (lf 13758472325)) (node (lf 11363716799950966136852) (lf 7527109347266800336942) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 70925010313249) (lf 1099000914557960212) (lf 70925010313249) (lf 70925010313249)) (node (lf 1958111) (lf 13960036394) (lf 1958111) (lf 1958111))) (node (node (lf 10537312403) (lf 1080971125838446656) (lf 10537312403) (lf 10537312403)) (node (lf 68723839311925) (lf 9298140896832749518900) (lf 68723839311925) (lf 68723839311925)) (node (lf 8121032777) (lf 6376095804) (lf 8121032777) (lf 8121032777)) (node (lf 3309867) (lf 134156257230956) (lf 3309867) (lf 3309867))) (node (node (lf 88521223348365) (lf 7084333429808762830864) (lf 88521223348365) (lf 88521223348365)) (node (lf 50033081294923) (lf 927847082126590016) (lf 50033081294923) (lf 50033081294923)) (node (lf 8855513644349823500462) (lf 9127559176) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3539287) (lf 1062957271447273532) (lf 3539287) (lf 3539287)))) (node (node (node (lf 11208417415) (lf 89619862323216) (lf 11208417415) (lf 11208417415)) (node (lf 61026049810471) (lf 864776896133988380) (lf 61026049810471) (lf 61026049810471)) (node (lf 2007251) (lf 828737104602660872) (lf 2007251) (lf 2007251)) (node (lf 16980599003) (lf 909804096717406220) (lf 16980599003) (lf 16980599003))) (node (node (lf 11745222795) (lf 98966986227764) (lf 11745222795) (lf 11745222795)) (node (lf 101717107957927) (lf 927837188803641390) (lf 101717107957927) (lf 101717107957927)) (node (lf 1876163) (lf 13289119814) (lf 1876163) (lf 1876163)) (node (lf 17249050817) (lf 13960151096) (lf 17249050817) (lf 17249050817))) (node (node (lf 1237127) (lf 138549404860488) (lf 1237127) (lf 1237127)) (node (lf 11806492703664705601592) (lf 1080963973643829302) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16846266603) (lf 122609506795594) (lf 16846266603) (lf 16846266603)) (node (lf 3506491) (lf 93464662868010) (lf 3506491) (lf 3506491))) (node (node (lf 1319063) (lf 819734303461523472) (lf 1319063) (lf 1319063)) (node (lf 51132458688581) (lf 9298239982621621616704) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175177937) (lf 882780298319200264) (lf 16175177937) (lf 16175177937)) (node (lf 3162467) (lf 891820484533469252) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 155659) (lf 3178869) (lf 1062958370959097926) (lf 155659)) (node (lf 1319069) (lf 918813495263854608) (lf 1319069) (lf 1319069)) (node (lf 130306155323533) (lf 131948912312392) (lf 130306155323533) (lf 130306155323533)) (node (lf 66528306159669) (lf 1044949471886901256) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 11476787339) (lf 89620667432988) (lf 11476787339) (lf 11476787339)) (node (lf 131954281660560) (lf 927827291588378652) (lf 131954281660560) (lf 131954281660560)) (node (lf 138003407790235) (lf 1004413776973873164) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105067245805) (lf 8560036929110215540756) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14026940557) (lf 864793393975787578) (lf 14026940557) (lf 14026940557)) (node (lf 106115288719541) (lf 837768494790950964) (lf 106115288719541) (lf 106115288719541)) (node (lf 16443580645) (lf 15839518828) (lf 16443580645) (lf 16443580645)) (node (lf 3293453) (lf 129755526299716) (lf 3293453) (lf 3293453))) (node (node (lf 1946378259) (lf 119857706958938) (lf 1946378259) (lf 1946378259)) (node (lf 11953940559313576148996) (lf 102261024423994) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 139104127639757) (lf 129749620613212) (lf 139104127639757) (lf 139104127639757)) (node (lf 3211591) (lf 7453367412465659838520) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597587) (lf 3506557) (lf 1099005866386817128) (lf 1597587)) (node (lf 127005875364007) (lf 8855220867485170778140) (lf 127005875364007) (lf 127005875364007)) (node (lf 131405666967751) (lf 1080976068808933452) (lf 131405666967751) (lf 131405666967751)) (node (lf 2023543) (lf 13959790604) (lf 2023543) (lf 2023543))) (node (node (lf 86321394720907) (lf 107214061240366) (lf 86321394720907) (lf 86321394720907)) (node (lf 8929061901273685835922) (lf 6862999539014284247086) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12839492374438441861196) (lf 122605479100436) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 115457138689183988937637950) (lf 11140562982) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12013756563) (lf 918841539252813888) (lf 12013756563) (lf 12013756563)) (node (lf 855786745484361882) (lf 1135006070465953844) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16577781959) (lf 1004411580903374904) (lf 16577781959) (lf 16577781959)) (node (lf 3522845) (lf 15570960488) (lf 3522845) (lf 3522845))) (node (node (lf 33537319477269) (lf 6715317483540607893520) (lf 33537319477269) (lf 33537319477269)) (node (lf 113263053914246) (lf 105558888218688) (lf 113263053914246) (lf 113263053914246)) (node (lf 7449960527) (lf 666607517815701512) (lf 7449960527) (lf 7449960527)) (node (lf 3457359) (lf 1098992670636671032) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1105927) (lf 864780748316999696) (lf 1105927) (lf 1105927)) (node (lf 10994736881380117200906) (lf 8855256896282189807644) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 131955422757008) (lf 138546787582048) (lf 131955422757008) (lf 131955422757008)) (node (lf 13872496543863466164280) (lf 909804095509331980) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1140973579) (lf 878307492533633076) (lf 1140973579) (lf 1140973579)) (node (lf 134702591025301) (lf 7527136368864564609070) (lf 134702591025301) (lf 134702591025301)) (node (lf 12987084341976450695200) (lf 11409285162) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105473) (lf 101167015591986) (lf 2105473) (lf 2105473))) (node (node (lf 12147990677) (lf 1135012670153392192) (lf 12147990677) (lf 12147990677)) (node (lf 11658900734477227950108) (lf 1080962874669400116) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 131957033582820) (lf 1004411581708681284) (lf 131957033582820) (lf 131957033582820)) (node (lf 3522863) (lf 7453250308979743342630) (lf 3522863) (lf 3522863))) (node (node (lf 87971467575436) (lf 6715425569931664982032) (lf 87971467575436) (lf 87971467575436)) (node (lf 99739700883462732043010058) (lf 981890277923536960) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1657386792662171752) (lf 747672311108517896) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3178845) (lf 114362765885500) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1122313) (lf 783715955829489692) (lf 1122313) (lf 1122313)) (node (lf 11142328850567594819598) (lf 864776898415689756) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16443400341) (lf 1004411577682149384) (lf 16443400341) (lf 16443400341)) (node (lf 16846250203) (lf 1062963870664851468) (lf 16846250203) (lf 16846250203))) (node (node (lf 13892968591) (lf 837769597188259894) (lf 13892968591) (lf 13892968591)) (node (lf 135801968418983) (lf 1135002771931267118) (lf 135801968418983) (lf 135801968418983)) (node (lf 1892547) (lf 13556768842) (lf 1892547) (lf 1892547)) (node (lf 3187075) (lf 129754720993336) (lf 3187075) (lf 3187075))) (node (node (lf 12416376981) (lf 112161125564492) (lf 12416376981) (lf 12416376981)) (node (lf 12953526433) (lf 927841586850152502) (lf 12953526433) (lf 12953526433)) (node (lf 16040943787) (lf 111057050501194) (lf 16040943787) (lf 16040943787)) (node (lf 3326269) (lf 936857585553293354) (lf 3326269) (lf 3326269))) (node (node (lf 1269911) (lf 7527109330774125920272) (lf 1269911) (lf 1269911)) (node (lf 51132458688525) (lf 981896874993221704) (lf 51132458688525) (lf 51132458688525)) (node (lf 9445818464107210014928) (lf 1044909887320457224) (lf 9445818464107210014928) (lf 9445818464107210014928)) (node (lf 3342691) (lf 909834883042984004) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 114362766032970) (lf 1138821)) (node (lf 1581217) (lf 1080943082923098128) (lf 1581217) (lf 1581217)) (node (lf 8707800064226900869260) (lf 1135039055815114824) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13724936103172250681444) (lf 1044909887320719368) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13624500363) (lf 89620667629596) (lf 13624500363) (lf 13624500363)) (node (lf 92487031301390908245950482) (lf 1134992876326535196) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1126021967331803290) (lf 76972190040076) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 140754468946164) (lf 7305793440084505690132) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 1204243) (lf 918836589504331834) (lf 1204243) (lf 1204243)) (node (lf 105565532897460) (lf 7600923348458071916596) (lf 105565532897460) (lf 105565532897460)) (node (lf 16443547845) (lf 1004413778718703654) (lf 16443547845) (lf 16443547845)) (node (lf 3440913) (lf 13288308806) (lf 3440913) (lf 3440913))) (node (node (lf 10537361555) (lf 131952334995552) (lf 10537361555) (lf 10537361555)) (node (lf 1026932878448541828) (lf 918836585008037946) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 139104396091597) (lf 76974940848136) (lf 139104396091597) (lf 139104396091597)) (node (lf 3457353) (lf 8707746009480191049784) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1409359877) (lf 3441023) (lf 1409359877) (lf 1409359877)) (node (lf 1035923583015338118) (lf 7084360458003596869660) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8781650092566125297806) (lf 113257751511118) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8121147447) (lf 129751768203276) (lf 8121147447) (lf 8121147447))) (node (node (lf 13758472331) (lf 95668451147822) (lf 13758472331) (lf 13758472331)) (node (lf 64325255864371) (lf 810743596881182766) (lf 64325255864371) (lf 64325255864371)) (node (lf 12839492374438441746460) (lf 114359142178836) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 2105567) (lf 115459861659686) (lf 2105567) (lf 2105567))) (node (node (lf 1220629) (lf 107215269314624) (lf 1220629) (lf 1220629)) (node (lf 9224227823600260169882) (lf 918833288083767348) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1908841) (lf 122607895281720) (lf 1908841) (lf 1908841)) (node (lf 3522847) (lf 127557442535506) (lf 3522847) (lf 3522847))) (node (node (lf 51129237020685) (lf 7526974222785304559632) (lf 51129237020685) (lf 51129237020685)) (node (lf 57729259987013) (lf 105561169920064) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175194343) (lf 97865662087176) (lf 16175194343) (lf 16175194343)) (node (lf 3195219) (lf 1098979471933538360) (lf 3195219) (lf 3195219)))) (node (node (node (lf 4765048839) (lf 918823943845543952) (lf 4765048839) (lf 4765048839)) (node (lf 15772115115) (lf 7527109337371195686940) (lf 15772115115) (lf 15772115115)) (node (lf 12470404365078690807826) (lf 1004379691844468744) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8389615731) (lf 7305793435686459179020) (lf 8389615731) (lf 8389615731))) (node (node (lf 5301723147) (lf 927848737702264884) (lf 5301723147) (lf 5301723147)) (node (lf 1098979476296319124) (lf 864786794020339758) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 827459) (lf 12819300408) (lf 827459) (lf 827459)) (node (lf 8658067521) (lf 13960101938) (lf 8658067521) (lf 8658067521))) (node (node (lf 1482901) (lf 119859854393416) (lf 1482901) (lf 1482901)) (node (lf 516151) (lf 864791188845625398) (lf 516151) (lf 516151)) (node (lf 1925227) (lf 107758515617860) (lf 1925227) (lf 1925227)) (node (lf 3326259) (lf 7453286337776762372134) (lf 3326259) (lf 3326259))) (node (node (lf 270351) (lf 7527082309176361648144) (lf 270351) (lf 270351)) (node (lf 129206509478091) (lf 981890278326222912) (lf 129206509478091) (lf 129206509478091)) (node (lf 132507192107241) (lf 801715506637062152) (lf 132507192107241) (lf 132507192107241)) (node (lf 3318163) (lf 13959397436) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205138888510980100) (lf 819744752848519196) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11745419407) (lf 981870486714122268) (lf 11745419407) (lf 11745419407)) (node (lf 16443285653) (lf 74773166784520) (lf 16443285653) (lf 16443285653)) (node (lf 2072701) (lf 97866467393556) (lf 2072701) (lf 2072701))) (node (node (lf 18143082815497) (lf 918834390481076278) (lf 18143082815497) (lf 18143082815497)) (node (lf 9076653869361651826838) (lf 7084369478396991160372) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925283) (lf 1827024) (lf 1925283) (lf 1925283)) (node (lf 3252619) (lf 13556596796) (lf 3252619) (lf 3252619))) (node (node (lf 1515671) (lf 112163273244748) (lf 1515671) (lf 1515671)) (node (lf 565315) (lf 1135007169977778230) (lf 565315) (lf 565315)) (node (lf 9224444023324234301610) (lf 122609641062482) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440961) (lf 1044932977064640562) (lf 3440961) (lf 3440961))) (node (node (lf 1237135) (lf 9297996761853464100880) (lf 1237135) (lf 1237135)) (node (lf 59928551661581) (lf 1135019264605519944) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986896947) (lf 8707745983091911983112) (lf 7986896947) (lf 7986896947)) (node (lf 3244397) (lf 1062963874422947908) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1138823) (lf 3473785) (lf 8560235117180634153034) (lf 1138823)) (node (lf 417827) (lf 9298239956233342550032) (lf 417827) (lf 417827)) (node (lf 1695823) (lf 981896874993303628) (lf 1695823) (lf 1695823)) (node (lf 13724936103172250566708) (lf 7231790286609372577804) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 15944059559941) (lf 810743601377476654) (lf 15944059559941) (lf 15944059559941)) (node (lf 133602945179827) (lf 9298140883638609985564) (lf 133602945179827) (lf 133602945179827)) (node (lf 53332555816989) (lf 12819005460) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056891) (lf 936859783100186644) (lf 1056891) (lf 1056891))) (node (node (lf 3422773267) (lf 107214866743354) (lf 3422773267) (lf 3422773267)) (node (lf 32439015923739) (lf 8855301945472603127860) (lf 32439015923739) (lf 32439015923739)) (node (lf 7047274535) (lf 1062940778773078054) (lf 7047274535) (lf 7047274535)) (node (lf 3178773) (lf 13960298570) (lf 3178773) (lf 3178773))) (node (node (lf 12550627475) (lf 138549404860512) (lf 12550627475) (lf 12550627475)) (node (lf 56630687883271) (lf 9298140900131284402234) (lf 56630687883271) (lf 56630687883271)) (node (lf 15906676941) (lf 936825697433911304) (lf 15906676941) (lf 15906676941)) (node (lf 3244363) (lf 8560181064089500958776) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630683653) (lf 13087211555) (lf 4630683653) (lf 4630683653)) (node (lf 7046897703) (lf 8043591149838238384156) (lf 7046897703) (lf 7046897703)) (node (lf 114912858316945) (lf 1080983764853325914) (lf 114912858316945) (lf 114912858316945)) (node (lf 16577781943) (lf 801717703512834060) (lf 16577781943) (lf 16577781943))) (node (node (lf 112710479126669) (lf 95668451344430) (lf 112710479126669) (lf 112710479126669)) (node (lf 33538930286613) (lf 7084369475098456277038) (lf 33538930286613) (lf 33538930286613)) (node (lf 778327) (lf 122605479362580) (lf 778327) (lf 778327)) (node (lf 2056415) (lf 134151559610406) (lf 2056415) (lf 2056415))) (node (node (lf 1243022086335799314) (lf 105564055797824) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 33539064504349) (lf 98962489655348) (lf 33539064504349) (lf 33539064504349)) (node (lf 7584161893) (lf 111057050353724) (lf 7584161893) (lf 7584161893)) (node (lf 3522857) (lf 15838576732) (lf 3522857) (lf 3522857))) (node (node (lf 85837127537679366701088780) (lf 8855139796094808195088) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12101532526851584983048) (lf 918839883542921280) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16040943791) (lf 108860778528776) (lf 16040943791) (lf 16040943791)) (node (lf 3342675) (lf 909834881834975292) (lf 3342675) (lf 3342675)))) (node (node (node (lf 11208302727) (lf 981874338628845584) (lf 11208302727) (lf 11208302727)) (node (lf 1941645) (lf 9297996768450533867548) (lf 1941645) (lf 1941645)) (node (lf 14698569875) (lf 12818907144) (lf 14698569875) (lf 14698569875)) (node (lf 8255266907) (lf 8560172032700990390284) (lf 8255266907) (lf 8255266907))) (node (node (lf 9731956875) (lf 98966986031156) (lf 9731956875) (lf 9731956875)) (node (lf 31339772796967) (lf 1135002771931070510) (lf 31339772796967) (lf 31339772796967)) (node (lf 106994141370981130044981282) (lf 1826876) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657969249) (lf 12348522552) (lf 8657969249) (lf 8657969249))) (node (node (lf 5838659603) (lf 131948912115747) (lf 5838659603) (lf 5838659603)) (node (lf 1564855) (lf 8855301946572114755638) (lf 1564855) (lf 1564855)) (node (lf 8255266891) (lf 1004418178912763974) (lf 8255266891) (lf 8255266891)) (node (lf 3506487) (lf 91265639612454) (lf 3506487) (lf 3506487))) (node (node (lf 188431) (lf 8855247882485865283600) (lf 188431) (lf 188431)) (node (lf 8634004080183119200394) (lf 1080969471202164800) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507057856721) (lf 936849886690082824) (lf 132507057856721) (lf 132507057856721)) (node (lf 3473761) (lf 127550328897596) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1138699) (lf 878307490923020316) (lf 1138699) (lf 1138699)) (node (lf 1433745) (lf 1134992876326420508) (lf 1433745) (lf 1433745)) (node (lf 12618104422856248573974) (lf 1099000913752653832) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727329366077) (lf 108861583835156) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1224996691971784712) (lf 100066497658934) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 3825655861) (lf 819754096281436212) (lf 3825655861) (lf 3825655861)) (node (lf 1876069) (lf 1564764) (lf 1876069) (lf 1876069)) (node (lf 3326211) (lf 15570108476) (lf 3326211) (lf 3326211))) (node (node (lf 1220745) (lf 113262784872526) (lf 1220745) (lf 1220745)) (node (lf 1614019) (lf 7600923351756606799930) (lf 1614019) (lf 1614019)) (node (lf 110016824881924623630630988) (lf 129756331606111) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3547567) (lf 882806686598266936) (lf 3547567) (lf 3547567))) (node (node (lf 8191210140627507527822) (lf 8855301925681393827856) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 114912724082885) (lf 113257751363656) (lf 114912724082885) (lf 114912724082885)) (node (lf 16846332147) (lf 891787499184635912) (lf 16846332147) (lf 16846332147)) (node (lf 3285391) (lf 8707908145663846449220) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 90117) (lf 3482023) (lf 1062963874557165638) (lf 90117)) (node (lf 4362346513) (lf 79172890853392) (lf 4362346513) (lf 4362346513)) (node (lf 130305886871693) (lf 1080983764853276744) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846315699) (lf 909801897694150664) (lf 16846315699) (lf 16846315699))) (node (node (lf 10403029131) (lf 89620667351068) (lf 10403029131) (lf 10403029131)) (node (lf 1974465) (lf 918820093944234012) (lf 1974465) (lf 1974465)) (node (lf 104576584825608357357895706) (lf 882782499154460684) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658288700) (lf 127553281785876) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14026940559) (lf 107214598504502) (lf 14026940559) (lf 14026940559)) (node (lf 66524816023605) (lf 837768492509249588) (lf 66524816023605) (lf 66524816023605)) (node (lf 7315693637) (lf 15571083368) (lf 7315693637) (lf 7315693637)) (node (lf 3211529) (lf 13960249412) (lf 3211529) (lf 3211529))) (node (node (lf 1515657) (lf 13087014998) (lf 1515657) (lf 1515657)) (node (lf 11953940561512800755778) (lf 9298023806540972556346) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 13429788193594314358860) (lf 1098993770618060882) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3293509) (lf 1062950674377441336) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1335435) (lf 3375485) (lf 129756331606108) (lf 1335435)) (node (lf 3691372583) (lf 7527055294175667142684) (lf 3691372583) (lf 3691372583)) (node (lf 114912858300615) (lf 1080976068271931468) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980549813) (lf 9395732492) (lf 16980549813) (lf 16980549813))) (node (node (lf 9887797112474236461066) (lf 864786796906020910) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 8929061901273753084066) (lf 9298239962830412316700) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 53332555702301) (lf 1004396185324437524) (lf 53332555702301) (lf 53332555702301)) (node (lf 1007727) (lf 93469628776486) (lf 1007727) (lf 1007727))) (node (node (lf 14161191059) (lf 105564055601216) (lf 14161191059) (lf 14161191059)) (node (lf 138001260109995) (lf 98962489540660) (lf 138001260109995) (lf 138001260109995)) (node (lf 15638257831) (lf 122609506598962) (lf 15638257831) (lf 15638257831)) (node (lf 3391773) (lf 134153975529546) (lf 3391773) (lf 3391773))) (node (node (lf 8043618171440365453450) (lf 138551552344184) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98531217821735768159698950) (lf 1135009369001230394) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584211047) (lf 666607515668217864) (lf 7584211047) (lf 7584211047)) (node (lf 3359055) (lf 114361558073400) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13221601413) (lf 878300893047848976) (lf 13221601413) (lf 13221601413)) (node (lf 162734700691464) (lf 7084369465202851627036) (lf 162734700691464) (lf 162734700691464)) (node (lf 1080978823360118928) (lf 1135026961187274842) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 13872528070710259515496) (lf 8560117989505461846028) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 13758603405) (lf 837768497676632116) (lf 13758603405) (lf 13758603405)) (node (lf 101716973740181) (lf 7600896323561772761134) (lf 101716973740181) (lf 101716973740181)) (node (lf 1585337444088922204) (lf 12819152934) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 1958079) (lf 115460130095146) (lf 1958079) (lf 1958079))) (node (node (lf 12147925139) (lf 105561169854499) (lf 12147925139) (lf 12147925139)) (node (lf 68723839311901) (lf 1080962874132398132) (lf 68723839311901) (lf 68723839311901)) (node (lf 108807751488355205487820872) (lf 127556167467068) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3326251) (lf 6567806593440074252326) (lf 3326251) (lf 3326251))) (node (node (lf 720662262378037388) (lf 783705504831881232) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 58829979623499) (lf 927847082797678656) (lf 58829979623499) (lf 58829979623499)) (node (lf 1974385) (lf 127552476479496) (lf 1974385) (lf 1974385)) (node (lf 3359067) (lf 114362497417276) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13355901063) (lf 107212048367632) (lf 13355901063) (lf 13355901063)) (node (lf 11142112669538808283150) (lf 8043645193033766928412) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1728661) (lf 105012487749640) (lf 1728661) (lf 1728661)) (node (lf 16980598971) (lf 8707773006888699510796) (lf 16980598971) (lf 16980598971))) (node (node (lf 13892706443) (lf 107214464286772) (lf 13892706443) (lf 13892706443)) (node (lf 135802102669491) (lf 981880384332185646) (lf 135802102669491) (lf 135802102669491)) (node (lf 1876131) (lf 13288333382) (lf 1876131) (lf 1876131)) (node (lf 17248952513) (lf 115461069619256) (lf 17248952513) (lf 17248952513))) (node (node (lf 1499287) (lf 138551552344136) (lf 1499287) (lf 1499287)) (node (lf 96718788228421268288241696) (lf 100063611781174) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906726091) (lf 945866978798223434) (lf 15906726091) (lf 15906726091)) (node (lf 3522875) (lf 1044928579018129450) (lf 3522875) (lf 3522875))) (node (node (lf 1319055) (lf 819734305072136208) (lf 1319055) (lf 1319055)) (node (lf 59928551710789) (lf 1135012667536113728) (lf 59928551710789) (lf 59928551710789)) (node (lf 17248952553) (lf 891787497708158984) (lf 17248952553) (lf 17248952553)) (node (lf 3228003) (lf 8707755023276515573828) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 286739) (lf 3228021) (lf 8707908146763358076998) (lf 286739)) (node (lf 10805813393) (lf 9298077826646756917264) (lf 10805813393) (lf 10805813393)) (node (lf 130305886822541) (lf 8053850184) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727597867109) (lf 1062963870396416008) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 13624270987) (lf 107212853477404) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 9298086840443081441308) (lf 1466419) (lf 1466419)) (node (lf 1126021967331868874) (lf 114358605307916) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 141304224719085) (lf 8560117993903508357140) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14026940553) (lf 878307492936286266) (lf 14026940553) (lf 14026940553)) (node (lf 12416639157) (lf 9297996781644673400884) (lf 12416639157) (lf 12416639157)) (node (lf 15638241477) (lf 16376127604) (lf 15638241477) (lf 15638241477)) (node (lf 3326221) (lf 134153572876356) (lf 3326221) (lf 3326221))) (node (node (lf 3959660571) (lf 119859854442586) (lf 3959660571) (lf 3959660571)) (node (lf 11953940561512599404548) (lf 1080966172667084858) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16980484331) (lf 134155384815708) (lf 16980484331) (lf 16980484331)) (node (lf 3260743) (lf 936856486981173304) (lf 3260743) (lf 3260743)))) (node (node (node (lf 7158066364012550996100) (lf 3539325) (lf 1099008065410072684) (lf 7158066364012550996100)) (node (lf 127005875298439) (lf 783712105122873372) (lf 127005875298439) (lf 127005875298439)) (node (lf 114912858267791) (lf 1135019264605880396) (lf 114912858267791) (lf 114912858267791)) (node (lf 8121147507) (lf 115458116829196) (lf 8121147507) (lf 8121147507))) (node (node (lf 9731940491) (lf 918829992434565166) (lf 9731940491) (lf 9731940491)) (node (lf 1482805) (lf 7084360467899201519662) (lf 1482805) (lf 1482805)) (node (lf 12839366271999406604316) (lf 1004410478975811604) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 2105595) (lf 107763280150566) (lf 2105595) (lf 2105595))) (node (node (lf 14161240211) (lf 927847087293972544) (lf 14161240211) (lf 14161240211)) (node (lf 1126004372998078634) (lf 8043699249423435006004) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16577781927) (lf 909828286174543928) (lf 16577781927) (lf 16577781927)) (node (lf 3359007) (lf 15839395948) (lf 3359007) (lf 3359007))) (node (node (lf 51129505521677) (lf 6862891436130552741904) (lf 51129505521677) (lf 51129505521677)) (node (lf 1035941177349128326) (lf 981890277923422272) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449927727) (lf 8559955857719852957704) (lf 7449927727) (lf 7449927727)) (node (lf 3490127) (lf 8560235107285029503032) (lf 3490127) (lf 3490127)))) (node (node (node (lf 2617319431) (lf 864770297789153296) (lf 2617319431) (lf 2617319431)) (node (lf 12550791339) (lf 819740902141902876) (lf 12550791339) (lf 12550791339)) (node (lf 1728595) (lf 1135039055815180400) (lf 1728595) (lf 1728595)) (node (lf 13872528070710259417144) (lf 114358605021196) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1140973575) (lf 107214463893556) (lf 1140973575) (lf 1140973575)) (node (lf 101167217918100) (lf 864786791738638382) (lf 101167217918100) (lf 101167217918100)) (node (lf 1585337444088922144) (lf 14966669354) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 8658067577) (lf 11945869362) (lf 8658067577) (lf 8658067577))) (node (node (lf 1286293) (lf 1135014321366990912) (lf 1286293) (lf 1286293)) (node (lf 11658900736126696718364) (lf 9298239976024551850036) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 15638249700) (lf 1004413780731969604) (lf 15638249700) (lf 15638249700)) (node (lf 3162419) (lf 8707628905994274553894) (lf 3162419) (lf 3162419))) (node (node (lf 86321998758028) (lf 6862999522521609830416) (lf 86321998758028) (lf 86321998758028)) (node (lf 99740291179273090748661770) (lf 105559559422016) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1657395039200723052) (lf 8560036922513145774088) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3244381) (lf 111056849027132) (lf 3244381) (lf 3244381)))) (node (node (node (lf 1140924423) (lf 878297595318222876) (lf 1140924423) (lf 1140924423)) (node (lf 11745452199) (lf 9298023790048298139676) (lf 11745452199) (lf 11745452199)) (node (lf 2007237) (lf 1004413776705437704) (lf 2007237) (lf 2007237)) (node (lf 16846250171) (lf 1044912086343974924) (lf 16846250171) (lf 16846250171))) (node (node (lf 7600842263877932630150) (lf 864791194952532022) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7010591510958326464662) (lf 1080959576134516782) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892515) (lf 14966931530) (lf 1892515) (lf 1892515)) (node (lf 3195139) (lf 134152767569976) (lf 3195139) (lf 3195139))) (node (node (lf 1237141) (lf 112163273048140) (lf 1237141) (lf 1237141)) (node (lf 17248559289) (lf 100062001283126) (lf 17248559289) (lf 17248559289)) (node (lf 16846250187) (lf 1062972121162809418) (lf 16846250187) (lf 16846250187)) (node (lf 3350935) (lf 1062963872678117418) (lf 3350935) (lf 3350935))) (node (node (lf 1269903) (lf 837748701971038224) (lf 1269903) (lf 1269903)) (node (lf 59928551710733) (lf 112156629106760) (lf 59928551710733) (lf 59928551710733)) (node (lf 1990771) (lf 7305793433487435923464) (lf 1990771) (lf 1990771)) (node (lf 3211625) (lf 8707773037675025088580) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1204357) (lf 3375481) (lf 1044949476316086346) (lf 1204357)) (node (lf 1335331) (lf 79172891050000) (lf 1335331) (lf 1335331)) (node (lf 1062963875027697804) (lf 138546787582024) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 13724936103172250681396) (lf 8707908112678497615880) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 7453250302387237781643) (lf 107212853674012) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 92487031319405306755432466) (lf 981870487116922908) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9224371956382669815962) (lf 1062926485121916940) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 140754468946156) (lf 882786896999645204) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 3422724115) (lf 927843788759089210) (lf 3422724115) (lf 3422724115)) (node (lf 1531963) (lf 864790090273521716) (lf 1531963) (lf 1531963)) (node (lf 1099008067021611204) (lf 114360350138406) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3457297) (lf 127556637229126) (lf 3457297) (lf 3457297))) (node (node (lf 10537361547) (lf 131954482479200) (lf 10537361547) (lf 10537361547)) (node (lf 1630279) (lf 8855355991966666555450) (lf 1630279) (lf 1630279)) (node (lf 16980517101) (lf 630578718649188360) (lf 16980517101) (lf 16980517101)) (node (lf 3490121) (lf 7453376419664914595896) (lf 3490121) (lf 3490121)))) (node (node (node (lf 4630585349) (lf 3473791) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981061849222) (lf 810733699665920028) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8781650092566125265038) (lf 1135020364117311566) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7986798647) (lf 134149814779916) (lf 7986798647) (lf 7986798647))) (node (node (lf 86321394720901) (lf 107214061436974) (lf 86321394720901) (lf 86321394720901)) (node (lf 33538661834773) (lf 8855247898978539700270) (lf 33538661834773) (lf 33538661834773)) (node (lf 1826911) (lf 122609506353172) (lf 1826911) (lf 1826911)) (node (lf 2105535) (lf 11140825126) (lf 2105535) (lf 2105535))) (node (node (lf 29139004465171) (lf 981890282822516800) (lf 29139004465171) (lf 29139004465171)) (node (lf 35738222026805) (lf 9298077846437966217268) (lf 35738222026805) (lf 35738222026805)) (node (lf 62129454243913) (lf 1044940129259290680) (lf 62129454243913) (lf 62129454243913)) (node (lf 3424553) (lf 129756465823826) (lf 3424553) (lf 3424553))) (node (node (lf 51131384569877) (lf 702640712478588944) (lf 51131384569877) (lf 51131384569877)) (node (lf 40136939708425) (lf 1135012667535720512) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194319) (lf 101164197019656) (lf 16175194319) (lf 16175194319)) (node (lf 3227987) (lf 8707908139066776682552) (lf 3227987) (lf 3227987)))) (node (node (node (lf 79187223900077411688054791) (lf 918841536031588368) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 8633913991695749628042) (lf 837755299040804892) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12470512451469747699730) (lf 666607518017028104) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8389615723) (lf 7453367388276404027404) (lf 8389615723) (lf 8389615723))) (node (node (lf 3154239495) (lf 107214464008244) (lf 3154239495) (lf 3154239495)) (node (lf 134152566751380) (lf 95663954657326) (lf 134152566751380) (lf 134152566751380)) (node (lf 876647) (lf 14966784056) (lf 876647) (lf 876647)) (node (lf 8658034801) (lf 115460666966066) (lf 8658034801) (lf 8658034801))) (node (node (lf 10537312389) (lf 6443040803) (lf 10537312389) (lf 10537312389)) (node (lf 516143) (lf 7527136373262611120182) (lf 516143) (lf 516143)) (node (lf 7315742795) (lf 1062972120760156228) (lf 7315742795) (lf 7315742795)) (node (lf 3424565) (lf 936846590168416294) (lf 3424565) (lf 3424565))) (node (node (lf 516129) (lf 7600869285471334072336) (lf 516129) (lf 516129)) (node (lf 113813212455051) (lf 8855419045659984740416) (lf 113813212455051) (lf 113813212455051)) (node (lf 16175194349) (lf 828737102253850632) (lf 16175194349) (lf 16175194349)) (node (lf 3375457) (lf 127557308317756) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9731907719) (lf 878301993364799516) (lf 9731907719) (lf 9731907719)) (node (lf 16040452263) (lf 85768350007324) (lf 16040452263) (lf 16040452263)) (node (lf 134154513055892) (lf 122604674056200) (lf 134154513055892) (lf 134154513055892)) (node (lf 68727732084845) (lf 101165002326036) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10035172900632860393480) (lf 107214598225974) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 9076653868811560468630) (lf 819754093060210740) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990851) (lf 14094426194) (lf 1990851) (lf 1990851)) (node (lf 3285391) (lf 1703996) (lf 3285391) (lf 3285391))) (node (node (lf 12416458901) (lf 1135019267223158860) (lf 12416458901) (lf 12416458901)) (node (lf 581699) (lf 1080963974181027894) (lf 581699) (lf 581699)) (node (lf 1941613) (lf 13959422044) (lf 1941613) (lf 1941613)) (node (lf 3473729) (lf 882803389674061874) (lf 3473729) (lf 3473729))) (node (node (lf 1564823) (lf 864770298124697616) (lf 1564823) (lf 1564823)) (node (lf 59929625468941) (lf 981897974504865864) (lf 59929625468941) (lf 59929625468941)) (node (lf 8255332403) (lf 9002893888271801679880) (lf 8255332403) (lf 8255332403)) (node (lf 3260781) (lf 945863680062013508) (lf 3260781) (lf 3260781))))) (node (node (node (node (lf 1204359) (lf 3506553) (lf 1062960569982353482) (lf 1204359)) (node (lf 1368227) (lf 6641611578635998052380) (lf 1368227) (lf 1368227)) (node (lf 43435743043599) (lf 112156629188684) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980549875) (lf 936830095748923404) (lf 16980549875) (lf 16980549875))) (node (node (lf 42333143965709) (lf 878300895061114926) (lf 42333143965709) (lf 42333143965709)) (node (lf 102816485367955) (lf 1080949679992864796) (lf 102816485367955) (lf 102816485367955)) (node (lf 68725718605901) (lf 9932890132) (lf 68725718605901) (lf 68725718605901)) (node (lf 1056887) (lf 114359142154260) (lf 1056887) (lf 1056887))) (node (node (lf 5570256915) (lf 1080966176089964602) (lf 5570256915) (lf 5570256915)) (node (lf 67623924949035) (lf 864790092555223092) (lf 67623924949035) (lf 67623924949035)) (node (lf 6912794663) (lf 1004418177033715754) (lf 6912794663) (lf 6912794663)) (node (lf 3227925) (lf 115462277578826) (lf 3227925) (lf 3227925))) (node (node (lf 14698111123) (lf 138551552344160) (lf 14698111123) (lf 14698111123)) (node (lf 98531217821735768226848834) (lf 102262635233338) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16980484301) (lf 630578720796672008) (lf 16980484301) (lf 16980484301)) (node (lf 3260747) (lf 8707755016679445807160) (lf 3260747) (lf 3260747)))) (node (node (node (lf 9463472261) (lf 734172510832263184) (lf 9463472261) (lf 9463472261)) (node (lf 7046750217) (lf 810733701276532764) (lf 7046750217) (lf 7046750217)) (node (lf 132505178595473) (lf 119854821277786) (lf 132505178595473) (lf 132505178595473)) (node (lf 135805928259766) (lf 7231952416195958210572) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 13758505101) (lf 107214061633582) (lf 13758505101) (lf 13758505101)) (node (lf 64325524332597) (lf 819750794525327406) (lf 64325524332597) (lf 64325524332597)) (node (lf 778319) (lf 1044916484390510612) (lf 778319) (lf 778319)) (node (lf 2056383) (lf 101166478721066) (lf 2056383) (lf 2056383))) (node (node (lf 1243022085866012676) (lf 105559559266368) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 68723570860085) (lf 98964100268084) (lf 68723570860085) (lf 68723570860085)) (node (lf 66528037642313) (lf 13959422012) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162411) (lf 16375513180) (lf 3162411) (lf 3162411))) (node (node (lf 85837127663781805736280084) (lf 702640714760290320) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1477237857281687560) (lf 8855355995265201438784) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16040911055) (lf 111059801817096) (lf 16040911055) (lf 16040911055)) (node (lf 3359063) (lf 114362363183164) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13355786375) (lf 981891930814890000) (lf 13355786375) (lf 13355786375)) (node (lf 15839084684) (lf 864776895194464284) (lf 15839084684) (lf 15839084684)) (node (lf 16309182611) (lf 9127583752) (lf 16309182611) (lf 16309182611)) (node (lf 8255135803) (lf 8707745985290935238668) (lf 8255135803) (lf 8255135803))) (node (node (lf 9731956871) (lf 107214464090164) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730989123407855654) (lf 918829987938271278) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1892581) (lf 13154902084) (lf 1892581) (lf 1892581)) (node (lf 8657969217) (lf 107764488110136) (lf 8657969217) (lf 8657969217))) (node (node (lf 5838659591) (lf 131948912115779) (lf 5838659591) (lf 5838659591)) (node (lf 1564847) (lf 864791192066850870) (lf 1564847) (lf 1564847)) (node (lf 7181262891) (lf 108858027245638) (lf 7181262891) (lf 7181262891)) (node (lf 3522871) (lf 1044926379994873894) (lf 3522871) (lf 3522871))) (node (node (lf 778255) (lf 810727105817378832) (lf 778255) (lf 778255)) (node (lf 8634058123378647646346) (lf 105561170116672) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175177961) (lf 828737104401334280) (lf 16175177961) (lf 16175177961)) (node (lf 3490145) (lf 1062977062656868412) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2885787659) (lf 89620667236380) (lf 2885787659) (lf 2885787659)) (node (lf 1974447) (lf 918820091662532636) (lf 1974447) (lf 1974447)) (node (lf 1794139) (lf 666609717040283660) (lf 1794139) (lf 1794139)) (node (lf 68727329235005) (lf 111060607123476) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1224996691971768328) (lf 107214598307894) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 4362543159) (lf 9297978767246163886132) (lf 4362543159) (lf 4362543159)) (node (lf 7315726437) (lf 778332) (lf 7315726437) (lf 7315726437)) (node (lf 3482023) (lf 15838576700) (lf 3482023) (lf 3482023))) (node (node (lf 1515669) (lf 1135020368882270286) (lf 1515669) (lf 1515669)) (node (lf 1630403) (lf 864793388808405050) (lf 1630403) (lf 1630403)) (node (lf 13429788193594314408036) (lf 129757339058284) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3178821) (lf 891813885987225656) (lf 3178821) (lf 3178821))) (node (node (lf 1318945) (lf 864770301345923088) (lf 1318945) (lf 1318945)) (node (lf 130306155323595) (lf 119852807929928) (lf 130306155323595) (lf 130306155323595)) (node (lf 16443662515) (lf 8560181037701221892104) (lf 16443662515) (lf 16443662515)) (node (lf 3375473) (lf 9003056050843736145988) (lf 3375473) (lf 3375473)))))) (node (node (node (node (node (lf 155653) (lf 3506545) (lf 1098992671576195142) (lf 155653)) (node (lf 6509830161) (lf 1134986279256653840) (lf 6509830161) (lf 6509830161)) (node (lf 130306155323589) (lf 119854821228616) (lf 130306155323589) (lf 130306155323589)) (node (lf 16309182643) (lf 945870280084570120) (lf 16309182643) (lf 16309182643))) (node (node (lf 11476770955) (lf 107212853395484) (lf 11476770955) (lf 11476770955)) (node (lf 1974417) (lf 9298077833243826683932) (lf 1974417) (lf 1974417)) (node (lf 120410684874907) (lf 1004410478438940684) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672121417788) (lf 129752305074196) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 9731940489) (lf 1135007172595253302) (lf 9731940489) (lf 9731940489)) (node (lf 8120639541) (lf 837768493180338228) (lf 8120639541) (lf 8120639541)) (node (lf 7852564549) (lf 15839256684) (lf 7852564549) (lf 7852564549)) (node (lf 3178765) (lf 13154091076) (lf 3178765) (lf 3178765))) (node (node (lf 828750302433935496) (lf 13087211606) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 11953832472922519257092) (lf 918836583665827898) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 139104396091627) (lf 127556167467100) (lf 139104396091627) (lf 139104396091627)) (node (lf 3342661) (lf 1098979471933276216) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597579) (lf 3391869) (lf 134154378182748) (lf 1597579)) (node (lf 56628003266567) (lf 7600842270470639566876) (lf 56628003266567) (lf 56628003266567)) (node (lf 131405666967755) (lf 112158239883340) (lf 131405666967755) (lf 131405666967755)) (node (lf 16443547829) (lf 107761535320076) (lf 16443547829) (lf 16443547829))) (node (node (lf 9887797112474035109892) (lf 878307492130979886) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 8929043885775664726162) (lf 1134992876326813724) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 68725987057693) (lf 1004400583371014164) (lf 68725987057693) (lf 68725987057693)) (node (lf 974959) (lf 97867675353126) (lf 974959) (lf 974959))) (node (node (lf 12013723795) (lf 107215269199936) (lf 12013723795) (lf 12013723795)) (node (lf 138001260109979) (lf 1080962874132201524) (lf 138001260109979) (lf 138001260109979)) (node (lf 16040911047) (lf 105015708975160) (lf 16040911047) (lf 16040911047)) (node (lf 3473693) (lf 14094565458) (lf 3473693) (lf 3473693))) (node (node (lf 1286173) (lf 6420169578360718196752) (lf 1286173) (lf 1286173)) (node (lf 127007486173319) (lf 918839882200711232) (lf 127007486173319) (lf 127007486173319)) (node (lf 7584211023) (lf 7231790284410349322248) (lf 7584211023) (lf 7584211023)) (node (lf 3408207) (lf 1044949475108126776) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13221666949) (lf 819744752043212816) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 819740898920677404) (lf 1400875) (lf 1400875)) (node (lf 1080978823360118928) (lf 131949449314400) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 113643749955258445950943288) (lf 8707691942095406694412) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 7526974222789667537028) (lf 878304193998700596) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 134702591025331) (lf 837765194645454894) (lf 134702591025331) (lf 134702591025331)) (node (lf 1585320401457348640) (lf 14966636582) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 1827007) (lf 11409260586) (lf 1827007) (lf 1827007))) (node (node (lf 1220755) (lf 105564055994432) (lf 1220755) (lf 1220755)) (node (lf 68723570810909) (lf 98964100350004) (lf 68723570810909) (lf 68723570810909)) (node (lf 131957033582820) (lf 129757338239036) (lf 131957033582820) (lf 131957033582820)) (node (lf 3359023) (lf 765703200144965670) (lf 3359023) (lf 3359023))) (node (node (lf 720662262378037388) (lf 783705506442493968) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 58829979639883) (lf 927847084408291392) (lf 58829979639883) (lf 58829979639883)) (node (lf 13577380161132323242088) (lf 129751499767816) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3391835) (lf 108857825738812) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13356032135) (lf 1134996725959720976) (lf 13356032135) (lf 13356032135)) (node (lf 11142328850567594852390) (lf 864776896805077020) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16443400389) (lf 1004410478170505224) (lf 16443400389) (lf 16443400389)) (node (lf 16846315739) (lf 114358605283340) (lf 16846315739) (lf 16846315739))) (node (node (lf 11745222791) (lf 1135006073083625524) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669479) (lf 1080959575597514798) (lf 135802102669479) (lf 135802102669479)) (node (lf 1925351) (lf 14966898758) (lf 1925351) (lf 1925351)) (node (lf 141304157569216) (lf 12348784696) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 12282159251) (lf 112161125482572) (lf 12282159251) (lf 12282159251)) (node (lf 11806492703664705601568) (lf 918834385984782390) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15906726059) (lf 1004418179181199434) (lf 15906726059) (lf 15906726059)) (node (lf 3277117) (lf 936856486041649194) (lf 3277117) (lf 3277117))) (node (node (lf 1564833) (lf 7084387473004291375120) (lf 1564833) (lf 1564833)) (node (lf 42336231399437) (lf 927853678659469384) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175145169) (lf 114358336585736) (lf 16175145169) (lf 16175145169)) (node (lf 3260771) (lf 9002902928456405270596) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277173) (lf 9003056051943247773766) (lf 77978150488493595035746308)) (node (lf 12953329821) (lf 981863890047156240) (lf 12953329821) (lf 12953329821)) (node (lf 1062963875027697860) (lf 138546787385416) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 68727597867061) (lf 1098992667415445512) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11476885643) (lf 1080953531236483100) (lf 11476885643) (lf 11476885643)) (node (lf 32439284441139) (lf 981870486714236956) (lf 32439284441139) (lf 32439284441139)) (node (lf 999919527894007962) (lf 122609506287628) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1153060609606975724) (lf 114359141892116) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14027071633) (lf 102265520717882) (lf 14027071633) (lf 14027071633)) (node (lf 12953526455) (lf 864790089333997620) (lf 12953526455) (lf 12953526455)) (node (lf 16443613413) (lf 16375513183) (lf 16443613413) (lf 16443613413)) (node (lf 3375377) (lf 13960265798) (lf 3375377) (lf 3375377))) (node (node (lf 6107144219) (lf 119859854639194) (lf 6107144219) (lf 6107144219)) (node (lf 15369609413) (lf 102262635036730) (lf 15369609413) (lf 15369609413)) (node (lf 15906726093) (lf 1099008066416705644) (lf 15906726093) (lf 15906726093)) (node (lf 3375433) (lf 882806688208945208) (lf 3375433) (lf 3375433)))) (node (node (node (lf 1089541) (lf 3359103) (lf 1062977062656868444) (lf 1089541)) (node (lf 819750800901554310) (lf 6715425576528734748700) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8781650092566125297862) (lf 113256140816462) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121147495) (lf 9395994636) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537246859) (lf 107214061355054) (lf 10537246859) (lf 10537246859)) (node (lf 33538930286643) (lf 810743595270570030) (lf 33538930286643) (lf 33538930286643)) (node (lf 12839492374438441861148) (lf 1004411578487455764) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2105591) (lf 111061815083046) (lf 2105591) (lf 2105591))) (node (node (lf 14161436819) (lf 927848738507571264) (lf 14161436819) (lf 14161436819)) (node (lf 1126004372998078618) (lf 918833286473154612) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15503777959) (lf 114361558097976) (lf 15503777959) (lf 15503777959)) (node (lf 3473695) (lf 16376266868) (lf 3473695) (lf 3473695))) (node (node (lf 51131384602653) (lf 7084252365015470014480) (lf 51131384602653) (lf 51131384602653)) (node (lf 126457193447558) (lf 105559559307328) (lf 126457193447558) (lf 126457193447558)) (node (lf 7449731119) (lf 91268592222216) (lf 7449731119) (lf 7449731119)) (node (lf 3539279) (lf 1044936275599786040) (lf 3539279) (lf 3539279)))) (node (node (node (lf 4764803079) (lf 878307490117713936) (lf 4764803079) (lf 4764803079)) (node (lf 15772016811) (lf 7084387479601361141788) (lf 15772016811) (lf 15772016811)) (node (lf 50033618214931) (lf 122605479125012) (lf 50033618214931) (lf 50033618214931)) (node (lf 13872528070710125199416) (lf 1044912086343712780) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 3154255887) (lf 918833290969448500) (lf 3154255887) (lf 3154255887)) (node (lf 134152768102578) (lf 864786792409727022) (lf 134152768102578) (lf 134152768102578)) (node (lf 876645) (lf 12819251250) (lf 876645) (lf 876645)) (node (lf 8658067569) (lf 107764085456946) (lf 8658067569) (lf 8658067569))) (node (node (lf 12147925125) (lf 112163272884296) (lf 12147925125) (lf 12147925125)) (node (lf 532543) (lf 1135006070466347060) (lf 532543) (lf 532543)) (node (lf 16108036326) (lf 114362363404356) (lf 16108036326) (lf 16108036326)) (node (lf 3227955) (lf 801731997163995174) (lf 3227955) (lf 3227955))) (node (node (lf 87971467526284) (lf 7084360451406527102992) (lf 87971467526284) (lf 87971467526284)) (node (lf 99740291233316286277107722) (lf 1080969471202082880) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1657395039200723048) (lf 936842190108573704) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3277149) (lf 1044946171204288572) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1140924421) (lf 810737553593761820) (lf 1140924421) (lf 1140924421)) (node (lf 11745452175) (lf 918820090991411228) (lf 11745452175) (lf 11745452175)) (node (lf 1613973) (lf 122609506254856) (lf 1613973) (lf 1613973)) (node (lf 16846119099) (lf 1062926485121892364) (lf 16846119099) (lf 16846119099))) (node (node (lf 1187857) (lf 100066497462326) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925158) (lf 1135002771931463726) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990891) (lf 1704127) (lf 1990891) (lf 1990891)) (node (lf 3219847) (lf 13153894460) (lf 3219847) (lf 3219847))) (node (node (lf 12416376969) (lf 1080976071694614604) (lf 12416376969) (lf 12416376969)) (node (lf 1153027620231119008) (lf 1080963973644025910) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16846250155) (lf 1099000918181838922) (lf 16846250155) (lf 16846250155)) (node (lf 3375425) (lf 936849889508655154) (lf 3375425) (lf 3375425))) (node (node (lf 1564827) (lf 8855274904083629555728) (lf 1564827) (lf 1564827)) (node (lf 59929625468997) (lf 1080976068271767624) (lf 59929625468997) (lf 59929625468997)) (node (lf 7852679251) (lf 936856483759947784) (lf 7852679251) (lf 7852679251)) (node (lf 3506539) (lf 114362363379780) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 1062963874825601098) (lf 1335429)) (node (lf 319523) (lf 1134986279256850448) (lf 319523) (lf 319523)) (node (lf 1062962225558880396) (lf 8043708269816829296716) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13724918087124272316468) (lf 9003056017858387312648) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1155085) (lf 1134996726765027356) (lf 1155085) (lf 1155085)) (node (lf 102816619602099) (lf 8855419025868775440412) (lf 102816619602099) (lf 102816619602099)) (node (lf 53332555817037) (lf 1062972117002059788) (lf 53332555817037) (lf 53332555817037)) (node (lf 139105000128748) (lf 8560172037099036901396) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 5570207763) (lf 981886984287633466) (lf 5570207763) (lf 5570207763)) (node (lf 33539064487979) (lf 8043645206227906461748) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892455) (lf 91265841201190) (lf 1892455) (lf 1892455)) (node (lf 3490065) (lf 129755660517446) (lf 3490065) (lf 3490065))) (node (node (lf 12550643867) (lf 10939727968) (lf 12550643867) (lf 12550643867)) (node (lf 47834058006599) (lf 918836586618650682) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175177933) (lf 7231754255613330292744) (lf 16175177933) (lf 16175177933)) (node (lf 3539273) (lf 936857586492817464) (lf 3539273) (lf 3539273)))) (node (node (node (lf 1409392645) (lf 3506559) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 7527082315773431414812) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8781650092016033906830) (lf 119853210615894) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986667575) (lf 747674507984289804) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731940485) (lf 1080959579020197934) (lf 9731940485) (lf 9731940485)) (node (lf 64325524299827) (lf 810743598491795502) (lf 64325524299827) (lf 64325524299827)) (node (lf 794719) (lf 1004418175557320724) (lf 794719) (lf 794719)) (node (lf 2056439) (lf 127554489745446) (lf 2056439) (lf 2056439))) (node (node (lf 10182836931262867980292) (lf 981891934036115520) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35738222026781) (lf 927840485727911988) (lf 35738222026781) (lf 35738222026781)) (node (lf 7584161895) (lf 1062950674377728056) (lf 7584161895) (lf 7584161895)) (node (lf 3457321) (lf 134154512400466) (lf 3457321) (lf 3457321))) (node (node (lf 51131384569869) (lf 8043483056850111528976) (lf 51131384569869) (lf 51131384569869)) (node (lf 57729259986953) (lf 7600977398250670227520) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175194287) (lf 9127297032) (lf 16175194287) (lf 16175194287)) (node (lf 3277139) (lf 9003074058645175894072) (lf 3277139) (lf 3277139)))) (node (node (node (lf 9597689991) (lf 89619862044688) (lf 9597689991) (lf 9597689991)) (node (lf 1400973) (lf 8855274910680699322396) (lf 1400973) (lf 1400973)) (node (lf 12470512453668770955282) (lf 1004384089891045384) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8389615707) (lf 936856484028383244) (lf 8389615707) (lf 8389615707))) (node (node (lf 5301723143) (lf 981883685752750132) (lf 5301723143) (lf 5301723143)) (node (lf 134152768102548) (lf 1080959575597318190) (lf 134152768102548) (lf 134152768102548)) (node (lf 942187) (lf 1564732) (lf 942187) (lf 942187)) (node (lf 8658034785) (lf 127555295051826) (lf 8658034785) (lf 8658034785))) (node (node (lf 12147990677) (lf 6443040835) (lf 12147990677) (lf 12147990677)) (node (lf 1581247) (lf 7600923349557583544374) (lf 1581247) (lf 1581247)) (node (lf 7315742763) (lf 1004413780866187334) (lf 7315742763) (lf 7315742763)) (node (lf 3359031) (lf 8707664934791293583398) (lf 3359031) (lf 3359031))) (node (node (lf 778273) (lf 8043591143241168617488) (lf 778273) (lf 778273)) (node (lf 8634058124478226456770) (lf 981890279936835648) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16175194345) (lf 7231952413996934955016) (lf 16175194345) (lf 16175194345)) (node (lf 3408225) (lf 129756331606076) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9731907717) (lf 837759151358033948) (lf 9731907717) (lf 9731907717)) (node (lf 8781505959233624260750) (lf 1080949679992668188) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12618104422856248672326) (lf 1044909887320743944) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 68727732019261) (lf 9932603412) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1224988445433233416) (lf 981884785264377910) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1515577) (lf 7527091336166825705524) (lf 1515577) (lf 1515577)) (node (lf 1990819) (lf 14093639762) (lf 1990819) (lf 1990819)) (node (lf 3293443) (lf 14093533244) (lf 3293443) (lf 3293443))) (node (node (lf 1319061) (lf 113260637192270) (lf 1319061) (lf 1319061)) (node (lf 614467) (lf 864793387868880954) (lf 614467) (lf 614467)) (node (lf 68727060930661) (lf 14966980700) (lf 68727060930661) (lf 68727060930661)) (node (lf 3506497) (lf 1062963873214988338) (lf 3506497) (lf 3506497))) (node (node (lf 1826967) (lf 7527136352371890192400) (lf 1826967) (lf 1826967)) (node (lf 12249052438445024641036) (lf 113256140750920) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7718199347) (lf 7453376393276635529224) (lf 7718199347) (lf 7718199347)) (node (lf 3309933) (lf 1044942872669552708) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1335431) (lf 3539321) (lf 8707908148962381332554) (lf 1335431)) (node (lf 1400995) (lf 6715398554930970476572) (lf 1400995) (lf 1400995)) (node (lf 12322848423038629232654) (lf 981896875395989580) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16443662517) (lf 8559955859918876213260) (lf 16443662517) (lf 16443662517))) (node (node (lf 9887580933094851559428) (lf 819750800632234030) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 133603213615283) (lf 85769960816668) (lf 133603213615283) (lf 133603213615283)) (node (lf 51133398229021) (lf 14966489108) (lf 51133398229021) (lf 51133398229021)) (node (lf 1056879) (lf 1044949472692207636) (lf 1056879) (lf 1056879))) (node (node (lf 5570453523) (lf 102265521111098) (lf 5570453523) (lf 5570453523)) (node (lf 94905178124558541550665754) (lf 9298023803242437673012) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16040927463) (lf 1099000916034355242) (lf 16040927463) (lf 16040927463)) (node (lf 3277077) (lf 13556744266) (lf 3277077) (lf 3277077))) (node (node (lf 12550627467) (lf 131954482544752) (lf 12550627467) (lf 12550627467)) (node (lf 98530627489893313900199942) (lf 1135009369001033786) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9298240007368016167116) (lf 8559919828922833928200) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3293515) (lf 909828285973217336) (lf 3293515) (lf 3293515)))) (node (node (node (lf 10000343173) (lf 878287698908119056) (lf 10000343173) (lf 10000343173)) (node (lf 7046897673) (lf 8855247889082935050268) (lf 7046897673) (lf 7046897673)) (node (lf 132505178579089) (lf 1135026961187078234) (lf 132505178579089) (lf 132505178579089)) (node (lf 66528440393833) (lf 7305739392490930634764) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10537246853) (lf 1135002774548742190) (lf 10537246853) (lf 10537246853)) (node (lf 64325255864341) (lf 7084387489496965791790) (lf 64325255864341) (lf 64325255864341)) (node (lf 1827035) (lf 1062930883168428052) (lf 1827035) (lf 1827035)) (node (lf 2023663) (lf 11408998442) (lf 2023663) (lf 2023663))) (node (node (lf 10182836931262867980292) (lf 107215269396544) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 68723570860061) (lf 981883681256456244) (lf 68723570860061) (lf 68723570860061)) (node (lf 8121098345) (lf 14966980668) (lf 8121098345) (lf 8121098345)) (node (lf 3244331) (lf 129757942218856) (lf 3244331) (lf 3244331))) (node (node (lf 85837127663781805736280076) (lf 9297861653864642740240) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1477237857281671176) (lf 918839885153534016) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 16040911023) (lf 13959757832) (lf 16040911023) (lf 16040911023)) (node (lf 3424599) (lf 107758314094652) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11208351879) (lf 89619862126608) (lf 11208351879) (lf 11208351879)) (node (lf 1433647) (lf 7527136358968959959068) (lf 1433647) (lf 1433647)) (node (lf 1089990970752647314) (lf 14966390792) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980599027) (lf 8560181039900245147660) (lf 16980599027) (lf 16980599027))) (node (node (lf 11745239183) (lf 1080962877555081268) (lf 11745239183) (lf 11745239183)) (node (lf 93696104730989123407855638) (lf 918829989548884014) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925349) (lf 13154115652) (lf 1925349) (lf 1925349)) (node (lf 8657838145) (lf 108863999754296) (lf 8657838145) (lf 8657838145))) (node (node (lf 5838921751) (lf 131954482479176) (lf 5838921751) (lf 5838921751)) (node (lf 1581121) (lf 918834384642572342) (lf 1581121) (lf 1581121)) (node (lf 109412288176133265261412394) (lf 1062972120894373958) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3359035) (lf 1044926379995136038) (lf 3359035) (lf 3359035))) (node (node (lf 86441664369572614215221262) (lf 9297969740255699828752) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8634058124478159274122) (lf 1135012667535917120) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 141303419347153) (lf 8560117987306438590472) (lf 141303419347153) (lf 141303419347153)) (node (lf 3514795) (lf 7453376426261984362564) (lf 3514795) (lf 3514795)))) (node (node (node (lf 5033271307) (lf 107212853280796) (lf 5033271307) (lf 5033271307)) (node (lf 16174817455) (lf 8043699236229295472668) (lf 16174817455) (lf 16174817455)) (node (lf 51133398278219) (lf 12818939916) (lf 51133398278219) (lf 51133398278219)) (node (lf 68726792364093) (lf 13959856148) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 9731956877) (lf 1080963977066709046) (lf 9731956877) (lf 9731956877)) (node (lf 66524816023607) (lf 7084387492795500675124) (lf 66524816023607) (lf 66524816023607)) (node (lf 7852597349) (lf 1826908) (lf 7852597349) (lf 7852597349)) (node (lf 3383707) (lf 16375513148) (lf 3383707) (lf 3383707))) (node (node (lf 12416458889) (lf 119857706909782) (lf 12416458889) (lf 12416458889)) (node (lf 1663171) (lf 864793389479493690) (lf 1663171) (lf 1663171)) (node (lf 13429734148749317144652) (lf 134155385569396) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3195205) (lf 114361557811256) (lf 3195205) (lf 3195205))) (node (node (lf 2214830097) (lf 9298023783451228373008) (lf 2214830097) (lf 2214830097)) (node (lf 114912724082829) (lf 6443155528) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577880275) (lf 8707754990291166740488) (lf 16577880275) (lf 16577880275)) (node (lf 3408241) (lf 8560199086184591867974) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 155655) (lf 3539313) (lf 1044943972181180486) (lf 155655)) (node (lf 6510092321) (lf 8043699229632225706000) (lf 6510092321) (lf 6510092321)) (node (lf 114912724033677) (lf 1135026961187029064) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007157) (lf 114358336847880) (lf 2007157) (lf 2007157))) (node (node (lf 13624254603) (lf 981874339434151964) (lf 13624254603) (lf 13624254603)) (node (lf 16174817425) (lf 927827290917290012) (lf 16174817425) (lf 16174817425)) (node (lf 138003407855771) (lf 909804096918732812) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792886373586534460) (lf 134150351650836) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 114908697043081) (lf 1135014320695902262) (lf 114908697043081) (lf 114908697043081)) (node (lf 8120705081) (lf 8855274923874838855732) (lf 8120705081) (lf 8120705081)) (node (lf 15906709733) (lf 15838576735) (lf 15906709733) (lf 15906709733)) (node (lf 3260685) (lf 127556503011396) (lf 3260685) (lf 3260685))) (node (node (lf 1269787) (lf 138551552344150) (lf 1269787) (lf 1269787)) (node (lf 97926681079912863791333380) (lf 927843783054786618) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16175177963) (lf 127550328922204) (lf 16175177963) (lf 16175177963)) (node (lf 3162439) (lf 7305793459875714990136) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335443) (lf 3416479) (lf 1062977069367787624) (lf 1335443)) (node (lf 100617059360903) (lf 783712103512260636) (lf 100617059360903) (lf 100617059360903)) (node (lf 114912858300559) (lf 1135019264605683788) (lf 114912858300559) (lf 114912858300559)) (node (lf 1135041812513980596) (lf 111060070252556) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 9887797112474236461060) (lf 95668450951214) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 8929061900174174208146) (lf 6715425586424339398702) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 68725718491165) (lf 828743701672427540) (lf 68725718491165) (lf 68725718491165)) (node (lf 909407) (lf 101166210285606) (lf 909407) (lf 909407))) (node (node (lf 14161207443) (lf 918839888039215168) (lf 14161207443) (lf 14161207443)) (node (lf 138001260044443) (lf 98964100153396) (lf 138001260044443) (lf 138001260044443)) (node (lf 16040911015) (lf 891813887665029176) (lf 16040911015) (lf 16040911015)) (node (lf 3490077) (lf 1704028) (lf 3490077) (lf 3490077))) (node (node (lf 18143888187405) (lf 6641530507245635469328) (lf 18143888187405) (lf 18143888187405)) (node (lf 126457663250626) (lf 927847081589669952) (lf 126457663250626) (lf 126457663250626)) (node (lf 7584210991) (lf 7305577260705321746440) (lf 7584210991) (lf 7584210991)) (node (lf 3440975) (lf 1062963873617641528) (lf 3440975) (lf 3440975)))) (node (node (node (lf 882786900221427845) (lf 837759150552727568) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 10994736874783047434250) (lf 819740900531290140) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 131955422773392) (lf 1135039055815114848) (lf 131955422773392) (lf 131955422773392)) (node (lf 13872528070710259515448) (lf 882782497342455820) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1171471) (lf 864790095440904244) (lf 1171471) (lf 1171471)) (node (lf 134702322573461) (lf 864786790799114286) (lf 134702322573461) (lf 134702322573461)) (node (lf 12987084341976450695200) (lf 12819185706) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445859000902036996286) (lf 127554758180906) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10537312403) (lf 107215269593152) (lf 10537312403) (lf 10537312403)) (node (lf 11658630518499585720348) (lf 1135006070466150452) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 131957033582820) (lf 134155384815676) (lf 131957033582820) (lf 131957033582820)) (node (lf 3506479) (lf 7231889380094826070054) (lf 3506479) (lf 3506479))) (node (node (lf 87971467575444) (lf 783705508053106704) (lf 87971467575444) (lf 87971467575444)) (node (lf 99740291233317385855918146) (lf 9298086860234290741312) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13577380161132323242088) (lf 134149546344456) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3490139) (lf 1044943972181000252) (lf 3490139) (lf 3490139)))) (node (node (node (lf 7305658333200028598407) (lf 1135014318145765392) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11142328850567594852366) (lf 8855301932278463594524) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14161584277) (lf 891817738707189768) (lf 14161584277) (lf 14161584277)) (node (lf 16846315707) (lf 1044949472155336716) (lf 16846315707) (lf 16846315707))) (node (node (lf 13892706439) (lf 1135014320561684532) (lf 13892706439) (lf 13892706439)) (node (lf 100617327796375) (lf 95665565466670) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990887) (lf 13557555274) (lf 1990887) (lf 1990887)) (node (lf 3162371) (lf 127555697705016) (lf 3162371) (lf 3162371))) (node (node (lf 12282159239) (lf 981896879892283468) (lf 12282159239) (lf 12282159239)) (node (lf 11806492703664705568800) (lf 918834387595395126) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040943819) (lf 111063492952138) (lf 16040943819) (lf 16040943819)) (node (lf 3309885) (lf 882798991627550762) (lf 3309885) (lf 3309885))) (node (node (lf 1826977) (lf 837748700360425488) (lf 1826977) (lf 1826977)) (node (lf 59929625469003) (lf 112155958018120) (lf 59929625469003) (lf 59929625469003)) (node (lf 17248952529) (lf 74772965195784) (lf 17248952529) (lf 17248952529)) (node (lf 3309923) (lf 936859786321412164) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1106053) (lf 3309941) (lf 945870284513755210) (lf 1106053)) (node (lf 1319057) (lf 9298140877041540218896) (lf 1319057) (lf 1319057)) (node (lf 936861435992506508) (lf 131949449314376) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 66528306044981) (lf 945830694713180168) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 13624369291) (lf 1080971123422527516) (lf 13624369291) (lf 13624369291)) (node (lf 63225878437907) (lf 85768350122012) (lf 63225878437907) (lf 63225878437907)) (node (lf 1126021967331868826) (lf 945832893937762316) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1153060609606975724) (lf 1044916484390223892) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 7674566190327676371080) (lf 107214866546746) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12953526453) (lf 7527136372163099492404) (lf 12953526453) (lf 12953526453)) (node (lf 15906676933) (lf 16376389748) (lf 15906676933) (lf 15906676933)) (node (lf 3408145) (lf 115462009143366) (lf 3408145) (lf 3408145))) (node (node (lf 6107389979) (lf 1135026963804553306) (lf 6107389979) (lf 6107389979)) (node (lf 13758931077) (lf 1135009369000837178) (lf 13758931077) (lf 13758931077)) (node (lf 16175177957) (lf 5460866824533992112136) (lf 16175177957) (lf 16175177957)) (node (lf 3424585) (lf 8560172056890246201400) (lf 3424585) (lf 3424585)))) (node (node (node (lf 872488965) (lf 3383707) (lf 872488965) (lf 872488965)) (node (lf 1035927981531652258) (lf 6862999529118679597084) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8191291231262545068174) (lf 9298140911126400680014) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8121147479) (lf 127552744914956) (lf 8121147479) (lf 8121147479))) (node (node (lf 112710479093899) (lf 981880387217866798) (lf 112710479093899) (lf 112710479093899)) (node (lf 31339638579221) (lf 7527082325669036064814) (lf 31339638579221) (lf 31339638579221)) (node (lf 12839492372788972978204) (lf 1004413777510744084) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 2105583) (lf 13960003622) (lf 2105583) (lf 2105583))) (node (node (lf 7748434236364146507923) (lf 105564055715904) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1126004372998013082) (lf 8855355988668131672116) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9076870068535266164902) (lf 945857083193573432) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490079) (lf 14093615186) (lf 3490079) (lf 3490079))) (node (node (lf 33537050976269) (lf 702640711539064848) (lf 33537050976269) (lf 33537050976269)) (node (lf 1035941177349128326) (lf 1080969471201968192) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194347) (lf 93467615510536) (lf 16175194347) (lf 16175194347)) (node (lf 3162451) (lf 1062950674377703480) (lf 3162451) (lf 3162451)))) (node (node (node (lf 4764917767) (lf 107212047974416) (lf 4764917767) (lf 4764917767)) (node (lf 12550758539) (lf 837755297430192156) (lf 12550758539) (lf 12550758539)) (node (lf 12470512453668972421186) (lf 122609103093823) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2056315) (lf 1062926485121630220) (lf 2056315) (lf 2056315))) (node (node (lf 5301739535) (lf 918841538447507508) (lf 5301739535) (lf 5301739535)) (node (lf 1098979476296319124) (lf 8855301942174068244526) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 942181) (lf 14966734898) (lf 942181) (lf 942181)) (node (lf 8658067553) (lf 108863597101106) (lf 8658067553) (lf 8658067553))) (node (node (lf 1220741) (lf 13086933064) (lf 1220741) (lf 1220741)) (node (lf 516155) (lf 837769591081353270) (lf 516155) (lf 516155)) (node (lf 16108036324) (lf 122609506746436) (lf 16108036324) (lf 16108036324)) (node (lf 3309875) (lf 7231925408891845099558) (lf 3309875) (lf 3309875))) (node (node (lf 270359) (lf 810727102596153360) (lf 270359) (lf 270359)) (node (lf 120410416455883) (lf 105561170034752) (lf 120410416455883) (lf 120410416455883)) (node (lf 1657395039200706664) (lf 765686709618032648) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3293533) (lf 1062960569982206012) (lf 3293533) (lf 3293533)))) (node (node (node (lf 4899086345) (lf 878300893853155356) (lf 4899086345) (lf 4899086345)) (node (lf 16040452267) (lf 85767678918684) (lf 16040452267) (lf 16040452267)) (node (lf 2007189) (lf 1004418174752014344) (lf 2007189) (lf 2007189)) (node (lf 9298289549712696230074) (lf 91269397528596) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 9346855575561) (lf 107214598111286) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653869361651925142) (lf 6863008549512073887796) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925315) (lf 1704031) (lf 1925315) (lf 1925315)) (node (lf 3227907) (lf 13288128572) (lf 3227907) (lf 3227907))) (node (node (lf 1237129) (lf 112161125761100) (lf 1237129) (lf 1237129)) (node (lf 1597507) (lf 100063611977782) (lf 1597507) (lf 1597507)) (node (lf 15772246187) (lf 115462680338514) (lf 15772246187) (lf 15772246187)) (node (lf 3408193) (lf 114361155158066) (lf 3408193) (lf 3408193))) (node (node (lf 1826971) (lf 837748703581650960) (lf 1826971) (lf 1826971)) (node (lf 51132458639373) (lf 112158239719496) (lf 51132458639373) (lf 51132458639373)) (node (lf 7852679219) (lf 882780299929878536) (lf 7852679219) (lf 7852679219)) (node (lf 3178861) (lf 1044949475913433156) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1098992671844630602) (lf 1597573)) (node (lf 352291) (lf 1080943083460100112) (lf 352291) (lf 352291)) (node (lf 1062963875027648652) (lf 927853679867445324) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 13724936101522781798452) (lf 81373255860236) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 15944059559947) (lf 1135014318951071772) (lf 15944059559947) (lf 15944059559947)) (node (lf 100617462112403) (lf 981870488727535644) (lf 100617462112403) (lf 100617462112403)) (node (lf 68725987057755) (lf 1099000914021089292) (lf 68725987057755) (lf 68725987057755)) (node (lf 140754468897004) (lf 8560181044298291658772) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 5570224147) (lf 102265520914490) (lf 5570224147) (lf 5570224147)) (node (lf 67624059232299) (lf 864790090944610356) (lf 67624059232299) (lf 67624059232299)) (node (lf 7047274567) (lf 1044926379995160614) (lf 7047274567) (lf 7047274567)) (node (lf 3522833) (lf 134153707094086) (lf 3522833) (lf 3522833))) (node (node (lf 14698127515) (lf 13087211616) (lf 14698127515) (lf 14698127515)) (node (lf 47834057990151) (lf 9298077849736501100602) (lf 47834057990151) (lf 47834057990151)) (node (lf 16980484325) (lf 7305541231908302716936) (lf 16980484325) (lf 16980484325)) (node (lf 3162443) (lf 891813887463702584) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630618117) (lf 3539327) (lf 4630618117) (lf 4630618117)) (node (lf 3825524745) (lf 810733700605444124) (lf 3825524745) (lf 3825524745)) (node (lf 132505178595533) (lf 1135026961187029078) (lf 132505178595533) (lf 132505178595533)) (node (lf 16577880247) (lf 765688906493804556) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537279629) (lf 1080971124630487086) (lf 10537279629) (lf 10537279629)) (node (lf 64324987412501) (lf 9297969756748374245422) (lf 64324987412501) (lf 64324987412501)) (node (lf 778331) (lf 81370236551188) (lf 778331) (lf 778331)) (node (lf 2056431) (lf 129753513033766) (lf 2056431) (lf 2056431))) (node (node (lf 1243008891726479364) (lf 105559559241763) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 68723839311931) (lf 927840487338524724) (lf 68723839311931) (lf 68723839311931)) (node (lf 62129454227529) (lf 122608834625596) (lf 62129454227529) (lf 62129454227529)) (node (lf 3506473) (lf 15570108508) (lf 3506473) (lf 3506473))) (node (node (lf 85835946946058649289785356) (lf 702640713149677584) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 57729259970569) (lf 8043699256020504772672) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943823) (lf 107761266884616) (lf 16040943823) (lf 16040943823)) (node (lf 3293523) (lf 891820483057057852) (lf 3293523) (lf 3293523)))) (node (node (node (lf 10134560903) (lf 107212048089104) (lf 10134560903) (lf 10134560903)) (node (lf 1941675) (lf 837755300651417628) (lf 1941675) (lf 1941675)) (node (lf 16309248211) (lf 9127321608) (lf 16309248211) (lf 16309248211)) (node (lf 8389615675) (lf 882782498953134092) (lf 8389615675) (lf 8389615675))) (node (node (lf 5301985295) (lf 981891933230809140) (lf 5301985295) (lf 5301985295)) (node (lf 1499191) (lf 95665565270062) (lf 1499191) (lf 1499191)) (node (lf 876579) (lf 778300) (lf 876579) (lf 876579)) (node (lf 8658034753) (lf 134152364916786) (lf 8658034753) (lf 8658034753))) (node (node (lf 1237015) (lf 13087014984) (lf 1237015) (lf 1237015)) (node (lf 1564859) (lf 864791190456238134) (lf 1564859) (lf 1564859)) (node (lf 7449960523) (lf 122609506762822) (lf 7449960523) (lf 7449960523)) (node (lf 3424567) (lf 8560118003799113007142) (lf 3424567) (lf 3424567))) (node (node (lf 221199) (lf 810727104206766096) (lf 221199) (lf 221199)) (node (lf 8043708269824413548682) (lf 9298140903429819285568) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194321) (lf 7305739390291907379208) (lf 16175194321) (lf 16175194321)) (node (lf 3440993) (lf 134154378182716) (lf 3440993) (lf 3440993)))) (node (node (node (lf 79174032212100) (lf 864780749122306076) (lf 79174032212100) (lf 79174032212100)) (node (lf 1581231) (lf 85769960620060) (lf 1581231) (lf 1581231)) (node (lf 12618104422856248672278) (lf 1062972116733624328) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727329366109) (lf 107762072190996) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1224996691971784716) (lf 981891933365026870) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 35737953558581) (lf 819754094670823476) (lf 35737953558581) (lf 35737953558581)) (node (lf 8929278100447367282850) (lf 14966997074) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3318163) (lf 753724) (lf 3318163) (lf 3318163))) (node (node (lf 12416360585) (lf 113262784675918) (lf 12416360585) (lf 12416360585)) (node (lf 680003) (lf 7527136375461634375738) (lf 680003) (lf 680003)) (node (lf 68727060930637) (lf 127557308317791) (lf 68727060930637) (lf 68727060930637)) (node (lf 3522881) (lf 1098992670234017842) (lf 3522881) (lf 3522881))) (node (node (lf 1564815) (lf 864770299735310352) (lf 1564815) (lf 1564815)) (node (lf 12249124504285601153036) (lf 1080977167783411784) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16577896691) (lf 936857583271591944) (lf 16577896691) (lf 16577896691)) (node (lf 3342701) (lf 1062957271447470148) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1597575) (lf 3187075) (lf 1044950576230367314) (lf 1597575)) (node (lf 1466531) (lf 7084333436405832597532) (lf 1466531) (lf 1466531)) (node (lf 12322920488879339945998) (lf 981896877006602316) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16980549861) (lf 91268860657676) (lf 16980549861) (lf 16980549861))) (node (node (lf 81000833945388945089052676) (lf 878301994572759086) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 102816619585683) (lf 1134992876326617116) (lf 102816619585683) (lf 102816619585683)) (node (lf 68725718605853) (lf 747678908379611156) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056863) (lf 1062963871201722388) (lf 1056863) (lf 1056863))) (node (node (lf 10134659219) (lf 107214866939962) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558541550600218) (lf 918833285130944564) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16577798375) (lf 122607492366386) (lf 16577798375) (lf 16577798375)) (node (lf 3293461) (lf 127556905664586) (lf 3293461) (lf 3293461))) (node (node (lf 14698111115) (lf 1135039058432458864) (lf 14698111115) (lf 14698111115)) (node (lf 98531217785703672605851654) (lf 1080966173204283450) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1957999) (lf 81372987424776) (lf 1957999) (lf 1957999)) (node (lf 3342667) (lf 8560199078488010473528) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13221568645) (lf 783715955024183312) (lf 13221568645) (lf 13221568645)) (node (lf 162734700544008) (lf 810733702887145500) (lf 162734700544008) (lf 162734700544008)) (node (lf 131955422773452) (lf 1080983765390327898) (lf 131955422773452) (lf 131955422773452)) (node (lf 70926621122665) (lf 936849886958518284) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 112710479093893) (lf 1135014320159031342) (lf 112710479093893) (lf 112710479093893)) (node (lf 64325524299797) (lf 837765193034842158) (lf 64325524299797) (lf 64325524299797)) (node (lf 1827023) (lf 1062972117538930708) (lf 1827023) (lf 1827023)) (node (lf 2023647) (lf 111062083518506) (lf 2023647) (lf 2023647))) (node (node (lf 1243022086335799300) (lf 1080969474624847936) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 35738221977629) (lf 981883682867068980) (lf 35738221977629) (lf 35738221977629)) (node (lf 7584161865) (lf 12818546748) (lf 7584161865) (lf 7584161865)) (node (lf 3260715) (lf 134155988795496) (lf 3260715) (lf 3260715))) (node (node (lf 86322065875085) (lf 6641611572038928285712) (lf 86322065875085) (lf 86322065875085)) (node (lf 1663051) (lf 9298077853035035983936) (lf 1663051) (lf 1663051)) (node (lf 16040714415) (lf 115457848393736) (lf 16040714415) (lf 16040714415)) (node (lf 3490135) (lf 1044942872669356092) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13355835527) (lf 107212048171024) (lf 13355835527) (lf 13355835527)) (node (lf 25841409253391) (lf 7600923335263932383260) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728709) (lf 747672311309844488) (lf 1728709) (lf 1728709)) (node (lf 16980599019) (lf 936859782563315724) (lf 16980599019) (lf 16980599019))) (node (node (lf 13892722831) (lf 1080971125033140276) (lf 13892722831) (lf 13892722831)) (node (lf 93696104730989123407757334) (lf 927837187193028654) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990885) (lf 14966882372) (lf 1990885) (lf 1990885)) (node (lf 17249050865) (lf 111063023042616) (lf 17249050865) (lf 17249050865))) (node (node (lf 1237139) (lf 13087211592) (lf 1237139) (lf 1237139)) (node (lf 70922862567457) (lf 100062001168438) (lf 70922862567457) (lf 70922862567457)) (node (lf 16040960235) (lf 1099000917913403462) (lf 16040960235) (lf 16040960235)) (node (lf 3391803) (lf 8560118005998136262698) (lf 3391803) (lf 3391803))) (node (node (lf 1319067) (lf 7084369458605781860368) (lf 1319067) (lf 1319067)) (node (lf 1679437) (lf 1080969471739166784) (lf 1679437) (lf 1679437)) (node (lf 17248952557) (lf 8707691939896383438856) (lf 17248952557) (lf 17248952557)) (node (lf 3539297) (lf 936857587298123844) (lf 3539297) (lf 3539297)))) (node (node (node (lf 5033517067) (lf 918823944650850332) (lf 5033517067) (lf 5033517067)) (node (lf 16174669969) (lf 918820092333621276) (lf 16174669969) (lf 16174669969)) (node (lf 67626206978123) (lf 9396019212) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792889672658419804) (lf 115458653700116) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 9731956873) (lf 1080971125167358006) (lf 9731956873) (lf 9731956873)) (node (lf 8120639543) (lf 837768491569725492) (lf 8120639543) (lf 8120639543)) (node (lf 7047258181) (lf 15570821224) (lf 7047258181) (lf 7047258181)) (node (lf 3408135) (lf 108864805060676) (lf 3408135) (lf 3408135))) (node (node (lf 1319049) (lf 119859854393430) (lf 1319049) (lf 1319049)) (node (lf 1728707) (lf 8855301948771138011194) (lf 1728707) (lf 1728707)) (node (lf 13429788193594314408012) (lf 115455097012306) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3227973) (lf 101161244262456) (lf 3227973) (lf 3227973))) (node (node (lf 4362346525) (lf 79171280240656) (lf 4362346525) (lf 4362346525)) (node (lf 130305886871749) (lf 131948912230472) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577880243) (lf 9002902895471056437256) (lf 16577880243) (lf 16577880243)) (node (lf 3441009) (lf 114362497597510) (lf 3441009) (lf 3441009)))))))
set_option maxRecDepth 524288 in
private def p29869 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40e610e90388543087c15042a5843e0a9222ec37f08b908b610d822c875b0dec1d642eb86b20baa177c35905dd0aa610f82a88547087c15142a7843e0a9a129c21d04a50eae1bd83aa874f0dec1d343a986f60ea21ecc37d07b10f6e1be83da892712f4249448f897a123a246c4bd0919124625e84909eef0df47bb43af86f60eba0e6c21f0399415e0219056a28b044c14890db0279450e01c8388a28304f48738388a27f139c3134733902e1cca3dfc7dd0f7d1d5e40b8756a27b00ac02e81f8a27706540e151398f06203a89bc113223144d638f880ea267067c34b43af80ca14b41d740e5843e198c32e82a881c30394070802a87130dc41c4513189d2007c118512f896a1b74263503d833a40f2896c6610d2144ae0c581baa253067c06c81f8a24f141c2a547298ef21ca2892c2072225448e1078184a243198c19544cb896a132a88fc5230a9516be2d885af09ed44761ac816305d5446e3eb8815902e20526d4c0b70395364e6c98da9036606d46c74da99b5206bc6cd4da38a46151a6c9cda31b2606c46f3511986e200e409d90e70711445e0c980ad0385445636f85930d1d444e25a86dd098e427c1b2432d86ae0cb2888c1df03d20612887c55500f6136412387e90e871dac3a1510da20e442e10481e9038d442629585270d8d0a4610c8290a20f08240c251058cc60cb25cacbbd15060cd45ca51038aaa085c84250958dbe42521b6c6e106d944060b182f0a1ff086c291822ea1fb0d54108836ca0bb03341a885a70db242a42e68745a0ba1d1287dc0cd04d10cbe1ab832ea1f30d5c331832ea1ef06540e44e6d8d9618343414e618b7a16e427b4e5b842e01ec1244e539ca6396c72b83e31cd9396e7298e6107c2396a731c3b709fe0e22730c3e71ca7398c73083ed1ca543d63668682a0a70dd42ad905321d943ce1f483e51fed43c601b838aa1df0d5c2fc85fb065543b610b807f04910e2e281838a8dd30fc4281855506e2085c03d80370dd11e0e3e887828e3f1f4438f50eb8bc6175436350e986e20fbc0d890731042439e3c287218ed61c82872c4e509ce19ba72fc52d1cbd438e3708692a1c3169c1a980cd04cd1ff62e58825104e1ff286fc6d106c5437625a86d90991047e06180b7015a047c02e802aa10f140484350db8e961c6286cc07f048d1d2e40f874aa1af083c86ac0df021d434e78485011e154346096845c85bb0d4416e50cf80660e1c03887038e061df284dc34d213543360198386a1970b8472f50c9810e0f5a863c19703260f5a862c34d0db2427485490c38eda43064178744a17f07940fb810ea17b12d426481b921771f5485cc8270e4542663189098a16f1b6425a85a50842173482e87a2a07f197c32e84f68463086c1184e69810e0f6272fc21b207d395672f8ff11caa3f9a72fce5f07ca0f8c7344e5fa02a0fc472f50b586aa0db2859c5090a8d42c60eb80f6a15f198434950ad831a120a72ac3eb07c63952855c5a70b9942a62d3822304d1070625f80e90381429e04383daa14b42947f883ef1cd142961f683f31ca9428e732902307e23fb2850c4b5040e426c264909f8eea1f6e3ee87daa13b0d4417d909b840e0d9a84cc3510446169c13481d905bd425e32d818f063942562d786c6a12712f41ab866d0d8d42460228390839b181409682a48397072c0ef81cca10b1364842858090430adc089813c8e072084381508f8cc61b1a846c6df0d19422e33b83f30b0142263c3877a87070dc41c150878cf21602842c7ef103e1f82841c6770c2d42061b8838aa0ff15542be507d8cf215fa83dc38720f3160483bc77f0fe320443f8473b8cf2185a374c2490e761ba43bd838aa0eb042c03b47978f2e207c3bd50738a0a00e41c550718c0619b4153506f822a04f2395c20103ba131c395882f0fa541b61bb85ed022a115238ec7f90e3941ae3cb881f0e0941a60218390a0cf192c3aa882f10251a5e330848e8b070df434b457f8b0613342bf50338aa60f9c2c046978ade02441ec44318cd60caa0e0c5bf086106fe25f85bf0869047e0df81c1015a07e408f90328d2b1a543558696a067086c062802b037e0704819506580c600aa831c16306160612830c4bf0861412e825873aa0bf1aa42e6882d20bb20bc3fd505b903e1e5a3c3c6e90f0d41660b181f89d7f15542a98ebe8f6b207c39d46f38de61ed23f5c517073d1bb637687eaa0af142c3ce47898dda1e2282ac79910221eca829c3cb20a31bdc3a0504f8b0241363cb904b903e1fba3cec379080e0e4237bc6f70f391bc63f886f11016185a3a6c74d0e7b204439e504981f6411e3ec871390061c4a0b3c16702ca00aa822c16102be00aa821c661032e123a820c0cd01f140fe03282328dfb1d74417882286cb0d341b246fb8b4e1b6425b80cd040a13243e987d90dfa1bec3e187131002120c07b83eb0b9540e6044826d04a53ea6180830505f22d6a7bec1e103d207227bbc193032e0f6a7b7c3f11f713db627e86410c210ac61588f6f1eda0ad47d44f6f85760ab47bb42b19ede3df41588fd6a06f078c0f581c8a06b40d481b90391df940f635986ab049e0cba81ad03505760ab476b503b8d661aac0ca832ca0730ac476550379db240d677582b51d9140ce03081f8870b0dc41c25031a06240cc0178e16a067367c818c031006a3642817c20706c5) (ReplayFast.packedGroup 6 0xbc435e8274a3e7030412d51ef9692276c8f68b4d0dc247bc8f8c59b23c947be36c81fd098e47a485e51ed83fa1b3c85187d90e2646c45a491e723d242f458d51eb8d9e131a8f4c7d90ff21c4c3e990c1019a169c8558821047603e28f3c343235d479624c91e38d26198459f51e193b62d245a286dd03fa463c8c151df8cae0c7a8eec6d123b70d9434291d98fda1dba8d1c6612345475e3c887d8a3ab1ef423c51d38cc247460cb9192a39f459c2e54153817e054c0e251cd8db244048a351b98db646e28e5d0c10e1947260f88184a38f196c1e08482a38b035c21051af83fe46ba8e1c66d092506260c481ba8c67163c27b45ab8cae062c1a784a50d9e080425a87d30faa1d7485c87ed063e0c740dd81bd0d0a1a0c84c807b0aaa17bc089809b0afa1fbc3da874b0e5e091c14886330b561f828e0c16305dd45ee2d2917aa37f03348dd51bd808203128ddc365230203da8dcd185100e172a8dbc6850e531ca441551b58c361a328d9c06f164d46c621b8b27166e01bc85251af894a444a8d6c18f090546ae02c8230a3530f3c24650b1a16206f28d3c523046146963688364a347065c24851a18402132a8cfc5a5083d467603780f8a33714b41d6519983d6043a8cbca3f163646143b987f9164e14fc85582791569465632a8482a3270f3c248519186ca463e3ba87db09954636104814b0389462e1e98092a3130f3c0e05187879e173e0d0866d092117262e7869d0b9146160ff91838db60d928b0c43922c22c9a8c0c7150ee945fe36e8364a2fb1f6c3a3517b819e107a8b4d16901f145e62358416a2ef14242a551758ff217328b9c59b0176105a8b8c1bd22df42ec263516d8cc212428b5c5a5072a1082403c777100d45a638987d90995459e8ad84caa2cb0e541dd516380ae01da8b0cb370a7e457e2d285cca2bb131c8adc7db10094566037827705062ad45a480cd0d9a14fc85590cfa19e03e28abc28504f22d2455a91558a7e42aa8a9c5ad04d1454607c90cf0b991c9607d87130e49453e3798780a29b0f94781514b827a44a600480a4a21f131c880c68521f71fb43ea50f3a28e1d0e82380f88e5b1d0c39650f1832e2cfa02bc05500ae07e2874c6f50e45437e2838546a09341248a350d981ee172c867c717100d43362d98432a17b09dc55a50ad8b6617a2852c0cf01f1428e36790a1894a131a3b1c7630fbd42760968605054d426634185010d09047e020811ea12b085c887472b896a1caa83dc37120f51bee24a86faa1170d648805083840242f2829c371219d410617f9098a05f14048414e638a02422a41bc34d214120d685290a2906712f4894483187d643ca417c3f121e120b60198e62904f197c84a482580fe414a410c35321f5207e1a690de87170dc41c5481786e24332408c03921d120362ad90d8900712dc85647eb86e61faa400c6dd21391f7601c882086cf0d341b3426786a6099a124c2170491091e10b82468fa3080c820439b86e60e6a1d0c37307410b7e1a882de84d30d4c134426386a6098a1e5c37507950b6e1a882da84cb0d4c132429384320a4a3e3c34d205d0d8e1a6836286c30d341b0438786e20e1a3bcc0390709114e1bb8452873b0dcc1ce439f86e60e7a1d1c3730745113e1bb844e88a30ddc2284483896e120a20fc4bb083d1bfe3bc86fe8eef1de43bb47638ef21d8a3adc7790eb51d263bc87488e731de439c47178ef21c5a0eec7dd03b91c9e3ee87268f571f743d547938fba1f1a38ac7dd0e291dae3ee8792801b1dac00647698ed61da2385c76b0e151d463b587508deb1f4437a47cf8fa21f3a384c7d10e111ede3e887b68df3200c37c47f9900620023d4c8030f511e4640187908e6b200c39a4753902e1d4a3dec8170f791e3e40b878e8fdb209c41247c5904e1f123d0c8270f411d7e413875e8fc320bc3f047c3905e1f0a3ddc82f0f751e8e41787a28ebb20bc3ae4755905e1d523f4c7f910191f363fc87cc8ecb1fe43b247cb90221f2a3ccc8110f311cbe40f872e8dcf207c37347af903e1eba354c8330d511f9e41b86a88fcb20d435447e390621aa23f0c82d0d5115763f6855c89b31f9426c47318fc61362397c7e109b11cb63f484d88e471f9c26c41dd8e5e0772380c72d03b91bfe39881dc80a71bfc02946f98e02014a006c6f900191bd637a800c8ddf1bbc00646eb8dd60032373c6e70019132610084b509921f544138723031606ec41286570d061f4c417875d056e0c761a7831c863f0d3c18f4475897211d223bc4b908ed11e625c8478883b12ec20e4421897610821e4c37507910f361ba83cc878f0dd41e3445586ee1152263c4b5098d130e25a84c2898b12d42625133897a44ca897c207225d44861ab91208d2f12f434b436d86aa0db2882c3572209452618790fca19714b48655147840a437284dc6dd213543b62ad90eca18f0df486350c986fa4322868c60521a1429e1be90a6a0e70dc48395071843e41c284bc34f212d39a61be8e68a1230de4848506986f241a23cec0430f3910c61ab843084eb0d6c13a4435897e10d21c8c3790721122e25e848a87bb0df41ee43d786fa0f5a1eac37d07a910be25f842e885b12fc2164433897e10ca176c35905d90bc61ac82f085e70d64179433186ae0cc2195c35706550ca61ab83288467086c119422f843608ba11ac21b0469)) (q (ReplayFast.packedGroup 6 0x124259dd1d50f4d1eb637f87ac966f066c0fc44918d561abc24881eb20c12cc60c58657236e06f2593c04b0a3243a2264c4a509912c6e210841f0a2e47ec1e64af9844209023bec0a103131c2c3c2413382660622376c6ed0ef92ad635d86928cd719ac128832e947f43ec26349db8b2647ca37dc66123250996860826482831bec4ed820b028202dc1408279050a2c6c55a8b49147e2d141038af9216e36a4598859b22e62c262388694947f2d345a286fb050a2d2413c8ab505022c6c4ed80b70416081c8fa8af893b728fc37d828116360a145a48279156a276c5988b4503fe128c57c49db947e1bec4ed8b450402050405d859b050209e41428b1b156a2d2490f8af9036a06cc20b869508e2386a57cc6dd098e1f643fc90ab0a7e2c9a4edcb4d147e1bec4ed834322ad276e37d8281050a2c6c5a486d1232d238e3de87d691c3131c82391ec8df723845a686fb04b242f40a08b450d2a030c5988f27092a416459f86b1032e410c2348209038d238637d8255217a02b405e809513b6444c58d820311c623843688b37169209ec55a80cd23da48243898b090ee60d5c0ca8329065e0d9c35a86b905ea0bec57c8163053e0bc4104913c966f444c58d86d1217a1bec0618b3104b20954056809513b6080c0a08577243a3f5455a833716120654197866d0cd62cfc1ed81c123ce405237dc9db22262c6c10190bd028245645a286dd23ca2cc437d8b4904f6481c55a84c70fb21c4c8d987d08df7050485e915923ca2cc459b86fb241d2cde5a28209216d1bee0a089db217a45648f28b31168a1bec59f819723191bee8a387d30f86196c0c791c70df6120c59b8b3b156947962cd81cb0d2a11c420b51798f8a1f528accb4d168a444c58d86d113b6080c90890bca22742f44ed828304ee2d2455a9113012a030c12c8b3122b22d343708b4520b2081436c920aa2b3276c366921d040a2d12889c277156a0a0c5a490bd041a276c8898b4d0dc22d1410286d923d2451c85b91cd1661444e1418277217a48345a250bd93b628fc0fe9159163647c45a69179012a096485e8b490dbe09ec55a91ed0e261f645a286dd23ca131a85ed113217948861b2921b837a46263938774a22745648f8917904aa488412c8b4d163628fc06080b1168a1b6c04a88e311c21a5488983351612198c87c912121de1a4c0f58199054a1abc90d8274a227276c0fe81412376444c067849923122cda912c0cf01ed45e68bc90bd966242f45a251e787822cda85ec9db147e026c8ac8b1b03fa1b7485e84a323ce2d228bcd1f1169a166c0a09178a4471b7c34952218b860a228bcd1790d29487e0a08e4b222606c434a841708e23a328f8d1591636276c51f81fd234a1dd43ed90a3168946268c48b3ea2b328fc141827716922ad48ac8b4d0dc22d144ed81fd0db242f48f48b3123e2451a8acc9db147e07f48ac8b26a43b15dc86c4b3b877e07020a0c141050a2cea90dc227053e00aa8efc24b21f1459e0c5916696772d140a08b3b040e455e1408b1aa1e3169c85487450b952cee59d8b3116922d1436c814122ae28fc1058109216e131c3ec87f921e205028b0c191032600aa8abc6d90282128c26387d90ff243c68ab8b26a16f12548784b3b968a2d248b081d1028210e459b8b270a7e2cec85b5161a2c22d128b3c33d23bd45865a481410db2459c8b051e3832e07228f0c7130e011e963e287a4a3631fec2e551518a7e01bc8a8512d832a43e282cc4a1092a478c5a641418282276c5a28205050609ec58d8ab50dba033482c8b31240e131c3ec8713236603e282cc9db028209ec55a80cd168a081421b91b1164e2cdc38685ad0f46108459dc395167505065a28b4920b22d34896844904ee2c6c36c89db040a4784061859b0d2a072c7be825b04d6092c0a09219a31e0d9a0a0c2f505f62be40a082f105d617dc153512da25a0a2290bc18f0cb61bea90ac6ad0d6a1a4a909c70b0fed44b655a9059169a2d145a486d913b608148f0820d0dc247a48a391cd1662111424a84bf167e065c821912d08d2071a8e6c0c30b3643dc0e486930326197e32f825304b541665a28b490db247844ed9213166211142508577097e451c3ec87df0ff21ddc2e586a30b4e473455a835b04ee03a458d8801066e2be4584819504124162909cb490db2276c10291e10186483413b8b1b2423464419b920f9612082487b520d9692276c55a82890db2081410691f5241747a48a352098da20cdc8dd5207894212545a68b3f240b1b7c2c990aea4070f04900c5ad083d17fe2ff86c6a3ff16b413351fd9eee10d28fdc6f70e4547e601b80a4a3ef15b412951f5892e43c687881c8a3e7198c34951ef8cc6438a86cc0cd0b4e43628d2c343234947864ed8a3f23c22cc404d81fd168a128c85e8b4905062c6c36e91e7898e1f6413d91eea17b128c04d81fd0db2451c82487d50fb201a485c8713216203dc0eb80cd21062ad409890bd1636479c41b8335169a0bd4584824b222243e285ec1fd0136128c8a387d90e2603dc06690bca3df2ad438991ec8b570cf42d551ed819a03da8f0ca3f13b607f45a291ed169a47842f385e12362479438987d9098947864ed8b4523da2d3447188e116921b648f78b1b051247842cd83351612092c87c81e903d606840cc819d167e126441b82f505f62be48f9802b044e) (ReplayFast.packedGroup 6 0x410e08480c499c300e484087850e424922405cc7d24e6499467984d118fa2c2c1558cdb10164a6c64c835706b20aa4088801b19c21cec66a4ce18bda0dc440787e919c2410c9394ce183ee08542a884e509b20eb428d8ce088070f7c2018cf919ce01fc2ad847d08aa41541e6480ba4e613b46338cc709be139c9328cf30bda0aac1b881f7042a1554928800519aa19e430b927f1012202c3c1872f0fe2420428d857b07be0f8c67085c319da339c0848423088549462768c67198e155426f84e724ca33cc2f682ab19aa19e430b927f10161edc3f88455210e11ec1ef9250a08717b493b4b0ba4ca0d5c1ac82a120860a8c08885fb161549de3c1927707be41ca93fc37103ee08543fa87230af614642e1854519fd49de3db878308aa41cc23d925187c6429c6734b0b9a1633cc66d8c9919aa4944585927384b23412928c6bb0d6609643474b0b80720d5c1aa82bf0cf21cec5858b1d101e0cd493f44d189a2141466d44d1a4ca0d5c1ac8cdb1a1617ec15482a3058e04446798c99007213fc28184cf09a207dc10a835706b217ec15482a300360aac66a8cff18fa34142b28cc724921c643d7845508f62e1c673807f0dce01449288ce0a49304f40d98cf8a1ff139c26f854aa18b004c01080c4a187420483b857c9b0704446c14cc38a0e49da39dc5ed0e75319e1ab835b251918563208614970f100c938456586ae0d6c2b2928c969f15547314abf88fa0f324f3c35b06aa0a22147c0bb051107de6619249051e07dc62c802f18f90a3e94e81f721fe4a945c38cda83ef319c87f8cdb03ee101467641f786ae0d6c6618359045e1394116801904a6319c66390ff00924a0c67f927319c2336c9248c59076a2e1c63e807b2522333410c83730a2a0f7c36181f71a0a13ec2aa8b4f07f210d414785c3087a15f455f89e6851f08649538705051e43125c3c40719d92d3e36186b306b60d5485f85e905112afe14787ee93cf0d5c1ac835b06aa279c5ba8b4f157e2e245c385ad1042430c400428f8dce0a3c39750c586ae0d641ad835516ea2d3c55f8b8917162e1c06b90c498cf4a0c67f8cc306b213fc939924918ce0d5462c823d19a20c44155928ea54f0f7c1ad8355051203b405d928b18f944de08a813aa1ff330c87f9136a54b00cc62c52a38ce20d2a950c4ed04a5360e08a835706b2499415485fb1b051c0e3818388a4ef17642a24c6787620edc6335137a4ee44dc67f84ff19b544de93b913719854a7e272859ca53b4924661529b86ae0d6409082a8a52f49143a28820a26f44dc94b8cdb19fe49cc67083b1251f4a446668151253544de94b8cdb253a4a5c9398ce119b633fc1d8928f199a44dc2378c98a53b49cc6708cff07624a3c6668d0b02821904668817b253744dc64c529989da189a94bc2ab251e333494a8cd102f632641598cd4a52b0ab466a529386b20d54188529186ae0d641ad822d00360aa4273822ea51f0d5c1ac835b046b0a8c15084e7003608d2946c08504a54a2e03d80a0a5130fb467c528786ae0d6c942c56f0122094a93bccc324ee0d6c1ac84db045d4a0e87f8cc2a503003c1c8527f8e3e04f293ec55b079549ee27283d8a4f311f453e5277998649dc1c8478b8de61e2a41bc6dd092a20da375c7890dd549de1ac835b001e08b293ac6bb03da117c247527386b20d6c2968065046943fe1ac835b21fd49c62b190a6a4df0064062439b8a2e0e6a936c05b075949ae03f855b079949a603e80a4a4cf06bc09e526586ae0d64931c12d0c0a0aa2930c5630b39497e01f8390a4bb142c834525b88160e423a4c7490fcd496609d91350c29495e2fd82a2a4ab0cd458552538aaa396a517ca31145e0cdc52043a1876a145c02683a0a4a314841d6524f84ae1a4a926c5ef0c29492e8239210a4930d641ad924780b208b2922c5a70b95433621d90cca4870d0440f5241869e195c3f051bb840646ea91fc7770fcd48f65198b29067a2bfa2ffc6030bfd48ee32b8684a473144483452378c5e190a900c0d7240148d61ad81f8a21f0814067910f099548ce05c820b039141960fc812720c948c60d0866d091d2d363678b4ca45f01d4039802aa45b46041b3522b8316195c18e52298b361a4a913c63905e548963678497098d487e24a83c1202148761029224a4230814265520f8c6a057416f520d894a06f2905c4a716611aa63fc86a896630cf459852078fae1f6440a87f90c961a942e251f582ce00ac14b82eea3e708040c6849922e1457e29e915ea3e319545a451e78c5e191a80dce5310623fa41f8901a824f04ac09381f8a3cb14fc1dd51e18942128c24a8a98a3ab0c3c0c251b786ae06540fc51b3832a0cba82cc15320b200aa8d8c5bf01d210ca8c5c0e323150c7e18f875f0edd45fe103917ea20b0654882454f8fc246c22a6c54d09b6153a858c1fd0e2a1c9c85850a3813607f4851814fa08e03da0a2c145029e00aa8cbd1e101ed464e10291688e4b07f439281b6a2e7143431351598402428a8abc6550d0944f689e8a9d094e309289ec4a509422a0a889c6b520e20bba887c41f0f531ea43ec50fb818643da85ec22105160bca85bc2eb0c6e0a9a82cc191028e071216ec15d05b9410e09082a0969b131c87d868285bb12e41a78635051a0b743adc75b0fcd2d26367910e968b0dfc1be848c967f06540e34491879e))) (q (q (ReplayFast.packedGroup 6 0x17bc077c6110cf632a2050ccc10142340a068ca8309323092050c4fd07d212f425f845f196a11f42f68cb3014232b428b800b0aa632fc2028c19182a0e545f440a1897e0e9c1d484db0a2a003c1c8800b080a154c65f400d88da31cc66f800d19d6340c27f846319ee0fbc01b81a70f2e4202006c463001a35942a9855b1b02095c68d400d89aa31cc95c8cdf07de00dc68184ff096642043bd87850f5e1c2c95e8c4f1ada05e463583b7001a11540048117023603442d480f1083e03bc050441f8f5a107a078c3ef006e06ac078809e81a312f425f8bf2801b0fbc01b84ff21021dec3c384bf001a33846aa83af04763442006c659076e313c1f7803709fe42043bd878509ae0dc425992c117fa113400680d100f61572006c4bf089a4afc0068d5500960ebc688455d812a15745f552c18b5219641f7803709fe42043c087e909aa125c308863d0c7e1f843f287d325820744265455d8b5210542b9855ca5831eac20f52bf889a0e5c37352bda5724af46875193819e464a95ec17918e6337c681847d097a31741db8c050c821bde0bd8cd2801711f41ba81a70f361bdc379872300161152091c4bd02454aee09082a69a63042c2234c739a0605e4639823d02f634c22aec41f0f56157295cc46f19390b1e2fd8121058e0a9a95bc1b501494ad63c2870b01494ace3219135902a1f8a837c5ed226a41ba958c407097e042422052af8dde1e6463e52ada236192a955c3e30aa61ecc37987990f020f34001838aa553154c1f3847d078d4a9e25f8abea54b2cb451a849916554a7608a8136a53713b422e4aa995521e1294ac09504b54a3e25e84bf251b02442b783dc81ab17ec15340d181a203543735289897a396a941c4bd097e0e9c1d484e500320f7293fc3ef210144d689a8616a4ef05540e351ff81ae47fa939c6b90d6249c63118690a4cb396c2395249840245d42635221a1ce04da90cc6dd2413081c90c51db8db6169410191d9a11e0d9a8cdc59b21c5466636c914722eb456c2e650db839e132a861c6db06c1423e8ba8772a10f476434141238246117272dc37f21a136c625e84bf18af158c1ea4abf80b60ea23dcc6cf0d0d1d7e33681a1065d1cf6368865523b51be62a983998a06430a112c0652335056e36f908e81a7044c2f782b70276436c149405383be4662022c03f008a48240298d9f01a60afc6da40d3807e01146cf81150bda0e3c016801101a636ec1ed847b08aa1ee4390815a81a700fc0228d9f005a034a0adcd831b69014e01f804500a604546cf4053a41200fc02985510bda36ec0ad87b30f3237040d3c07d07d22afa0adc03f08aa11f46e040d3a10e3702029c5510bda00fc022802d001e0ddc2b1856f034e0a2c6cf8dc51b5e0454280821700f6331c39e8e5b048e034c029872e81a700fc3f786f880a70ddc3d786e708aa114c0ad80d3044a0e6484b875f00a5069e0078013005a011401f92490ade158c2a885ed18b6367c62b8dc51b5e36c408a8501042e01ec93283190e7a091c0d387f10df3398c6e041a7822a17b41bb87b30e361cc4377845320de056c06982250732069c37c473d89ca15441bb87410e7a1edc37a873108a60e64910526585261d349295249a49249466d882b71b3d4926155856f0ac613b42728377054e0a941898d9f1b8a36bc08a82bd042e01ec9298db30e820b8437a8dad00a248861d68db8a41300fc6e3508780fa04540d883e908fa04f438c905b0f5e0f3482ac4d508a91c0638e87068df31be4380504f8d7a17a23c5c78b089d360e15f81af20dd342e330848a9a0b158c1ec4cf98ade0f6a679c07d07d60282673c18102e207e263ec07d0aa631f2670c517076a01341cf4ccd8aa60f2a663c2bf0e7606bc407871f20dd326617082328d1f198c3474c7d87d60f2a633c2e105492bbe3dc8aa98e4204ea4e4c6b50d5a1884347474b89ba136c21183ab00320f62378c07d0aa60fac82783ca8acb093c0ce832889a307fc9104469823a17d422a44038eee2072148c4d1199a336c63e82910806159464c8cd50566336c0fb835706b20d6c2348cc7062a2aa41118aee88d33354159811308d115962688cdb052205ec668440399aa334466682ab080632641648d0b0a0a17bc3a58cc7250e15946338ce71a0a15441f186790de2421a405c7e90fe51d2e66882c91a1614141558cd513920c542f782930e96202430b867b19f1100e2018ccc8ea31b5c323874f903a1ddc1b347258dae0d9a201c1130556100c267927320aa3352201ccd50556044c2348cc7062a00e41498751080511a6943856519ce34141f1850319c1100e3c2927325120e2a16cc3ed07150a4666681f705b231f435d81ed0e4a133c28185051a0a342c2b28cc7252a202c64c846919e604742018cf9091e0a44938874f19ce1edc516c47d08a9202e08980390276436c1484725999a202c94a8c990e4a272608e846319e51c9664c81f705b231f4676810908c6360c67980330bea0a443a787b708aa0d5c1ac835502a22bbc57889c90296063c51683350e49360e0fb82d908c633cc2fa82910e9e1d2c3db880908aa1e0c8408d8308de342a6c1c617093633e2585c0cd04064822405cccd18fa044c01c82af02761c743c0908104b24a2468244d189a2336c63e8b0b0556202c68582c71932360c12c8c9919aa341482ad28919c1) (ReplayFast.packedGroup 6 0x4836010801b01d539e695a8e79076a483295ec15d08ed4ad674192b51e7d4ade7968e7d056e3b423d6d0bb0f594ad615b8ed48eb70d4431a875b241d2cee59d8420a3334ad4794500b894a0d0c8cc45c58da614ec2e2900b22c9450e3699142a56b32d478152ad83d20bca94bc3950c5e11e2945c6d9099549fe36c84c2a4cf07642104eff876e0ed477f50039b7a3c0c1db8f289c17400c705525b8c4a144a928c12903f13ec633e86791f6148ae19f9198945b138c2708a2c8747146c1d1506787c60e2a805c76b1009384e7098ff90766402a801cff10766400a7b4d067241d3d967b28f690766373216fc75505bd3c5e0ff8343103d1f163e2876e89931b3c2644ecf80c208ca6efcfb31bbe0edc7c84e799e2e39e415b8ece9e431b5478040a381463c8478483e11e7101960328230a41b49446e351f19bfe0d8a70acdbd23e23c0a6ffc4030c9537ce6ff8e15076237ca901c6cb0c1a191a8f6cedb23da36ca78acf3d1e2a0ec478451f3a0ee0e2a8f8c3b31e1947b61d98edca3af475c26551d5806236da8e3c2071e0146fe1ca8478a31f081c8c751a582420a927f1c3b5076e3f8a8ccd12f213e1f1a8c7c6dd231e1f1a782c12708b93c0695684ca814f18c432540a381463c141f38f0081470f8c1f68f1c8007029c00180a2a293446c2655135a26a192a8a1c5c50c96450640a87fe9c931f643fc85c49c8f39241f18e469c9f0f9472750d180b60eaa08fc21b023d185627e861488eb140423a473b857e1cea663c501198d1be61f186f8a19b125c8f850a98b4e4a5a83dc2012419415610191be89930cec2644ca9825232a264cc201193130661028c188fc712643f1463f89fe18fa0adc35702b5360e01a8d82a09300dc93f5001842247527efc0d724053f2e0c791c69f73080c8f64df786a642a26f6c33d245537ae0ff91a4905f0dc4417482d86e220b2406c21710191f1e36e87c69b1b037c8664d8b8dc245226c0cd811b16248419a88949b170cdc1a188749b0324244a4833d10ed091e03d8555048d0f4e1e980e3085d35d6284911e9acb147428f86c69aaf142c92f4d5584961d7a6a3c4c70f52108268dc197091d344627484e10a89338603183a8998307a40f081c49973017c0fc4caf8416036c0fc4cab997232ac65783b51fdd32ae6558dec997332e46558dea997332bc7ef4cb587623c32657c3b707664002655ce09076237da654c1ef03da32962ff82a6994712fc06f81f89943086c1bd852d207d326624c84c698e71f2c3d94c5598aa0fb41f18fca98ab3ef41f38fb8989f2b9c0668a12989b0ccc19a8a3a946f0ccc19a8a36988316dc27b4c19819a053c8a34c15819e16942104bfb8d5e1adc3464833841e20cc9178b37897a2cda5f9c20d21692a1e2d29198945b41140c247e3831a1eb23e0c20103751eb610081bc8dff1b548f346ed8eee426a374c4bd180229c42528c068cb30adc667463f8762450a31ec1151459114e3d784528c230b1415245578bf6189a26bc4d708d6337a26bc0f10a6213fc1d885570c22135c66c8c81001a00d40d78115057245022accc81036233f226bccd308de327401c80f1076213fc1c487850e4218442ab8cc509ae045401c8c8119b2156493345578aae18462308cf68b531b548f945578aae11bc64e803901e20ec427f83890f0a1c8408a8cc50b52135e16284d68b53156409e855d99fa06cc66c4559999e0acc66c44d78d7207bc2fd82e1054a0a8c00d84d68aaf3314669823d18ba11a601d805908d1146623e9055034d002e2a9800a89af08b4135832e88370afc20d40f1897e03c2260c2e1062111fe01d8469820a01da20fc2e1054a006c64c441b836619ec8374119897e04621cbc50f0086496a0c4c4bd097e10048644159840a412208dcd8d1b1619f46a3404f872e2a8a006c00d009e36c41ff81891b620ffc1ef83fb1a06046c385878502b2353a08dc4bd097e158c1ee80791b620f7c1fd8d75256e34f2027c469001a4a3c6518d091a0632e41f98555023613ec20d8cc108d632ac01b804f20f619f4654441b87e6155410b841b0cee32ac22f8cb506ee107a234cd09001a340c9478ccb19fa11a42368cde88d30fcc2aa807b09f60dc401b841b1a1e118c67b882f0dd21dec3c2877f06261ebc38587f1058e02942c08ccf093e11a223ac6770c2111363768386883f17b4842441b86e22d3c83b882e878b0b84116404f809e0ec4656439f8e164a2a1cbcc410932311a0d5d2b52101056627f8158831300dc66f4159870e0edc1d88d57254e31b208cc5190a2e03c666283af19c903be10386dd06ce427c89740a183120e1a027c4bf076e0ea402d8c54801b340c25f92b9001a32e465780a1009e32b41d792a7194208ec62a404f998232e465584fd006e49fc3bd905b07d201f404a81e703de071402783cd0ab2155c26b84d507920dd425e83b1083603c45fd84fd006e49fc3bd839701de1b9a078c44b08e503be0ac84fd006e49fc3c087cd0fd2313425984bd196a0dfc8688ca5023203c431780ee81e311dc3e087bd0dfe1f8c0d584c10955013e08d84fd006e49fc3c087e90ef61e1c1ba8c4d096612f423e847f196a0dfc8688ca5043217bc078863d0c7e1cbc2ab83c50fca1efc20f847508ee0ec4027839e883f12fc6168499150d046e25f85190a2e32841d78cac81e3)) (q (ReplayFast.packedGroup 6 0xd4c2d6874904d14ebe2d286d30a7617343ff88050f7a4eba9d9d22d01ed4ec60b18184a75f1eac93351bb8dae46ea9d6c53b0c954eae0a581c6a3b714f48ed53a98bf60aa29d3c07700aa016c21953a580b601da9b0c30726c137fe6ff8366a747166c34a53a1861e2fca9a5c6d326954e7e108836ca73b188c34a533b8dae482226bc7ab0e8d04fe26b8d02827304fc00281388a9314842a452498db249225e3c50f080a16725bcca5f16f20cf45e34aa3866e2a8a987d33b261d4e6e5328bdd093e2f4261ccc39188e127c54d5399981a2eb41a18a72a6a714fc2e4473b8a021cea663c035198d4c662b99352a5ff1b5498c51c58da64bfa68dc5ad23890a6631b82988a5b199468d40658a5a0192832c37b20c943c61a990f0a72f188c16a4b6796ce4e5c5de4b6785f60c1c5b3539785fe2d4a9a8d35125152d8e5b182ff060e2d425b1cb6305f62ec29cac53d0a824e4e6048c03093229d271fcfa71c7e0fc47c5539184723aca60fc3ef1c7d03460688c1ea71f0904399877097272eec5c9833515014e3602c9368a71712a49c4c7cb0efd4e1e01c8e7ca70b14f48a153839b2606d49bb5379835e3a0a5b7d37905f60c1c5b75381a6ea3702293c527045d4dfe2ad872d1019457636c915d0b95201e4039344a6fb1adc35786909c931b6472484c6a6db4db46e244298a4a10a42e0537b900e460a9bccbdb05fe2d5a6cbcd9707623672806c3b707664032403c807268549f603f927ca26744cc68253779c5e08ec70f53759e6e08ec7595373a08a448a88cc50522314dc62828f3ea6df3c7c11d8eaca6db3adc11d8f3c8e7f1fa439f4eb585aa0b841694dad9d4e370c6d682391b653a9e753823d046e3ad2753cea704763b9a9b5c50309fe3cf29b4c52704614d9e7838eab047636da9b2c5ed0c2d4d8e6da8ef904763aa29b0c53d08054d7e1838ba4a69f0cd49a7535d9dc236f411b8eaea6b74d5c6de53599f1637641db8fa49d8f150429f8c289d473b1c11d8ea2a6af3ca411d8eaea6ab10e486b53538a06434a310c6210a254d4636c9174a11f1b6c8479184a69f062c268534d82a24442201c6d708060d9a9a5d28b0a7645d29a4c53b0b994d1e0c684990f814d1636d836696d718bc5b553438db6172a8add15b0b9139761d98e5ca6831b648e7533f840e464636e91908b8f1b6c2e3880723054cf60f081f1021d4cee99d83370686294a99dcb9d066a2a7a928c0bb082106ee32b818b03761a125d1d25105511d8e8ac876322cd295e5d183370686295a5d1caa5066a2e8a97ac50d0aad45c636a91490dfd1b0e4d589fc812707a40f88093208910962b3842507a915a636186c10ad2094c97a808903f13fae10291709ca7129c50448319ca6406c41883f307de3faa99cc33b16ed45c604d84a322e1100e2018648a66f100c901533593fa0d144e652298d6e1abc914533382aa072a850c6cb214126ae4d589ad067a279237ec6fd22cd4cc619c833b14d54c6636b931895bf033c0668adea65f00ec06249ab866e0d0c4d5532d8c1a1b2c10183032486100c8f352d186064b42995c49714c54ca610384caa64f165c27b53258daa18bc78053238292441a96fc14905a919ce3f086730c850e8e14a92df0659014602883a29a8f1b3c6a35321840a3c828e3c6d7238d4c7e98f83410686269a98fc9bd067e27728f8c1ff067e47c298ec01500460312937c00f24dd4c6e19d8a4ea36b1adc35791b4a6331b2c5ee531786722e0298ac33916e928fe2528a3ea4a31b0c360812524a1093e1278092a6273ecc72183f11f1d4bd604692f4a3af475c1dd5311851a2d92987ca6516fa0cf45ee530d89322eda984d309150a4c2e19b8a50a613402c19a8b96a60f1adc3579270a60b0cdc52753038bf60a92980c0df085d2c1e5838b1916fe0ce453352ff8daa1b5c5ec52fd89322f528f8c6d723e14bee06d8066a5f315dc5de52f7868a2f8a97ac56904a54bce29283a697c32f84533833d16fd4bc6535849917ad2966199833f06822962977c6b70d5e1a4a976c6d70db6303a5b5c63116d54bae253849f18394ba630f8bfaa31307fc19f92d1231206da973c33f06822a92972c1ff067e486c96851bf94360d0c55b4b07a37e28f419a8b06a37f0cfc1998a54a1b7159c1ec5007a00e0ecc7fa47a7872a10843d387a30f7a1f4c86d91bea5c7020c04081f8a5c3017c1d552678c5e0e549338478a4ff456c93f52cfa08a4b3c015472b82ba1caa96fc1e905dd1bf637e923aa5bb055c1794b2b8942125c595472b8932063439552dba2821922176c2f505d94b6620187c6a5af088c90752d3872a4b4c26552d58a3a1522969c7a92389372e1118dcaa5a307fc19f8362a59f050c0c2429986160a62915c30324554b3627384ed0b813ff62c8868c96771b2c1008b3a9fbb115c1e7848a9f83086c10f82ec96770d14252860d1676131a620c5bb18813c4e14e832c9c9f3f3c7278fc09a37115c68d469b82ba46fa14cc2992381193678983b31e0d1926326869b0c9137d66fa8ffd076e3f72963c6cf258d4b2e17f80a6a59308044d652c78942130a59dc7d70faa20543f686470d4239b23d6c7ad09891e967e587a51fbd1ca606b815d167506ee39481ba947f28fc91d4b3b872a18d459d52c59f4a3e541d88f8aa5870d048c752c18a820ef295fc6d50995) (ReplayFast.packedGroup 6 0x43ee7248879127a2d1449a849704161b3c90080b921f64ccc48588c909860cec88051c386f20df481191c309dd516ea3688a50b4e524c4264e499c9224f2900c37d06fe195ca324e499c9240244a386cb28f251b4452835306fa0dfc25a8201094a131c3e987db0fca4904a325009a8da22941bd837d0b3e169c2d6894128b624b27fbc439260139263388e4909de0dec1be90090b6617842164e4986f63fdc8048e491b1a2502804c93d04021b3c49484a728da22941be837f125a131c3e987d50f4642e43f68fdf240224d4334890b037a0faca384ff7925206940128379002e0df4a4d4e49927a080449484a728da22941bc837b0b4e15dc724892520120ec47fb549b818a20c2a36c27928d952661bc837d01721052a4bc37906fa10544188928a92b1c4c3ec84c6a92708148ae54918422523e186836c921f0df41bf890f0cd22542a46c5730b95522e0ef90b4a91320f45a2885aa90f521c4cb86d91339521e36986d5132552169b693810cfa4d8aa41c20d06d9520681b8274a0230f8c808546d84ee51b2867d35300de433aa3fc71501f151f62d29340a8f7456426485aaa8f318bc498546d84f651b2a3bc15508e551d65a28934a8e74d2c4a35471867a48eaa37d469126951b6426946d00de2492a36c94128c624b4067893d28d7081407c87130fb248d2a34c37d06fe342aa33c09b02b1518e2df9462a8cb242c32a86691269518e1bd837d01d210d2a30c37b06fa16cc21a545f8b6610b25a2c197168951767fa8def1fc30ed47f050cd840e0cdc866545b886e10b28e5d21d239647fa0dfc0e9037d51661049276a8af035484e81290d2d515610491b6a4ab0d0c5174a59945e296492a4ed79dae3a1c15a8e709daf0acc15f8ed6a8a70bc4a28c52924d9513e186911c814f18c4053424f833a093aa26c6d90a76475aa25c3372475359e2a091d697c3023c1ee43ab87f20eaa2b0c3ef07ca359a2afc55f0ac21b1a5d0c5990b1a13da551cfd11f760fbc72546fd8d9e129437e4a5597c22a8c52a834317412a8e19a8aa2a533137494c4f09a6d63c2427d8f0697070d145c1468f8dc21a3aa24ce8305663b52a23c039070d10ee06f85b308764182a22c24b04e945ae067916b0f5248d2a21c4a322b9510617f8af0a3cb4a2c3eb878f23c94afe10292be9d9f058c767478b84224ec21d0c78b074150fe00c801100ed50f62118ce0a8771104142843ea873108c1d7454589ce137c2a2474b8bca15321d5c74b08460e44007801124f60eaaa1bc71f027150d68c080f4a75b18bc9d64687868a18343435185866a4612526c581209643b20dec18b067a06f2517ca2f14b24cc4526543380fa06d41f480a4a86303b4144542f8a0e17642ce52598bfe0aa2909c4df0b3911662f6811524b1066e0cd8459091903d607a81d101f519fe36987710ee620543fc92130c95182e30585750cfd45e6368818d093e1342241c4c722f2120a18fc335230a062c18f472b8daa1caaa16c2370476192a789c6671e25456e8ad9146a857065c857942984b20722a13c307213550962d391758db245d491a54239252249c01542418a7a09028a6d14d1e31508635e938d05e1507e2b183daa83b1ad4196541b843a096aa0cc40f2786105a9b8c4ff26e1505e1f88f2aa82b13ac271854689df13bc270859ca77b08749de5413a2c2070aa08c5db0a993c0619e8b768e53058c1ac86c721160bcc185832519510b7e2d68728814f1b542a082ff0446029c7808813039e0b7aa07c5550b01503625f93faa81700441c8477d8efa205aa04c5e5088d501e2f68454a80b143c93054038802500602180c4a7ff08340e3509fa46a427c9a245bd86b616f436353fd841602dc0e453fb8a420e9a9f8c19f27e14fe612a875ea7ef14342ce53f5834219b419653f390561ddc1b253e786fa14349f353f1833600aa96ac5b325a94f2e9e584f6a38702e420746698342470a332c6650cd213da9f7c5b320c141262829048a7db037c21953eb84d601929f4c5610ac6122a9f3c56309ed4f9612c8c7ea7c71edc4074615857a18523e4d3d70f924f629f0c5b3274d4f7e01f93a4a7bb416c3f79032a7b717b425b84b9089d31ce25b84b90bda4f64639844ea7b312dc25a867709514f5e25d84b70aa60f1a1cdc4bb09720e6a8a7d14f27a512ae0d884aaa7a712dc25c811508a10f261e487c9a0b61f229bfc50f080a0e421e6c5530799238e94588e308f1135e06b84d69dff085c9bf46338b0e18ca67cc09119f119369e98eff0c994f560c1817b1cf14f4e6e18db7076236e2545c4e509ba152a300c395151517f630085fd0d8d4f462fc85f70d8d3f763328fdca33b080c8ce515381ae454a9a3c343268d482636d9208a64f162c99353cf872646c2916c5a50b954506101922ca0d745049a44cf399e641ac63e522da45a03e291ac6d924211d3e36a83030e9e1bfa6fbc4bf01d248d23a2c53d0da6033485587451bed4f3636992110fae1f6440a87f90c86484e35285cc800715fc9098002a797008c1ed53c9838a4f1e04a829085bb0bdc16e53c58b4e03348a853c38ac60f729e0c5290d8d4efe6b28544a56b14f495a53bd843609d296dc53b25b64d229ddc53d1f01017e02f83a8a773169c9a453b784060d929dac5a70b961d1413453498da64d2226bc5ad2402135c13447498976)))) (q (q (q (ReplayFast.packedGroup 6 0x4b4a339c2012649114e2a089870c5e1b5422986730c961084376881c88a70bd418382ff28da1084483913127421ab484541d38a82007c00b886700ee4c8483182ff120d00a613f81d3005110ee1bd837d28c610ec7fb93012842487a0e9cb4502a2074c4c2898d092e257c3678453084244bc3e987d90f461fe4277899d01de082400f801706f60bd417d8903276201dc6c68979072a346c49a88ba89df14fc43c85cc88a70d749d086e30d3649fc4ce41d3968a1b3c25a84e109d2074c2a0854b08a60bd418382ff28da108489893a10d5a1b8c84584ef11fe227c47988f72156169c31786550d51114e0d28151055619cc21084530616081c8e393250c6223ca229c20706fe3eac74581150272471c99287190c56114a339c01f06f2005c1bd830f258a3e3c7cc83b320ea37720e9cb450d9e12d43c8867303a6081ca36842127421b8c4a789511152257431786550b4e48023c8c2f5060e0bfca36842122624e84356908b11dd19ce4a78b450d9e18bc4a88497098e1f5c3ef88150eee192c29e895d0506509c210402984fe19cc43e889328de221436781510a821e4c21087910ffe205491b864b0c0e0bfc439947900511e4e2a08207060e4c923c8d46d084221ac8558283111d19ce13f86cf0402129426387d70fa61f643ab881521821fe4339834328da10848988211061e42d435686e3211651b434d8791115222b445b889f05fe4eb23c8c79112ba410447747918a8242ac96588fe8d37257c4a39155133919ce13f867306f205441bf8472805313cc014946d084244c4108830f216a0b3c356908b055119ce25286cf0402131c3eb881506fa0dfc3038b4d0c9e195c32a848b121e25fc4c685c58a8248da143c307201509fe34d8983133605444ab84b91116265ca4486cb22021384274854b0a8209fc4c99071050e217c3c9806911f625dc8b285c50f1a1e4440c867291f70dec1be810b26011e4e10790710a825224365837906f632ac83188fb02ba0bfc9d69143103615dc3df896b252e10e44bb4287a0e207f4804915084ff255c2a0888b004a005c1bd828704fe217c0378dfb072a25dc52c91c3018a367213fc37d041e10ec831897711f60b7c13f88b2850f255c2a0801f002e0dec1be818300ee10ec4bb83951f320c1c14384208d37265c0a8837906fe2d1423986071306255c2a0899b0d96262c25b86552566264c1048b3f12325224321881b0f7e1dac3c9896b238625dc34d88fb20c601a48b2479390361e4c4c5892d1f9625dca3081eb28b14acea44910120e214ec959548f8dc62fcaa44c62f130521364318979019a21326fac37906f60df46fa4ff786f60df47fb51c3886e470a804c0cf019a4022a3cc309052a0b3a895c33d225551d61408862a8e7509ca36546f8c5e2212a32c19527fd516e06181caa5af1084108946d11764b5ca478902a5af0be496b542386f20dec084810519554b1e1408420a4ab0d0c8bc411d8bea047290fc37b06fa10fc22480df0869480629e905ea2030d341a9946d116543b64c58669123141c62d285a7201325dca3188b29d13054418782ca9c93088c7444a5986f6470c6c6843710be026c4b5494b813630624a3d46d1175250632a86d10d0524f61a6835328da226a49ac27f00ed1d360f786c6823b0474149c31505261d348764931832a0ca2496c99b0936262a494c2830841249692a8a58921741c424548a58aa60f8c2be48798b4e16944bc884da8c622ea3d6c4a5092e5222277c35106a6227a210d46d0052007c0128017114a1eb449e89250842213443c820109de508c8048439087a24b44a086d925a624c2277c93d109a21e4100946d114a128c26287d30f4613bc49a8fdf125a0dec3d680df06fa10d42cf8d8d128224f44268879040251cc49244ef89de51a44a5484da8da22941a9837b0f5a39244968d8d1282169c49e86d906fa13bc4a591a3126a108421c8929092a130c3e984b5109a242c32d89470fc139263d68e49109a242a724d46d114a0df4277894b234624d449e87ad0052007c01280171192508c2cd9498919312543d2484d832a4ff2210c93d0f5a13bc4a5837b06fa4c0449684211252213443c91a3243e24d2426c421125224f41bd87ad06fa4c04496946d114a13bc4a58201094613143e987a31fbe51ba210c93d124a0dec3d6837d260224b4a3688a501ae16b4277894b28d2213449a88790932080426287d30f4610841ca8930909b51a40128379017250623d6d46d051213bc4a5801f002e00a40128e492846164436f884d28d2525c49a8095127a08140618879031a12643d686930d2a198c311890b06722322724ce4909de252ca349497126a1784963893c9c930f7c277894b0dbe009400b80c50b261a4c331890b127a13bc4a5837d234624d4a3688a5092a1e94a2d47e5840a03da277c4ef127a392443c849728e913be2778573127a1b3ca3688a5292e02543f290fb10991f9672480b710f113bea3688a506a6480449e84ef2012392443c8b45126a125c3f28947a8f2251a3f2c6cf096a1f943ed84c289df24a427789411c9221e4a3688a5168a24d488087d30f463f7ca2dc92d28c207ac0f193aaa58f0df48e1921f1259470e1bd837d28bd4406963893ca1f703340a7c205029e131a277c5c3127a392443c8671168a24d424b945b238643ec2778109292d) (ReplayFast.packedGroup 6 0x164619e8b1c8a6f392c7e881b11d1913be10081ff03fa27da198c21f043a19b419844e183fe07f442444c3894a1a12240c6db23b1114e2298de1076a3efa229c3b3076237a221ec53f284910861da8f86883b390c1d88e3c86ff375c1d88ddc86fb0ecc1db8f9883c3078485a437b886a111a1bcc63105fa191a053c255236500a617e909a803f37bc6fc83b11c21005e00b801f084251d400b801f28da22ec0668029132e08142108d8b0282257c4c292d700de51fc3ac401f802e265c4af86dd26521f64389801f10c6029c037827b0fa222ea053c017003e218c014899712be1b7499487d90ff21c4c10389850ce22674688887922d64d0c2e6884d0a6e03e407b86f100d20ed46fa401f802e265c36e895f26521f643fc84ef050a267200bc01f002e00a4053837910ae4afc3ef8777284e52442104379803e4b1c1b7c3072675029e00b801f129e23cc3188541014e0bfc45691c728d900962a082ff2641007e4c180178052007c36f801706de164c2e588db050610841bc8095004a0ccc349866312310de61bc837d082a20c44b5402590be40248dd8420803f005c4ab801f0052005c4c99071290e0dbc880862f097214ec224844728c6172c45988db2156417c3ff864f102a4eb4181919b0841007e0148017132641c4a43910128d2262c31784b906fa0dfc4ab8d110a76404c80f848120bd005e36a836f005251a41bc837d083a216c00b859b0b9610544218095018620f4100818d093216a484184e1057e45c200bc36f083a00a4a34885b0daa00941bc801706fa214c24a84c30fae20541bd801f203607ec10380c508421e4437090b50c0e0bd437f441d887a1b5490887d7102a08141b78029003e0dee01485cb083a1b541b7837906f60dfc2c98d11089232ac0c18179273e4b1423984210c0e0c0c91b853b11bd007e2e5837906fa007c41888cf0b220c0c17a8452803f007c0128017018a052c2c882f500ee443221ec02906f20df42cd8415012a00a420e859b087916468b884e98c0e1a5221ec6d524221f6438987d7102a1ef4102843c88a74e7c210443d8c5e1a5407b80f50c0e076491b83b508f110761b7802928d20de41be884f12a2081420e859b082a0254061887d0d2a181c311917109c2232a20ec94d109e4afc3ef877728e651a44a88495257e1f6438982050daa22a420e84211f7203bc04d830310fa13a4465441d850647a44ae436f86de255c1b78029083a0de41bf92c7087a164446d443d860618bc445854123e110761b7895708a61bb21b7c0290daa172c33992c726521f5c40a836f083a21bc3c886070b89107636a93290fbe1ddc103830306cd0dbe36a93290fbe1ddca34836f25a2235a1b7c6d526521f4c3d187d70f7a1264915869b1136518c4689267083a16941e088df119e10f41b7469b840e1b541bd86a90d3623446c6934b11bd1bb60a59423039519ce2e5946911962544339887d093248ac96346738b96232c1bc837f029611cc30392c70cd3081c3a7441d8fa61e8c3eb87bd0839172e1bc837f0b23188c299c15108e5107694b839503b21072279c6d5193113a61bc837f0c4651da270c6d519321f5485c8201093206342d482b90371124e7f5809b0572420a21dc6df13b50dbe1bc837d0b221032014c02906de239c4d184f309c2189c182898706f20dfc4cd89630a8219cc21d889686df13a4376825d0f260dbc3148493130a18d44818669131a125c2e5842106824492249c6290c5e18c447984930fbe1ddc29984210b970c34898908a8a670d0418187c686df13a4376879306de21ac40d87db09271b3c99484c3257e108414087ac86df13a437687930d9e26144af836f0b5a035c3d3436f89d200a4376879312be19a44c684f309c2189c43387d90ff21c4c41c88730d9e12d41b789790b96218c42682050a6626748e1946112e207ac0f184930e5a247c10280f72146025487b88928e5b128410287c3067646b45a483eb01ed19a61be837f0cd22d1448f84c91125124e1be837f0c9e1954249898c8a6743041a985a721c242ac92287e1248203dc92985550a6e14cc328872c8b970dec1be93011fee36344b8921f133a15dc2cf85ca90e700a427486ed0f2613cc27086270fa6204c435886786f20dfc8ac843b11251e4e1a989971306522436584b910ce1e4c409886b860a480a433c99706f641c42d6899312ee363442f932d12511e4e1be837f0fc2490432a90ec8ddb13a427984e10052189c1bc837f0dda1e4c433946d11662cec21d886a90cf1834365834110ce518c45688b325b2479a433d2c32912260c4ab89772406206c40e87bf0eee4a5c0e792428f2722ec4cb92c328d91bb618288bb060251b2274c4f309c200a43138141127a1b2c27486ed11a6236c25c87931136518ca3688d1040e132c3e987e10b4a09ec46f479391a612e446588db0dda13a4365893d06f60df43c8886f094a080434d84c711a21f4c3f0859f0b4e1aa421a88df1086031c8e190a3119d1e461bc837f08751bb61be837f0cae1954462866911ad1aa61bd85a70b5a237c6c688d089d318bc469445389c213a42a5443b829611ca13fd0871bd5074e14a82ca805300a44b180291346261c317827f0daa054427084e90a82152c2298897040219cc17a830705fe51b42108907117e08440b1878b03a610ec4bd869b8b5a)) (q (ReplayFast.packedGroup 6 0x48d22f9c8b1050617cc27184eb0a8e087c10e88ad1156237419d8345123624c444645f39162218c2f988bb115a22ac44948bb8506505245bc0c3116d17ce07d85a70d9e086c066820523d2456491288b5012a436407b85730e2a521440285f2916b03ec066821d04b615cc87888b5116e22e64508870916f08348f148b5914223d2459c573252922c614188ab1142505427184f50c4e087c4549035116205dc4d092b5133d22a64548840916303ec10f821b206a05dc76b8efd0c1a227448048a981f62374453c1410e8a2302450c21f0436513a44fc21d1d7922761118ea89127087c10e884106760d1442389311075218e4cc8863112622ac46c4893843e087419d8345122e24c4444486384360a0c4c882f7132a505429e8f5a85ef03ec10f821b0446513c47c40fb81f6228417b8277127117c617d911d11f10bde1a6886301f60bdc4508975097609e442e80cf040609ec4c886db23061dd43b687730e2a1eac2f848639142224c07d82f710c6245c44f8939066e0cd44cc888904f2227445348a181f609e445045f18ff217c2450c0fb05ee227c450889301f60bdc10386dd09961f7c3bb84470b8622a484d48a1909224ac4a286d5257e1f643fc915f114122be29e85cc915b086c9b148ab843e3a22454c21f04360bd417d911d04f623f2453c27b0889228e17d88c0914309ec49f489f84ee03ea2f9c5310b9917c607c821f043608742d28c15245a467c2e683730a6213ec29a823b1d463a9477f85f10be61f8244ec21b043a48a40619480912703ec13d8892913718a4179473d8da248ec39e89170662262244cc18b1fd5224e4499415112f3ca410d8ee104723aba449d4150436060c9ad488f843e3b4243ec0cf228121e64448335122d21ce17a911c90df21244238335107521ae101934490d30c1c29e848090c7087c10e8329065607ac35b93bc90bf01bc426485ba6ee364242bc01d002a01da427c06f1c110bde07485bf277909fe2d2934281f722c407d886904fe218c451821d0dba0bdc45e88530dbe164c450825b012a4d3c24c86930cc222ba17bc86311461b7407d886903fe087c10e8343094a0bdc4508331065622bc327917923ba02542b9941a85ef218c45180fb10d207fc17b8095269d03ee45880fb04fe20fc45584a1092a22f490288ae907f030c2ca941a81f721e4450827f10c6228c142883f040622c417b809510c6228c10186dd098e1f64389827f043603bc07d82f500d23a9c415c5e526b90bde13f88631146506c2b98593117a0cdc32b91dc84ff087c13f82f710a622844158869109e215c42d886b1131216e43188a306663bda427c21f109d215e458827f05ee20ac43493a3115622d443188a3040e1254457819727fa427c41f482b85ee214c450886311460cd417b827f10c6228c34a859b1156222c45842f784fe218c45188bd105621a40ff834310ae226417b87750eda1c9c3ae885f115e0cc44508ded10da216c458486d856e3bf242fc863114607fc17b876f0fda0d0c24f86551cda22e242bc8bd105621a413f821f10be0b3442b88b090bf09fc10f82f505a120ae13f821f1056213e17a887310c60c04451482b917a22d4415889910c6228c43c88a1066e430c43788791142195c43188a3066e1b6c3b787ed10be1a02415c86d04ff218c451884f117a09fc1a1833710d221e4450427f916a213c43e88bd0c0e218c45186db04fe21a443c88a110de195c340882b0eee430c40fc21f05ea05560aa82ca84ff213c45e860710c6228c13f88af1126207a13fc863114622d442788bd0c0e1b6c19888a10cae223c13f489390561ddc6f5488f894a22c243ec4f509c6189a40fc49f12810bde43188a30682087c10d881f05ea0bdc88e889c90f3087c10e8930909f21e443488b510c6228c10f821d2242228443e884f230a096c3b985730ff24d4c453488b8946449243cc87910f922162cd80c3283521f6431828890f321e410d84eb043a02dc12d859b115636a42388aa3021642cc9b1487990c6228c10f821d224222841998623113121be10e85730aee096c06188aa90c7087c10d8863289e2272431c863117221bc17f8283116a50549dd4863861e226443182831169218e43188a111720a34437821f0b8614f4a0a8f7090df218c450821f10de21e444c8283116a0c3445c9415113a14f41468ed490f30c3c437c8631142087c43c8899059a0b2c31188bd067a21ba43cc86311420ce419d8869290622f2439c2cd113121be0aa886890db087c435c15505a5219e330919a85a305441684863843e0874431832903be0cac355830f2169218e10f821d126221a427a84e31132448445e834510c6189c77e48639132217e30688b886630684198485b86861294100912b268e1f0445088af030e0cc242bc8570fbe080485088b890af1ddc78b830f1145214e10f821d2241213e36d8095017609e445588b110d22284251934e8b7316e413a484d8dae450241cc53d1071210e35a86ad29160cb241ec5bf21b520e610387c78b4a12023d6c08723791e9e6068a73093e30023c9c2250f235144845474f8072045491083888e5b2c8c0778b0c8de300fc03b46ed8dba4502354c34115091a6e11d8eb08ce700ec12d466d908e01bc4864647907601bc43d45cb90ea245c24c89148b8b219403789608b5321b446c849911a9) (ReplayFast.packedGroup 6 0x1c5433680f284cb087c10e80272242242407d828512360994488827f8b360a3a132c5a70402128c86e924901de1f4c11c82648427188c16641bb8ee61fe43ba871501f608749a188b31f7106de25c84b712f9009e0db86850f72009c2f98365034a3604198828501f60a3c2b98213121224fc2d386cd0376127c3fe9156837703b41ef8939094a080437e81bb166249ac01a839f0f3d084e147857307be09fc6f5876f0fda1db43ae81ff0da20dd407d8213122e264439e86571bda459c2d385c7093e1a042f7855b24d614e429a91fa84ff37ac3b987f90ede1fb436883df043a130c2528657123609fc4128f60866317cc013833106cb06dc34280270be603ec05d83651292248444a8285051e267c2b989990b4e081c99988e506664dea1b2c685036e02ec01385f30be236041b2890906764ccc463436586820cdc4674249829636a20dbc685004e17cc07d825d043a0a2441f85951b02096c04a81b710ee225441d86d1019a080c1b287750e2a191a0dbc02701f609742f982890d0a20fc2ca8d810b860f7c3dc81b70492227c77d926b209a15fa124c0fb036e219406680270be6138412e82890d0a20fc10e859504b602546c0824901e61c3c85c87e3133109262e281b78be6009c07d825d05121a1441f8d81036e212412480fb10920334484818b09c2097410e82890b2a096c04a80f30e1e42e43f687c0849301bc49141b78be6009c07d825d05121a1441f821d0b2a096c04a8d8107be1ee48bc81b7113e156c03f926b20a209220dbcdeb0eda1d743ba87150e4e45e42f984e106ea03ec10984d1031637b48b384a5036e01fc935885d02261e6406680f300da01ac3774685804e17cc27184f1112e1a144a489270e860a1449f859d0aee3caa3a1c5f3129208747798d8112721b3c41187431136096a342c897004e1a142f980fb04ba0a2410e84e309e2167412d80b71b023bca342c897004e086c14286850bb6215c9ad4897912e231401385e10d0b0874142825b012a4c7445889990d0a22ec46548b1812a03ec36888b1119622ec250905510a1232e4659124918b17cc011821d002a252444b85e104b6410c49c86cf1046226a44bc5f301f6097427184f1043a0a242ce810904b5191e32380f28f73009c3dc88c5112e266419b8916912f23142f98d8101f6097444b88bb051202dc9fe819711a20cdc199933311c923464908497122922ee2f98d81107e22ec24a84a11242263c199819728b2239245dc973066e244244bc8c5043a22ec14288cb04b6176c2f080ef05ea225a465c6dd040e03ec04a88cb066e238442348cb81f6238443248bb918a17cc07d825d051217cc6c080b71176232c4908341119f4ccc46148cb866e263c36e82070cb646b43e187d3098d23162f98d811292242449c833b0d9e208c463889b266522ee0cb93fc8e8703ec12e821b10920a2406682050bb6178426393570e851ee63dc85f18be617c44a4887712723bdc411c0fb04ba125c2508933124e065c41f8822913703ec04a80b721f621222f8c7b9004e17c44908895133245fc3b6889b115b0254414489b8dba12d407d8353043e086c10e86851efa38d471b8e390446098418d890511361f82342c6dd01f602dc82a88648be31ee401386d10be21dbc3f68685115a025445d80c3016e2314458c0fb1162245a462c4970942259c45fc197117b08249d548bb812a03ec43a8889094221fc05d8b0b107522b63dc86d10be21dbc3f6868501f6087412d85731052222410384a110fe165443dc88d0b4e171c29f887a90c70c040a488a29053052c0e545f1843e086c1b0917f05ea17c2342c6d10f72009c07d821d10521a142b9825b012a449448b8889016e22c2414c657224a245a411d23305111ee601385f3034a360443187b9031624248d789168f7317cc01381a51b02218c3dc8775105237ac49c87c10d9e0804252916e8f7317cc01381a51b02218c39387b90eba1db44118deb0f83087448489390cae1b3c83d88b309851ee63ed85f3004e06946c088630f72456449c47b98e4e087c10e8deb0ede1fb44568917094a41ec3e080950262096c2b987b90c0e0b4c461886d90da3b2a456cdeb0ede1fb48b380fb0cae1b44393821d09a212942538969115a1a042b9825b012a02ec458cb0b10b922b626884a5094e25a433b88ad11b218344ca48ad8c0e07fc07d821f043a0b4c09881b7012a096c2ca87c5132209842e3853d13290a3e07d825d043a0a3c12d48838bb6096a268cdeb0ede1fb4368818b043a512c45984d090c717cc0138331834a36042f9894903fe46444cc402781f6009c43189050446087c10e8329032a2254198898f04363acc24c89988f8b086c75440278be6087c10e8329032a220c43188ad116221dc07d8331110e088c0c38027077e222424b88010f8a4652013c88709ea009c10d8eb31d5a11f422e8eb0916317cc441821d06860cc4499849f01f6087c194819510c622b4111821b1d6522b6475834310e1220e2f980fb115a088c44148ad843e087419481950656193c431833111d623d443881ff093e45e445991dc910717cc10f821d0652065445688770da20bec1b087710eae483c44148ad84363d6419884a5093e26222f9c2810be5218e10f821b043a0cac19486b5255917ce07d8863050617cc432899f040a22ae36c8893a3d2))) (q (q (ReplayFast.packedGroup 6 0x196c01480270dc20834a158859096e03ec2d3948305ea0d4c42a88610c5e1b4c29e913484c303ec014825d004e03cc10686e12856097c8e68213114223d4478921711f1084e14680fb043e086c109425f81f6210446e80f31142229a0ddc7450281061e2cd825a82af12743d240f381f609741444029843e0874013912102ae00a4079891706ca2222079c0f30052097c0ab821f043a009c890891b111a0ce419840f380520a0410e80fb0b4e03cc12d8095030e306441d92490a7a21820c3c0290502087412d931d030e055c10f8027224203ec8cd86950cc2172c31185a9067220ec3a2889081e71b6407d85a704c200a41ae8157004e15cc2cd915d01e60c6443f81b521b103ce1308029050203ec2d3857322ba096436c84a3092a22d441d40298052055c43b821f043a009c89089090672231c49c826104be24fc9ce80fb0b4e15cc2cd84e122b900a612f8157043e0874013912110f2098436e802904b615cc2cd80f304fe2232079c0fb066a246c13189108053087c10e80272242055c43c825f030e03ec07983351236169c132886f037600a448e4265843e087401391210176244425182fb01dd03ce10f821d004e44840ab818701e621d418a826501f6087c10d810904463d4a132c157043e0874013912101f6097c44685a710f2061c43781bb0052224212fc18702ae03cc10f821d004e448407d82830b260a1412d886f012a097c43c826510ea0c5411182fb10021dc43b6875721820b6c352882084cb080c07d80cd066a2004147877484bf08740138283030e055c079821f224203ec10d8909062a084e1118ea4830f009c0c3821304be0a0c2c984d111d5084e0c38157043e08740139121122e222447c89390672084c46c425f830e055c10f821d004e448412f8265123623f449f833911ba084e184821284cb061c0ab80f3043e08740139121004600541768909062a0e7c4378265063615cc12d9043111d0e7e07d825d28610bb636c826101f60a0445088931089097e45c8876830f055c079821f043a009c89080fb06a6086c43c84b504c21b740c3825f10ea21c444683170b4e4a2c3e987df0fc21ddc31482ed213509fe07d85a704fd097e10f821d004e44840ab8879030e1b7413080fb066a246c2d3825f04ff15cc8e7425f843e0874013912102ae0cd419f939d1185061e0138593030e13444384187843a009c2c98157043e448419a84d111d1055e10f821d004e44840ab825f030e23a4438839f11d61b7413f86df0b26096c04a934f09321a4c33088f484ff23ac013888b04fe23c21cfc21f043a009c89088e910e2062c13080fb05020a0c42288fd0db247a464c8feb11ea219c47843319b16237218dc281073d0c66493828110a109861038205040221dc140883a84bf055c47c818781f6086c44e415781e6087c10e8027224203ec45081871272245c444826110ba0a144c885a70db646143ba877702ae025412d85732371055e10f821b130212e40ff821d004e448448b818b01f60d4c4ca862f0fce0c6c7a68e3904be09640ab4261830e228449c8889063225a410f821d004e448448b80f301f6086c076809b263a38d412d82610b2626440dd91848633087c4c084b903fe08740139121122e062c07d859b04b602ec42e80cd02ae1dd49db86d71329055e01380fb06a6087c10d815703b9061e450821f043a009c8908331030e14d418c859b04b6025405d917f0eea1c5429c88751076063c90e88870df6220229cc187043e08740139121031606344238915243a1bec4894319843e08740139121063224440c5887e8a6b24240c58876863303cc10f853506323b2a29ac21f043a009c890887511162422198c0fb01e60cc412f87c489c321dc25189268663228401380fb04ba0cc414482f78b2613420abc15705ed1346013821f04364854261c16305e50cc625a88a1043e086c01380fb06a60a1419885730b360e7c103917f0ee21dd440a81dd02ae0bac17982f50d5a1ad489286910c0e130c251887a8987259437f896e873f03ec43b893f124e08041314331850a138c10d84eb043a096c082854726c50bde90a82f28427009c10f821281e703cc14180f3043e087401391210662245c44482f706cb0ce46c588d885ef086c10e82f71e890cc6079821f043a009c89080fb05020d9448d88470b4e1b6487090c10ff652341984365804e03ec10f821b043a362c450941511520d94111828d1e850d9610e890106ca23f429e8f6286cb21c419c88c0866303cc140821d004e086c275869510ae0cc48598ea2866308746d740f381f60974011821b043a0054079887712720804198828904ca24fc49385a7094649248ae85310ae63a8c12d9043020a3732198c02701f6087400a82850b26212412d8095263a472c49585b3086e4e9c491806f1b9903ce079821f043a009c89080fb113e0cd44448331050a164c437825b012a4c748e58881086e0874760433181e6227c19a8023043a0054132888d066215cc12d90431d810cc607d85a711121b7410391ce84cb09fc01342638b4e510a079c21f043a009c8908917043e0874013912110ea099448480fb04ba0a2410f821d004e448407d8847019a21d4100859304b602541988263044623a41b287750e2a03cc44f8237067e3aec18588c286cb509c48e433181f6211c0668747051f) (ReplayFast.packedGroup 6 0x1f1635c81ef06590bf62788c2503ea1afc17a82fd05de2d923e0c1e703de49cc93b874c8f730bcc988478b99d611f467b46f78dee32723b9d30d14b91d6e5058497140d1d5e5db8497177d1d3627884bd0e8e309c60e849f14fd1d1e3a18a85092e29f23a1c499094a3082377c6fd1665196632c8d0e8d8306cc93c44f189e21bbc36044f18dde13c425f83e907c210fc3a68d4f072e3232377c4bd097e36c43a183d48d8313c425f843f1ac113c625e84bf09e20f5436086ef0e8e1d346b592b10ead1bbe36084bf097a13c41ea85e11ac11b061f486c10bc2096464646c187ce12fc25e84f107aa1d341f08d5325621d1a27bc6ef168d13c636084e509da13c427b475989fa343a360c6c10d721d0c2b882550e8d1d5e1f683e71a951d366bd83e71ac11d1e3a38c9507d235aa3a3c3f307ce32223a1c4dd097a12fc86483d728161d0c6a983f319091d0e1f683ef19291cf617882f306160a9a393d30514b518d631a92bc83c30c2442183a305de1aac0f0470f81c6039c0a24459857a116237fc75f0551155e28485568dfb2cac596849b16791bbe51d849f16791bb6251894a8d3b07b40f293c880c7018c65c4685813642c2340c6e124e119b65c383db0ad61a4a332c2092222070a323c2212212148c09f4633809a43a22f9c20d0dc250aa2f8c0e70055172e2ad825113920bda2e3c18d0402120a003c20521e5000600080070275171613d92848b5f13ac291852100ce00aa16fcaab161a2c4457882df162516ae50f8a4314be0b7c53045258a4a4f0222dc45b0bf604ba2d4c303266e490a00bc0171741156e00b93268a9f005c3324547802e4fc229cc017282514d600b916089ef005c31944e1802e4dca049c0170125134600b92ce87b3005c620439f802e20ca1b2c017245d0d7e00b91f4828b005c0a24353802e4162198c0171cc10c6e00b85ae823f005c08f4319802e40fa0b3c01702cd0c5e00b90448057005c01542f7802e13da176c4d51cc50b6e2d59158851f14f433f42678a06414a132cea31b5d098e0fb8cff04723342130c1ed0e9900a6100802884bf080c1b3421d860e20e2012c6310049084e1ae892483bb1b4c9d641d18cc21a320dbc0cf2339061e36e932882bb0c343c54155810e500a079c3ff2809038600b825d01f60382014c6cf147d009e25c875a80470ccc998401d8a0615e200ac01709ea13ac271818709e2009c07986df0b2642bc9e58015003a03ca00ac18701e60554014802701f6008c278821d07b2468c14285930506096c04a801503a2057442881b7124d05760ae815501f6232424a91251255074607d893310b206de36e9054802b03cc0138593005213c40c3802307b2468c4b4897513120f040aa8fcf09c600541c88c5481e70554079821b282a4d8c0858ef2830f00a4442802682bb087c10e80272242084c014821d004e057405c818682bb087c10e80272242245c07d821f043a009c890828512360a0448485a7122200a4105815509e2081c9bd8573016e0f7c0e581c91eee2c24418415582ba087c10e802722420a041428155036e074448d893f0666237401480b72665074601480b7004e07448d1821d04b615cc14080fb0b4e077407d85a70ae6087c10d880705ea0c0413241b782aa00a40ae80b7004e087412d859b0ae60a14076821f224203ec488831912da0ccc2d38807036e23320eec939126612548ae40df81be41820e8c027043a00a405b825b0b3613c47bb93fc82ab03ec0ae8281050a077449f85a702aa074401480b7043a096c2b9821f0436097c36c90f111d6058c17989450c524e1212fc15d050224e20eec0fb04be169c0ee425f8052057405b8285043e0874013912112360ccc99988dc83bb0d7c0e8802902ba02dc013821d04b615cc10f912101f643c40e880fb26861fec860826706be081c0ea8353043e086c48b88f9062e058c17986290a9d06de40f8028803b16cc014801d09d608240a581c703d60eb421a415d84c6097c130802701e61b7c0db828f11d6164c8578933096e063c49780fb04460554066835302ba483c3ac81dd040a24e2147c0f305ee009a0aac029043e086c17a911d11d60be40aa88c6836f098410f821b066606dc17a8265a23a0bd4014821f1146218c16541b784c603ec06680f3043a06dc84d87750e2a3ee4376809500d209942f0825a84cb03cc10d821d11064d6a0dbc26301f6009c079821d036e0994111859304b602547dc827f84061c3438990c10ee6208434e836684cb03ec06688ed10be24020dbc0f304c2098c01386df0b2642bc0db818f131106de0db8203004e08742c9825b012a03ec066802706a6087c10d921525ba465a131c01704be098401380f30dbe00a407d84f509c613c427588490b2620fc85793cb10a221641318223108a099441b885c84cb087c10d887284c7214410f84e30436005413183151eaa3d441f183911e9d098e42884e30436087400a8f491e960f8c1c88f4684c3087c10e80272242084e48e821f043a009c890884704be242410180f304260c1c1b387750e2a087401380fb0b26096c04a8fb884bf0a0c0794213804e087c10e91210daa245a079c0f3042603ec10f821d004e4484423891b114223a43a2891c8427009c01480f30dc24e84079825f04c2084c45088fc84c303cc01380290dc20834a15826110b2)) (q (ReplayFast.packedGroup 6 0x2c39444bf8016329225ec00b277d12ce00592e288bb002c2fe440b80164f421cac00b22c50e0e0058cae86e3002c6b24363801643aa0adc00b02b50d3e00585fe869b002c83242fd801646da093c00b024d015e005805685bb002c41341f98016442208fc00b023d07be00586c683cf002c0fc41c9801617f47824189a3c21d1a09fc059234d048e28d872e823709ac12d4119860e295a053c11309ad002e0058cfc801b2c5458b84971639002e05381191a06002c6698cdf08d6343c27884b3190200340d88615057a50dc40740a78236046468180a707be13fc091803918ba4ae49538ce507620e0c89c81888247046468184ff0236029c1ef90810f021fa462e92a719ca0ec40c48123027d06260058cd30232340c25e8d0f0c8212cc6028c0b092e3db2091c00b19a6046411c8d0282370464681823d0016334a08cc12308be33dc08c81c90236048c23586b10d7215cc346846d281a002c25e84bf08fa30bc6038c37072a34a46af8cad057a17b431e93e3205d046e091846b0d621ae40e485730d1a0464091846d281a079c0f78ce519d606240e282dd02360d3a0e4c2fd0246072405342fd8232048c2368cbf281a357423586b10d721a34053945b069e046c0d98d448233048c0538119039310146784119824611ac08c413ba0b61ebc28c412399be0bf4237813b069a153409181c9076631721a6c17905fb0bf4239928919be327432c8c9d1a1e4a2425e8363014e0f7c1a690730f0a1c8401c813d0366347a1b1c11121fe117217ec2fd19be00e464e42fd99be002c17e8cd3193a0ae466c42fd88c20bf43c2872119ee44dc64e42fd814e0f7c1c58d0919e217642a6413ba81a002c6948d4905fa11bc2308cad1ab200e408a83630f0a1c8409d82b91a6d0d8ea068cad0072029c1ef838b1aba16542a642fda81a35240058d29014e0f7c6af82fd08e632b494482bd1a420d36089834c85fb1414a0680a707be118c6ac82fd06c642043c087e926ca19ec69b4363a81a00cc0bc8c6885fb002c69482bb1a6d086601c8aa90ef107260a5834e8247029c35c86b11ff9046e25f8601152104660e4811a81e34a6c1ee407989ca46aa005c183024608841b88d0301e20bf405386b90d6212f403c846d08be002c1da81190802101c205868d1afa35c46b08d7b08fa19dc603411983ce07bc0e28218801704640538c7918de13f42f6836318a231b420283f918ee002c63542198d721ac410c4363814e101c636407982460dc4681822101e2157466f8c5d06e2048c17e8363026211cc9448079199d0866348834e80f304c46818123044203c405383df09fe0e0c3bd8033009a0dcc35c86b103ce07bc25e84bf0432044c37380790b5217ac6b693c30d1a071c1a745eb80fe01f468e8255192d16a605383df07061e043f487850e420adc2f787dd0c2e0694338834e8abb0ed41d88c6486e3048c17e80a7097a12fc291854d02f6447c87f8a8b224e142c239845d00420f742ae42fd84421b1435c86b10c8e45dc09f412383063314091846f08d6118464e8cdf19ee00e408a837105fa340a1b8ccdf06e2331462e804b042a029c1ef84bd097e503467283b3070a1dec3738a8b0a9a01e41ee85db0abb17942064559850a1bc228ac2750511135e01c813d21ce0e121a7c4bd0f4e1ba424c849714f1048e1a7941102450f361e68009280d0d3e1a7836385ea1bda1a7c0a707be343c6628d090a02085433b83630966135c675928319ca0dcc1a744d79a1e12cc10a8d090a2a135a259c5ed0bde12cc67b4515897e145428d83a719c9135e1ba83631a1e1404391872f0f6e202431e902f19ee4a2432c43638aa61554675928f1995048e68184d709e20d8c64e87590232343c2ac812319be0dc405383df04aa096466591031a11048e2f585ed024633da2acc67b19b10d8e66f8d0f014e0f7c098847306c64a243c28ccf0e4215743ee44f1814e101c67844d783ce07bc26b8c81001a06c409881c51a1e029c35c86b1097a33c422f840507f21e2c3468d090cee2a6226bcd0f19be32040068131102211cc259d289199d11164de89b5092e26da1ebc72714f10d8e27f803921010d3e28d9084869b41cc01c8aa885fb08ec62e42dd8ab232720fac2070c5e16a20e4c6770cf63512053c0a70d721ac43498593097a12fc62b869109e207242378461087e32cc69e8d610d8235c20e4c0a70d721ac434981e703de50a2053c0a709e2079c0f784bd27561d1a053c4f10d72079c0f781f517220b743a680a703910b7635c86b103de493c87c41f589e21f0459684bf182e07d45048c2505ba2b6c13b827b1772308c18291da85bb13c460d87c1165a07d45048c250c5e12f460e865b069e12fc60b84b30b5a0bf41418bb90666080c18186d7247e0d8a0fac4bd183a196c25f8c17183607d435f828504f20a046118adb1772169406b83330db60c0416e90c316ca1db4860875d04d242f484b42fd81da0c4c17e84f10f822cb425e8c1d097e305c0fa86bf088a35c423e8d6109ae0f541eb822109da008415387b91a450bf627884bd183a306c25992890f8a2e4432d82fd069e2ee413b828315b6308c2d38c250c5e1b4c90042fd89e24a243e28b910f822cb460d834d05fa0ccc612862f0dae1f843b683608fc312f460e865b097e305c25987e10b4a16b4611827b15b5) (q (ReplayFast.packedGroup 6 0x6bc74e491386424a8415449118c7246aa001c67d036a000a450c0371141243e0ca88c492132424942490d99f24fd4942478b835e1e2a484d3f52519153e942841088af115c2a74907a732486452d490586862dd2481c1e50385240629f8541154123fe1ec843291fb2fbc29e8bec91f73dec7c083b11ef123e6540853d150523de6158bbd06862a0a47ac4ed242523ce5ca853d172523c67668e7705663bb2469c80d20a249aa2e3c4990b8d1cf60b1873c8a73005429c474389461d0a1bcc6d706f1199e33388d290df1b4c43746018c020ac2308c5fb0c2117fe0b185fe8bd71b842f54557858a155a1a9c60306a507e611081f88a5714ac0f7477d80661df2249c4a3092523be36992068c171b4c305472b86a21caa365c4a324911a1e365868686bf3f041af480787be201a476c75f1cb5237e185908a8eb31d6477048dd91ba237c1a08343147523ae5df84a514b923a697f86cf17c5059e1778fc102cd21e643c821b05d5239e47388bb060a2ef2473c8bb161d239697b8a6891c322ec518830514d1237e58b834514c9237654f8bdd067e2d1a46dd0770af523667d38f8b07da3e8a46bc3e31f39235609481e68b5b16b498748d3853a0caa468ca6905fe290a2d6d3090b59233e46788d1162e0ce45be48d1989a0cfc58248cf94ca313452948cd8d96183432248cba62e050222dc45b22e5218643082d28b23164457e402380462e0a464c335171d049e093802a918f2b1c1118b50918b023412945ad96ee297419e8bbe804f2ea45638b51174e1b3c2d68026918728cc58683431651158625084a314d50a4666d8561052123067038fed076e408206ec3b11f5900a619e802880c33b3c107806101ba08c245dc301060e050245cc663211922d633081ee916718bca16915291633b64454cef9047a36d2453ced91d5208e477c43618dae0d820a1c14d028600aa1b2c63d011e0d920ccc35703311e9e032945286374ba418d4749844208bc0fcc1f703f10c6e8da831a8d631aac35b85e88a8f0ed46de45438f4e1ac453c8499180d06660cc87c089ff151c246438397d62e945f8900b14d90d4e19281290551067e0cf819d0cdd035e06b8748841702e410590bf267a014c087838306a5113627f844d0a85212614a88489147127424c8bea914300e470b489f84723aaa44ed14d1c51226e60f8fa2852f143c92f4165852e0592442cfa91109225e36f85e90d6e1a4a44ac6ad209d224e107885691234dbc6dd4267809a099a447c4130721116601884589027204c322488da6be2fba444ce4707d63dba443c22f045a136c940488582820c1ca20488397d62fc453684a517d644945d248818a3e18ea43fca3309462c8a0facbe717e22c7c5d28bef03ea2faa43dcba524322faa43cc63705dd21de31b91c090eb18ec421c40b108507ce0f281f3030921ce1b890b290e31b4c325486f8daa1b2c623486d8a0a4c647a04867810e10d21a9c0d906a5013e02784a5092e2a52431c6b510c52196252932a90c715c431b4861a4c611ca42fc52f05ed2176205917290b307441ed485780c208b242ac63703dd211e4238d97076e3972428c00b0751212618591c0908f394472c83b51b2921162528a3490871174239484189ca20da41fce1d1b1e0edc70c483b90763a546d583b31d2d20ee41d83b70762369a41dcda5076a3a4241ccdd91f4a0ed47ca46378c7218dc17b456b8ad607ba41bc4ed0c7520ce36986d51811049e0938472904f08240e1482599b6318c1db8d429047384c7f18df1076237f240fcde5103e3f4a410c3b11f351ff60b5817503cd114e22987fd1f6d207e1da8fc290230ebc65548078b063952400c1eb03c6071a3acc7591cf91ff67e383b71bc51fee30e82d48fcf143c202925e8fc73f0c6f283b31f751f86345840a8097012c13347dd8062106a3e2cef9076e36d20b6c17d02da079a3e0c16f02fe079a3dcc2bd1df914d629a81e68f6f38c427d8e2e8a9f153c245478b806a1c7c384914a8ef313941294759857a3cb23a6c67d0cf640aa32cc6310cb11d1e942923125191cc6190825a8e5f0d3c1524559a116147c2a542b1856201cc2ac47298ad60f72158c18305611c0633e857e8d8f0a0c18842b18e02156402c850b0a96147c84590ff0a9a176c363801b05620a94393c15108d60b52391c55514990ac623582b10d2a0b440a089dd168e2bec0128b288e0315342ed86c70def3cac793867d1de509fe9c78366836f09fc0db46e9836a28ba363c10b2811029603e81b1006a029438081388d8b19840d1413d822a06c401a813b0e3204f226cd09d0b9e396a1e6c5010aa60dd423e85ed0e6213643cc86f307991b0679381b11c511afe7108ee5036239ca35cc2850a9915662ac854c8d63129424b8a70833306740cc802a8c03142c96a8d57007e18041fc8439086a039c03b468d811e0f6a0b2c165025d196611182ff1ed109fe17d822304fd191e0f191c88c7b0d640b181e68c2b1b54102806f1acd037610780dd03cd18164368e748c034fb49d345ff86164c8a0f0c29503c117f6070827480c3018402e81e68b6f07ac8638f770b6e10ca096c12d0c0a319a2f5c6630d2116f604681e68b53033c2d2915080c7083489d400b8016018a292c00b0a49157e005855e8abb002ca2a451b8016339a28cc00b24b113c600585bc89af) (ReplayFast.packedGroup 6 0x308c49745658ebe1594a0c46e991ba1d7c8f04223a7024d8c374885a81af088c06b461d90de1b3c36c8c4a8be3305c0f740e381c617c22fbc28906b617dc30e85fb173a102a362cb0f14ba0ce45bb419d8d8a1a2c34480150b16264c0fc819d03060964439492d8666293a439c52910e64d6a362c92d04ee0dac1b48259030606742a68c5102f617ac0e586c526b53146186892c989b0814a3e4c1d8866038ca0f492d84b2060c0ce8257125a306412b8259033a060c185892c983305445a8493f8a9a4d6a496c18102f61534496881185ea2c2c497881126b524b686a828911db25e411291b0833b06742c5859b0b2e0054626861b0c460c44496893e8a670724215864c833b06742c5859b0b2e060c00a825708920a0429983110c6e05ec2398c1911da427260cc4c3044a308a55ec1250a3106762cd818304ae09642998abd0ebe448487c819d283e1534224828105ea13040bd887b125e4d8c42d8c1d18312af62cd8abd189b0a042244abd8a660bd40bd8473213a18144974a1f960e233c90c93410b4e2aac55e8339143d14ce29982570ebe44841618861a4ca0b4a299c53308c60c2c4304b9d851209cc261452986b62e72261c4c3062113c6294852509e22e72620c543270115ae1aa82770ad530de28693f724c2220c148855e985f44cc62b4c238a9a1932610ce5f2701307e0fc855a983b0f944484b9d86aa2e7215ac2b51de5306678582bf1ced305e0fc85c0973b42fc1444b998c0646ca08ecb9d023a3cdc1db8b98982b079c192889a928f364c5ce8947076e3a840d78e6a97cf4e0c9c04be192f20a2241fc1b3036a20fa5cecde71f7a0edc7ec411d9c1e37446f38dcf023a380a5cccf731ece3fcc08e8fe8919323245d94b45968a0a224b3c33317310cee4b3833b06820ccc5ce496792ce2c5a5eec53d21552ede37e8b469743065c246437b87f60dea5cbc53d11dd2e469488b87845e215c1a981f89707371c79f823b1d712df604d80f4868f06bc1a34b5185a611cc476886095e72bcc5928b23139e2ab4494905c9657251c45083850f0a1c2c5958e7b1c2e50cc74041cd839a181215ac2b51e592d365a38a3b067a2c12346c5630d192d263af82a6968b25e472f81be96633bdc73a81b11c452cae0d781b31c592c2e7798f2d057e39f2441c96311052c26048832304a52bf60a5910695e345f48a94adf9b2208f471749ef93de0cd44dd4adb852a212435a832a9337266c2be4aa9845e07e433186c5844207dc117822d10ae07e400c801b0d892a6611e8f36952b052c3324a4b9be640347f283b51ff5281e11c823d1b9119965038664928b052c33248d191a20c1c17d8a4a8c33251400c801b0c312a464fe84a513592a16237869494fb0b544424a5f8cb6171a321c6d522921b543214a57a64a2ea2526ca571499296618b806694af05245034a538c6e422a526c1490cc9290e3878646947f47cc2bf4a07817a02b42dec317220d022604485bc93b7048425f44598c8213f422c44219046211c1f983f128b90dfe210837d06fd007633b801c936b2efc90c8c2693473ec47da867b1f5d261e191898693430ff42b390a6933f08148f548678102219a00ec01d0715257698f93351359230e4ae88c288433e3c2108dd4933b15541cc482b905636b24cdd077070d097e12f91811f71266604581e6931b26344c8c99107de0fc47d749919c8a0fb472048d7933226441f688d693333e447d783e11f41007683b801c932f127c61d499584f601924c9c61b0c3e0bda4c8cf8d07ce3e224c7c4b3018926367c88f8d07e638ea46dc50311b60e224c5c3071815262633c906e9293295c4a449878ada19ba4bdc3af12f5261631b82292115260e45d8bb1060a2c32469c47d11a5260621980e7234d25fe1b882f692fb18dc178497b874e338429482f092f316fc4bbc0e904e925d62ed85e51ca925ce0f785250c7501c6019807092e3049415446198346002a309c619099e184a365c5a70d9525be24f8a0c92db1794830489b824a0a9a3c5d231039a4fd23b3c89b1f150d1e3c58767068d254652a89510a7a25224b5d34506ce47146224969a6722efa4b3cb05066e2d1a4b2c33306822e5a4a4c94917020cf45f1495d92ba2ecc1a28a5a92c72fc45d2834314d925865d8853d175d257e5cb8bbf066a2a124aec341067e29e24a2c9450759255e942825a86772df419d8bdc92a3295429e8a56929f2ee44a6cb91066e309a42fcadf228109361988275049a18dc42f494b84aa105a3d2cbc515a22f543d28b808d531aa45878a3506862cca302ced70c091aa63548bbf068a2972354c33f0d51251e4a38e57036638624a4ca5714d1251e0da81af1d25029e7118ecb1cea3bb40538ef6928b4394292493f8d161a2442a493da7ee24e6372855e926b171412d49338b364e72431c6bd10c5235626d913e824b049446a4931881a10cc5f0492583662492053c1b1014d24be591921916191ca63948414925b0f6421f492b8b9e4272494c1410a8214f459248fd9d8e23f2493c56707b5249633e84ae916b1b8445a456ba59a102a2b3c5670ad50ad615a8ed0922f3fbc48b901281bf2afc93685bb01bd248e26d929e924310bc219930701e5247e2518a78923b150429f8bde9237108c93d90d090ab0d6442a49199fa239940d78e9a922f0f9473349159cce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26662508495141d265e11c8f28930b3b846de823d1e5125de54c8dc0928f3b9477b82bb1e7524fe04588fe927b299424a8a629227186c344868b183d0c2618480228e871ee495d9034879b0f9c1e6419d8e860672046c08d122524e636c9154916b15bc584487586aa22d2429c6ad10e90d9610783648cdb021c33645cb90a6172a2b0c561153a2a9424b8a969233030c99945618ac2129424c8c428a6f14dc48c49218182011a346c68d1332507a48ad2bb234a058c2ae411f844207dc08f4907988a48645ef48f596662c3c19b8b008f7323d448287b91ce9241615d82b91d0d23d676c88ef9dd60afc73946678cce3b92475c20513991b0e7708f2d05763bca333cedb07de388231dca9d093a30ea2d5c4a328cd167612592ba8ab7162c2cb89850ab5164610292c88acb128c24a8a9689e30c1c17f89de85370494150419da5d616aa09ec6c3135627c419a89bc81e736640228e0481cb06740a0400d84b2003448281ca81c3143c2cd909103950036070890500c223ac12b82f501ca2c2c779802311ba1d7c90c800d1e4d0396030850f0b36497c47589051616038412b857305ea15344978ef305ea0504072912109824d6a072d1c5119e2c1c29d88ef24221592070c90500c2039407988eb04b2117c779854d05a604f418580e0827b0aac14d813c81c30184475890501ca16441c786e508be3bcc16982890a9a018407982ab04ae096400a835b01c204f428d824f0126060c33383530056005c0fc84f100cd164637282d30a1e167449188f50722241c00982a906ae18ec2c8442f876a3ffa072c90500c223ac12c850f0b360e44009854d08be03949be80610a1e166c1c880110b160b4c4758257185e0f6c34b81eb12420a24865897681cb0b4c17a8f270a6e0c2c072848b085e2404794442f90f610bc539490786b20b8c2af48ed91da4a92482c46d00c123b624a84a3147123ae202844887af0164378410d9cbe06fc08641c1838201941eb413d8416252452a853b203e3a748108e67027a404a2c8c9390b3902961f480a48a6f164429b48e5960628dc58948c993de27ea214c429062115a62b4843491273f147ec83b11f7920fe9b88f0b09fa3c1a41dc0e3086520961ab82a090233bcc0da8e28843b2fac5f68bef174a08745f246e99946214230cc847035e20ea2fbc32313b5170641f89468b771c8409c45ad866a2b0a2d5cc27093a30f22c8c1b3036a386a25ec6890d1612f22b5ca59005515964ec8b97134e46844eb4561932e3122299c0330072367a294c0ad017a00aa292c8cf2432287c1008a30890f2bfc58683351465116e170860488731584475442f892a128c53844298c6e130a207cb29161a2c8c8058a3287af10bc21680e726d10c268779172859310d403282f2844748f4111931b14f1088e1a28339171d082e1eb88c904162412109c35506ae008a105c313067a0f5a0cfcbaf18220d0c53a419da5ce239208ec2bf1d05029e1598e7c8047029c517821300450436032822d0a4e017421a40a7842616445174061823a15340538183039a060c053893f04b2060c0538529023a018413c80531125018608e8e5f00c204340cf825905920b1405393330a9a0674187825704b20a248d88ef30aca254448a83d6839b32ac72f935a833f0474086825718310476185810d8a9a0184053819d0306095c12c810d024e047446a917321de0c441aa836906d609dc2b5822f1fba186465581cc823b153408680a7030604741aa836905020dac13b900315e6067c9ad41cd881e0f3c214419f970e0ad208ec54d062204361ac8061014e06740c1801504b20bd40868281267a014c10590d70a3605ec06c80db008e0ea40158cab08b6230c497936309821812086c19d021a45cc18686e50bed043618680a70306095c0864061814e06740c1892321be01840cf8277061204720cfc2590306018405385290616067449188f504ae067c31d893c833f0c2c60c4061833a248c86f80a70306018413b8923061a0476117935a80c309640c180a70a52067449190df04ae0474029824900c2088a08ec8f522e6248c86f810d851205ec4768810814f07342a6819f08720a0413c810d04b24ccc1fd83df055606740c1825705ea05441858b51058a1184053811d090e20fc2d59219151e2a7454d93af1511121e3e28eec814f029c5958906839b043418781cd088e067c1fd829184ae2d120e6c30b0219067e0ce84490502248c86f810d0306095c12c93330dca23d4491801505ea0544185863b16a24fdc162893d27ce30dc2188825052216b2086c10d0a9a0a04223827706d60da41aa86e907f606740c1801504b20c340cf88d50b7607340bd804708e614cc0cd80e3086a121c28d41cd91aa2bcc0bd81cd08e5121e2438524833f1ba4093810d061a0a04223827706d60d542c6819d0306005400b822f1fba10a42a6817b033e210a214c54d1881049e0a5945a821b067437286e907f616342cc8183002a095c12c854d06220d6431b8a4f04f210e40868103049218f42e088d5024e4d8c26b88c3033f10a4326412789ce18f41ac81f90456067c0a28047024d17062c68015002e17040bd8842949f111c144887392f208940df46e98892067447a91731246437c0c1825704b20a0413c88730492088e9c0936304461ba4354487385ea1304032817b0c0a) (ReplayFast.packedGroup 6 0x12e142854d1161000e140820f021e014c0528285000618f413c854d05760544891804b01520b5431180b311a217045b140b38a9a02cc43d89b504a2377c33e8fac81530a142a680a9287a02e447e8b671f01012e89182850a9a083c31e9355009633844688b630c3202a215dc053041e09e4001863d021e0294442804b05761ff4237869504250aee142843f083215340769123016623f41338ddd1f1e390c7d9943d006633cc7cf40b38a9a0944989404b850a1534107863d01da0f7c9aa82511a6637747c78fb310ae21447ab837f009502a6142854d01da02a42298b6304a1000e107810f00a60294142911102a211bc2a6800313060e3421f88e71062108c525884708a602cc15d8928871b260c44282850a9a1a549aa897b1496208c2298679057622ec58e4003850a153434a80ed04a226347218fb31f5a3e047d88003036a23749048a6a86cb2a5c60542c991ce23f4773426791ce0dfc43d40538306014a095d4491df1014e0bd8052820713b439e40f19326144a069c22504ea25e497940b99112393a054c453015102ce0598ff907de40b2059c3f307e23fd2054ce4d1fb63efc6f48fc707e2099a029c0b3014a0a14054854d06160c3c107827902e2014c10780b9217e1c72029c279050a018417a81eb03da014c21f825b011a0b4c4868623021a20c453140b3814a0a14030820f02e202cc12d8415082e4a1c08181e681730bd414281030a36094467f40b3a6aa02a4185820f04f20a14052806102e207ac0f6825b011a242420a40a9850200541888359050a15341078279014a01840b882f504b602a406981eb00a602e421f80b3024a1cc406a40b3921a20c447e80b30c36187c90a83d90591034e1428ca30dd210fc655880710f502e60b88285014a018413c854d0622096c054825b08e602e4398909c81731a54142890d0c0a20c449480b38d523be2054c0a526aa02a42308747082902a61ac80a5041e02a40f38103082d02a69aa80a508e61054095808f090a03c2052c0d306ca02a405c80b3029602941079069020a28b21b2c0d30296029410780df00e601d429c40df8296330438340d38d96041406980a50e4d034e36580ff1136034c365925f09c60a142a480a508d611b406f8759125203f481040d3814a11ac23682d501a5037e0b79275073d034e23580a50d9611b4085838d01a6087c142854900ea01cc07f82810332037c2cd80230f7224a477c40df80ea087c0398199050a1524107888f04c60a6c092836481a711ac05286cb08da042c0b7838d11da0ffc2c680df10f24c041408279110a1ee406948ed8d9601d41c6810b111e01cc07f8279002a06644ab4079a23a01e443c48eb9e4e2a4c794489b82161b2a383c46d03091b2e23680a503e6083c9d882792222215c142854d1b5914967d68ddb076a3e5a22dc55d038e07b40c8889b06160aa2052c0a5016e20a40524431864e3cf42808f3e864f13f427d8f4085bf29042518b46814b05ec05240fd91da23ac95240a581fa0a142a680a508d62c2c08ec9291e51034e29b82df243228ea052c28101fa0a142a6818305ea11ac0848279014a094406984c126c62f9c08e8a3d1462482451d411d823a2e0a069c605064e034c2b982570a4a44842188bc681a740c434a80230626034a193c32724322c3c5558a310d962c62193cab1162e2d0c5478a3a84a3241c90c891c814b09e407e831106b205c4107810303ce0054084818308d60a141c68a8926aa0fe434a825b0dca029401182510e620c9c31b85f1098502962a682f526c6116c05246ff8a7619fa07ec18302e211ac10782850616153413c8707017609541cb80fd20d2221c34a938105a6137c0c49275166e1bfa383c20f03061c1c142854d04f20c2c85f80530e3b215c9ad4707850a1534185830f030605c417a8706814b25847ec8e8f1c9a02947e6470784f2042408182ab08d6083c14280ed20622a341698a9f1512095c443938110b609945f3807b013a1c1c38e876502722a9490c92a308712a964838a271c92291a54fc69504b602341ab927512a24c3c90c8864951b09e4235820f050a0b4c9b18b91110e24cc3724961920e463c48ec91d12c1241e54b8a8d120d2a5e2a0853d181119ae00a8f1321f219ac49182f681a73cfc74180d31da912c60d884b0811b079c092808c8a93142c2a4495186ae34fc4a88d8495274e542b045498a921802053ced1014e3bca547c5a7211d2a3629f8c0a95130e5c202810e92d34bf453448eb91d6127459e45658aca034249ec4a3092a2a323b9c773094624f2420c1931eee2104493412f83e204bc071496592ca25a2432c86525e1298ea4289b494b34e0442d83f326d929561f18890949f09942aa839926cd20964ca935a8eaf486437ec75709421bf2397c8250e5d28e64e680ef13ad1a6e34d8dbe946f0204075445d88ba25ca517d0a915911bbe3778bb6943f12d425c84bb185927be89e89ef1855282e25284a3141528364db89b1094226f24f8c68b0d12162c286887714a617ec60f48eb91da28ea37ec757092a2f5a377c6ef0dfa12545a0419d91d62c5a0c4c19d031229fc54f849b152514ae117852721ca14aa4ccc18305a91d6e3ad8a0d13e228223adc9990eb527c624d8a1493df44f455284a31891084e1ac8213110a34924d5c4a1094e28ea08fc147023d)) (q (ReplayFast.packedGroup 6 0x30e2381c4a512dd1ba64d18f851efe19dc7c144bda5fe0a0c43741ab806e06aa243c50d090e12f2362c0c3082d19b60ca8357072a00ec89d465d829618ee10480152276445c05e83168b17227c76d430990ca4e6a0fcc6b50d5a07e4184455b8d5a0b8c39743338cba005431d895f066619b437483350b262e4c3628b950da61c0c00189f50b16165c2b9829914a6156c1108a2e8e0718ec4af866d0dd20cd42c980030d8a15345c98ba5172a14ec5b385148dd32e5437488f316ee0c1c5bb800313d21ba45c9867f10d51bfe36b83071bfd1ba65bb8b95000627a413d8ac1060e0334426806f17091b2e0d980ee8d8b0ccc31d895f0006188c006465d8cba0cca350c003136119b63368a5c8d130c1c541466d94fe0dbc5ca43338d8a19b45288333146919b619a833f160119ae13d8ac88cbb18ec9ce895e8cb3033431ec6d500de45a231dc63b2616297231dc3431e0105d660e8c5682d7000c0ba816b131d186602c803f00ed18060d981388be3153488f882a8ba31ae49d245c184f615322d7c05900ef000c03b4585a7be1802047c08f0f8116063b283488a2b11247d244d7a86a21aa070c0e1088311ac34a42b184aa44b20a3c6df0bd1024e049854c827f095428a40f183da240a070c39701c1024e04985930dbe005406193a3245240dc90a86930a12056c18c825b0a4209ec942843501e1024e15880930b66164c36f90af002a1a5434981cb0a120c643368521100210d2049c5930dbe42bc00a81770a12024c90a92ef0d26056c16e83190a420ac409f80bd0cda10d40a380e2856309ec07841778b261a5209fc25b19f240e44b640f18412005436f85930d261a542848319223e03c4415817b02e2445c0e581c7017a07ac0c885ae81e3164c9ce82b1027e0a0c2c986df050a03c418892ef06b208240b18177222e03ac0f3921509ad03c697780f10dbe0a0c14280150d2a024c90a86930a120b7418c911f0a42049c104814b14a6071c44281eb00e6110477040f1802a160426d84dd01e1160636f86931052197400a83190d6a1b7c2f490af018602f4056866d02b650ec2c08ca1021a10d40b381eb03c64aec0e34581850a20ac9d2852e8acb142c6d145498076041c1ca453991424202270d3892101126e12c8a84891f00cc84044899dca4e4479b41f18b4a169c57040d183e2034220fc4df09b6107a243c6df0a121a242c285d10fc225fa242c6ff10d510fe29e93cc814300dc05091f882af2f045658b7b1792055c53043ff9fe23f9c1f38fec879b0fb4808439fa08e03d207fc0ff08910e36009801b00ed03ae02a80ea86fb1784224432594f2099c536412f83d604ba190ce0f008a366a184c2e5045d06e60fe809b037103fe2ca80fe85bf11b420a42bb8b4e4b6a133c4a7093629c2130c6a51e41093e285839084930e5c030420f9c1a40a41da900483eb2ebc53a8c0324aa30420f9cf37076a3c420f8c5650c7507361a7898703dd066610b83cc828b1a84322412985d624448e040ab890e02ac19f892c824b446c438410f980a14f46014073886a023c039826081ff01842c6859b178d036e4808a770a7a29d206cc86d21a502ee577906c816b4cfc60440a592ee3b92039c48907b5012e5038e11046e3d72024c12506421462001c24900060414142854d016a0544001807302c6083c1ac84b3014a03b40848259050200540a28049017611bc34a90031306230c02540bb82f602d60018073014a083c9d8815d20c60bd4142810904aa02ec11284c1195603644619121016903661288ef8817704249ad40b9a1161ab485a407380060414039404b9ba63de47c28505009502d649788cf243202ae98a8a5a81530c8414d40938d662ad203cc3e30e4501d6280858120ee41ca039c2810006096408480b5015602ec00a80a5050a153403984e102a211bc44288d90d2a4d640fa407380ea0a0413c800304b2042405d80a5050a0bd4188809300e601e4054820101de2ec448e8a568153128c9ce896280f30d946058b5f15a601e45fe4093850a15340e64079a38a196203ac00302123bca039ca6f144229dc53a8a45106614f432c405380a601c64d582de80a72ccc4228b2c809701c401987028007014c00a800303e2036406d814501fe448a001c05300960a0414280030a9a01d400a8073033205bc0bc820f02161fec16a82cb08c2188c03c8359073e23aa03cc6e50a9a2e8c1548abd02521aec4a8848f152633fa025c003009601d400a8073033205bc0bc8053014a0a1408582790502095c04980a90a1a27c497a807881530a142a687b90239024e2a6888501261d9c3dc8ed91dce0c242cd88f2812715344948fa48097000c029828104f2042c142854d00ea00540398199014a096c94292511caa0b22001c01500a602941078285021e000c025815120c6448c888815f04ae1fec16a82cb008e1434154809307f619aa025c003041e005402980a5050a09e412b82810a9a02a431e804b017207cc12782670576260c33342bb850a308a127c16306b209e414293550b32166c2c686e5004621e431b83250be107ce107863d02c64ec41ac911d21164bec35686bd028a276c047824e81730a142a680b3844a36b2054c2850a9a014c05280ed110a02a4237883f04a236b47108edb0cce3d7c6ee822500f60df43be40a9841e07cc88888571b59) (ReplayFast.packedGroup 6 0xfe460d83f319f524c625b84b9096a30d2487cd0d125a12ec1f58c7d0f361f349ec8d5107d612ec63e879b0f9a4f6437993db08be35fa028c4bb097201421e4c07d097612dc1f483c9121d24b62db8d0692370fcc9ec490f896e12d41f484aa910312dc25a904907de4e2a233c4671961023e1d883b71ab6023c63846f1991635cc1f78d4c873742241cd45b78006096468685b706fa33ba2dbccef04ae0f7c2028c7f19ba332466b8cfb0a0a01ec2db45d198b608f468045b7836a06aa1d9c3b107350e761fe891a809b12ec25c804d07660e722adc3e327ad023e48d808b011d118e35a846305dd0d4e440835303dd15162a286f100060bd42ad890f0bca20d42a282f500061bc42ad890f0bca082405e85d1072a16dc051490f921e0a222adc54505ea156c487d48f0a99156e17a88e716ce052416a85090ab1151617a890f291e23d445388df091219f44738545242a156a487c0030512083417a90b50d5a422c14488ed121d1bc600193df1aae497c378820909ba015402b8f770d661092487c2f5084a491c4c248a19066409a41bd0a709ca429c41b88a08387095448781c28d1b20d4346889c924f080c9d9491f802a10ac02d853491d723ac2c54357935a0d5c4e645cb85322b6c2e5884883ef080c0fb49158d9a482a489c015090d104e2cd850b0a9a17542f2854b0826147c0ad89348cbf09ec32f491187520e9c00d80d5244d241e90a852f01e1240e71981b11e750c7679781b11cfd062e0c5831c8887000c48085e10886095c4768be09203060c42948f58306214c1ed818304b21f9c244858b07de231e46c8e2087b70f7c0c183db118e237c2c5848907e6236421288f3807e042c1c887e127be15a426e8055104650ec21a8f7702a9162e2c58f06918f0f6c1ef81831db63ba4235803f00ee11b424483f31c420414937856901c20b540cb87b90ddd0f6e0c183db10a73b84212c9971d5d0f6e0c188eb020a0f7c01d825526d60e042b493a5287e05e499781a5032e122405190c907b610941f6897909ca23b414485e71136214c88e8e5b1e2a231a429c1790702214a476c283089123ae4c888d907e2237e79e82391d6d236671782391c3d231e742874f1e65157e71793791df103c6078855e82db03c40b648af81e225c2243c0f1090d05ae078816a811f03c4047454981e21522024c0f1009102a607880a8839b03c40e6429b81e20a6a420c0f110811176078845c811b03c4046468d81e21a32295c0f10a552296078898e914303c44d0489f81e225ca44dc0f1124d159e078856690a703c4429485d81e221723e0c0f10f81215e0788856839303c40e4400b81e2002a28dc0f10a3514660788518897f03c425f44b381e212ca205c0f108150e56078839486e303c41b8436381e20d8a1a7c0f1069d015e078805685bb03c416e41ef81e207ba0f3c0f103cd1cfe1e781be8dff03c436f866106e117de02d847e8b3b12941009159217606f2044c0f10112094a2adcc2b060e2efa2a2c8df16cd0b0e12c882882430b0c090855b0a8a153407885d50bee0d8a2a2c2c30006178c1b585450b3a0a22130d34b0a76098229ac0f1041214d235dc73f249910e621c8bb88d6750ec41184348d2300fc1b945ada37e2aaa2b4c0f1000605fc1ca454f81e2000c0bf816f072a06544c743e1a50a15a21e6c0cf019a28942d68b7886b70f3c21a4075857e0fc433c807481430fbc0d880a086ab0f3480a83e120450ab62d991b11301084e15682b91ce107de2a086fe83db03c40218407131d079619987e281e307dc078846b08da0b54078846d08d607dc35d86b303ca07b41aa81c70d22084a0fbc18306b607dc67f4375800611221adc00311350d661ba807d255d0d5e19c89e484c717ec1c682a881e303c467f826303ef07dc11d8c5884c7060c13180f181e233449e3835706b20d6c1aa8003051217942ed883504b6153c5b340f199aa4f1c1ab835b06aa4a4c00182890bca176c41a825b250a104407881490665226e67685e513cd03c61aa80f1066504de894813686a30d4431891349113108ca1d40798a0601e243ccbfb028d21be33b8fd0905f231c5638af1174d02ee08a80ba901717bc8a2434ba4320d2a309c6790afe202c3094617882e105421b928c89ab080c31886fe83ff07fc39240758c2e135403a46178a02185c89c882e86e7016c03b412386e6048a436ce7d006236f23aad0c10eaa4102428cb6103c22e2a422d45105e509a62d3826890871b4c45741458d3205122afc2f70632157c349461185c21842419cf1f07ce3cda149c2bf022617bc14948238bae1122403c50311491ff60a489148ff7086c489445789ce115a231c6bb08c5156e35e855a8fc3042c3784591840e000c2c8477d83d624c23b3d09b12d5093600a824c8ecb140c4cd445789be115a231c603182900761f6801c869b2a6477241c5857a44620a9c96511e902be0cb801523a20f3c35b86bb1742066c0718435041200540a9834d015e118c0e240e383c6054c071474783ae3faa1eac3db127e0f522a3cf290a8e3c32393c7270daa1b5c5d6472798161b745d84723a4961f9238ec28316cd037e10480de814300d41c387850e420284004c009026d161635c85848d3b1a7425384a114e51a7648f8c0c81a71a74421405f844a25e402f80d28e0f150c793404f809e))) (q (q (ReplayFast.packedGroup 6 0x27ec17d89e2827704ec20388f2827704ec08583d70b0a231a09dc45f0fce04ec77483f31dc904ee739810b07ae1614172813b0362122209dc51124be0fe401a8ee31dca3b7c08a813a85cb0b947758e731dc6331c76c42e58fce3ba213ec45f246109ce139938c839300dc0198d90838f408c33c902482bf1b74474414982922a0c53d862f050a26c40af8a5d03ee29b20afc28302932a0c47c8a81029229ec3178871103a1ddc0e3815f14b9071e0a4886b0d410526536868914ba0524541415f94da052653f80031362057c0a48a8082bf081413e86591445052636a8003136248443ec87f90a7642ac13b8a2281a705240b8817b0306179c2eb8015287602f406988bf041220040e38535086a057c03382e51081034e45f943b029205c40bd818304121794215822501a61e7491c80e109be116c16986050735034ea1d80bd029205c400a842b0a6a0e942eb8209117e179c0e4855d044a0954141817b03060bd40d285e10bca034c239845b062a1a4c30f8318862b3c242e1936326da09949c0855507920aac1a582850b8652149b1936d04ca4e042bd875b0fea1fdc037871f0ed204e41a483151b410d2e43d948506964e0424a8c0c82bf08242598435117e226a0a4c01502922bf40b0815f0a510526a1d81490bce175c01d816f071209ec2b4854f117e07ac6548435025220da0a4c015149a05242f38bf30bc2179401d827b0a9e11a445f939707b6229c4a785450eae12221cfc39f257d0ffe12c86948793054c19d86ef0dfa1254250896686974d8c9b69381290a09942aa857b0fea1fdc3e78769069612b214ec29d05a50f1e13d822c87671b5439143a194aa4d9a1cec51905a50e6e37793808733175c0f7437180aa10d212fcad304be27fa0b4c04102d10d561f6839886a70fb4793413b82761c149344351888a1c0c507849914290bb65068a0b1ca62852163c42701d50ac61aa83fe853f10dc20b41cda1fe142414f8627030611848bb817f1aea156428f85b1050a0e3423782cb055248c42ed85e306a607343398394854743941b1429f82fe45dc28f85b1002a1b7c24386ff02b60dc40498285071a50fc0d183950076197a10fc50521010086010829f04a507562fd81d5206e1ff40e541d585620b1c40085fb043e0bb415382a30026006c0ea42ed8bf60b14176433184ba03ec19842ed8292082490a910b10022cfc88684b3115e00ec1af805905e10016002835085b3001492041db80b2418c11741d582c614d20b9c2e10e91023e284840b05ed0016047800502e6041e2909176800b0014671408f83aa12c404781731a0233d416c846f1935023e047818318b5023e2588005011e05cc25b81db18c234b469382ed00a205e46958107194e10242308d351a5e4aac9e941db8ba233bc0028ce303b6023a1c4c051020d0b668a7882c820f041c00a803b05b10bb6043839c85b30c5c997891f2875076e083803b274900160028cf503ab11840b940518102020c3e0404d88d223d2002c39b19ba00143bd87870f5e4f4c0264005896e12e402893d308a2113c00284cf07120ec41e38cb11976076c65e82d9196d01463d8878903aa01361d9805102e601341768d7508de327a176c1791975013602683c718a507563d8878900a201340b982ed03aa31d46ba8c5e83ab0bb43d8878900a205cc0ea8d131aea35da0eac03905da1ec43c48051011e07542348d1683ab0144047846903b6346416c81d483b705cc04785d919861024489892283ab05cc0288d751a29023e49884e1095612c41d084b503aa076c25d83c914fe023c53944bb89560e8414284b1096a28244ff808f87de133425d808f0bb2361a1e4c1db097212d41d0809b1835076e0ea84ab086e287a0eac0030ac612ac22383cf09c21a9c0ea81db0d3e12d41e4855b14e626dc8a88a9a87930f1c1d08d391cea0f246a04563889212aa2adc3c7074206bc0da8cb689c30f1c0e544cd89620e841f283ef1ad112ee25883a107e20fbc6c444ab89560f1c65844ab82e612ac2308d6e895712c49e987b30f960e041d084b7096a1bc42558d72896305cc2358cdc88cf0dc42a543c788de05ca1d0c173074211bc63d43a1991605cc25d84b70736320c01c83a107be119c64983fb190e118464793d30f661bcc3cc8781078e133484044678736320c01c83a107be05cc233838a874305cc1d084678ef61ebc9e98461191d0e861d08c870736320c01c8c9105b2324c0b9850d1916178493080610ff6231c2b18913285d0e861cd8c830072119c9f28c92873711ac0b942ed87620e6c31f417385da31fc67784b120ae117c0b98cf5125a33ec68685ed096233bc25b84b90ab6340467483a10756338a0b9ccef18b6041c258845f0b6e343425b84b519ea341c67d93db0cee156c3d98ce90f9605540d284ac82d303140b48173096512c666e84e1006616dc68684b119f513862708cdc8ab70f9c3e444e199f613842db8d0d007212c62588d0689c3326c0bc8c5a896314141f684e127b1119e2ad879720cd0bb64878d0d0b6e35e448d8d6f1ae619dc4408d4d08ce0bb415f8d3a85db19dc1f984b509621f343f987cf101e0bb4817491b9ae60fcc639490f921e343449680370a020fc484087810f9a246c67d490f99ba117c487892d1a1a24fc6b193db0f661f2c48d8d68927f337449684b9096a) (ReplayFast.packedGroup 6 0x45cc99982330a6e036c794423384ae165400182210ae6111c1bd83fb018e07ac138810d091a0a2456d90b50d9208cc2a18f371dee0c947724233800608cc06d8a930a8214fc4498b9f067a312a119cf3706a2158402790cf279a4ed40fe8a268437086c27384b7046512e63fd822508c205bc0bf8179030611ac001943f08d20164139837d04ae086c25c827b050608b4001850d096e45cc56d81cb0a6e052444e8d050866031c551820b12924c3c09e84bb840a18f225cc1cb27ee4fa425844b789da17ec43b44b584f6491a258c5370d1a0522257c14113a22cbc557874515e912ae31c85ca89531984340443985861a52176d10503aa22e206fc4a900020a1424f828301be161401f839100ee0f5c26e817f00aa214c24483952876179c0398349095618a47bb89ef11060bb40fb843881bf0a0c256874b08d611b4018849f01be1a5416a86a9116112b64c2838926b912ae92f87e1287650fc26e851110b20d22254c5d70baa16d42d889852356214a18dc31b028d0cc61989368893f127c2f08375093d10c60e58430893f143c8349091058610c2082c577122901460828051265d12760a08bb1067e29da243c83524c2227223ac3d10891116e28385f088ab175404741c9839236dc0178e2488a306d40a4444f8da24fcc4a0444580ca149c21944318a6e0522217c3f3029110a6169842887d70fe4a1d43e7851208440c190b487970a149f043c38b0a00fc03b80590757060c4534397839a15321b8c5e111d50abe73a8ed9055e3b2a16bc2d71d050d2602d8370864b036c1b28201064a304c5018349094a267a192c53d06490d265018c0f23d22b5a192cc1114ea0cf417f88508643066c485431d86f610ca15cce831df20ae477342d7800611241ef90810f0a1c842af8138857f16442778a64854b111c39f844885273b5c1698140850f00e48ea42798dae1b4462542678c5e07da0f9ca03140a27fc4f98287135d06666f38fd9047a3dfa08bce07085e4082084c833205900c608481830061042608488f300610426018925d020a0f5c42940b785422e64152407f81fa3c9a03ecb0b1e5a39f47958ef313123c92033cfd51eea3dac74f902b05264052018c031117e00c4033807d1e4d019e83484dd214e0004235846d08be00c4070811724ba019c03ec0b701a61122033c4f90a8e019c1a48bf107ce405a033c67717e20f9c4368fc91d32106c8074031872e11ac34a80310087000c0aa4031a0d2138c26d845f08da11ac02180010062123427f81e903d6019c937810904f208bc75a8b0b00a63c9a018c11720d213e422f846d08d64974000819900fa370403e8e8100fa09540188f2f1e763cdc78e8ec51d7e3c441bb81150bda145c03f82170c65066608b845f08d6497400081991b7e3cc41da8f0e833309540f98dc11b86371c6dd8daf1b72145c0cc41f3831207ca08bd06909f2117c1cb846d08d60afc799407d80fa0c9424f849d17e101f65f48267180d0006235800108da01f41cb906909f2045c22882bf9e823bec7428f390fba371208bc45f000201f41cb8f32813f01949c0407d822e027c2368297088a117c235807d03960b5c15f8e23166205241f48ef307563bc216bce87120638cc0a483e91e5a0eac79142bfa0620afc7418e1709fa06d40a483e908620eac73d42bf883606cc27e81491c5e0fa479483ab1e3d01f60e583770a1e0e440089031064238b477b8e811e763cdc6c181af022a17b427e871902921ebc836847b283e089478e8eb300fa0f0c1e5411788be3cbc08b845f1c55045e04f846d052e40c4222845f08d60afc1f482d71e4a0eac08b8e0085af407c1d59018857f11b415b8149036206d473a42b788da072a08bc23d1e6a39fc18e869b1dc6397c86582d71da60adc405409f80021114112845126d90006348846b08be11b404f83eb00023cb47438f3b075650ec791841907ce11f4954879b0f9a249477e400188be027c1f5837708da045c7408dc108b604540188ef704aa0afc39d8ec51012203c10b807f0dce1c7c000411788be027c1f5906909f211b408b83ab0861045e22f809f07d641a427c846d072610c4a1d8419022e36ec73d87dd1de110c64368e7d08363bca1f5d06909f211ac79a8f2f1e4a19dc1d5943b1e3610641f382551d864f7493e411787ce045a04fc46d08d6027c1f58e291e5a39f46638ef287d7027c1f5846d088a11ac1d5943b083210c422784551d0e06c40e5814888ab0e4c28081171cf6331c778444f8ae60e4c3db8e271c66045e33b85ed0aa611f4954879b20b61fa437987cd0fde11d422a844f095212bc2bc862f022e08044714431a06238b41bb857308623cdc7408dc11e763c7408a85ed0aa601f41128eb307970854593409f88be3cbc22f809f1e4a0eac78d409f88be3c94235845f08da0fac2228f311c5601f42a98573064e40c479a831d0cee50ec20c83cb0f3e416c38587ef013e03b422485c30af10fae1f583e707e6389c1d58e2887d738b41f5845b9e4e0eac78e4451a4be136c93644458a1614842a5442d8c3a132a172c4f105c910ae0638926874b117c246439b90de3f5218ac3150a1641a41ef839720ae3cac0a88ef30cf20aac2a685c30afe1fd438f8e7d0c023c9a1c4c50b223d0d2e96a842c869319f47eb4315a0ae3cb209bc7090e3e06c41f9813685cb)) (q (ReplayFast.packedGroup 6 0x2002097d1770a3a13ac54584e70a3e041c235850903ce118446a846f0a9a17940e685e303820bd42ab834b28be46c447f8073121a031c09783291d1202540f2835704161a7477b43578fc64c3c4a483b3027907960f28382869715342ed8a8b0696160c734825a869715342f2843d03ce15340e082f50bb607342f285c308de041c235825505060ac41c1886d1c163d944ce8f0285bb121c21841e78a9a244c8bb84eb1516139c083846b0a12179404786ff03820f5417a82b1050621ea0a1c1430c8d07068bb85230825060690a82dc82e3141c34a408f811e148c2ed91770d29023e14284b103060bd42f2808f0baa005454585db012a1b7c298809304f60a0c22a860708d614240e0810708ce1bfc3f1866302e206041a5877d03ce031c31188cf0b220d5c03783b3243225a4703435786ae100c464434b830205c4259926f218a429c1a58a370346146a1cec39d062112c622a8413839a20aa047c4550826175400a8a8b21fe179436f8509011e1bfc29083d5087b11ac23789750861104e209843c88ab176c34a443d8bb6179420b402180421cf2175c4fb16350b0e8f7800d06d9092634c86a30b9907e614491a726d2051a07fc00d07350186563921915a5014e1708b90801b000c02980ff00c2092423681cb0a6e07e40068b0b04ee0c3c5198a1b147a269c21e8a3a83f30bac029c18300a507062f1845482eb092c4bc40538bc2176c2ca827b00a60c2c0ba888726b505d62ca85df04f6164c161817b050606040b8935b1de6174c12c81f902ea424c2584175841620948cc40538bbe4d6c141817b058616542c9827b02ea070417a82e10006029c0a080530e5a28e4207c541109d07069ad83af110e3bcc8cc88c282eb0a0c188935b0b2616cc42e8595058605ec14182f503822654170817527ea1814011881f081d11160f591fc80bb08b402e8444899f052c00a88bd100206442b544cd858a04b2257c43307fa10d2106c6e1041a12ba25cc6d706064b9225bc24b15b50ade01882b68873188c21c44af84ee4732255cbb1068629da253c5a50db2443a245c4571955118e0c18caa88af060c234885288872cb44e88aaf019a0eca204c129248d0f9e2038030873726146d1935c86fb0aac3a1435f8b124852005c1a300150d1e2538684866352545be43258aaa236a177cf2b1c523b047938f2d048e412c5a7412f808e04ba082c1fd01360412175c46b00c10a6e36787472145034e14d82eb1052030c06942eb853609ec566882901862ee405e8095000627dc5d6806f01ea1c343d188bf17a23f7c5e185b3274e36f216bc30b06bd0a6e41480c31772000c4fb8bd917b614f405680bd04b20a2412a8bad00de11242a688a11c1220f41c684690bf9073e3df871508ee07640e780f68387129c78b8343243504761cd8fd6816f2a2c88f8a5316c502a657d89dd156e1d145a540638586052c1048003002a047413b90b50cca1ab403180a9211619b416a8801059617ec4574063802a052c08e866502de082485a86ad04ee0b0c03182f1015311a48d5825b09ca070a031c209023a000c00a814b0cca018c05480a70006049c47640a98006052c08e80150cca09dc92382830a9a23d409384ae80c70e3405b82a10152018c05e8394823b052c0e5820905061534186830f0296000c061844928ca200414d80a702390b1e85b908a8573081c10289fa855312ac424410182020b1a10ac6d317b9048e10a8122809307ac0244291920a23ba13cc6db04f1075616181d48217042c9d240a983d602a2139c4f508ad01ce0f580728473065c420423386ba1d9a10dc8df1dd104a60b181288093077c024416b808205aa054c1df0151043614a82ea80bf06bc463405b9ce63a0c11c8e6e809f060c02d8283273e1534027892304ee46ac221404f830605e402d8283009e1ee402f854d05aa047202fc04f030605e40bf805b0f7242d435786ad050615340b780030fce111c1fd8409107e0d2403b802d05aa24a423984d905de043416b858a80b708cc0bc81830436016c02787b900be16542a689291dcd086e02d8003043616642c78448843705bc0bf8183000608cc442821b0b2a166c2c686e5002a25f4144827104e6118c42a421b80b6017e001837c80b7000c00a81790306013c02d805f052e143c1eb858d14a629f202fc04f030605e416a804f0306017c0bc87b900b605bc10d858f0b0e1654001943f071a00544c188850282239c4be88770a820164234911f0462245c273941f04ae2d2210dc27b00bf000c10d825700be0a22119c04f030605e416a421b8a9a013c0c181790f72000c034828905aa46c48cc8b25161a273c5908b230db6464a02dc1831dc1013e1cb8183009e086c429404f8bc2042c223804f00b60a4402a837b0d5e0fec0df83e6809f086c0bc810b03060e5c11986ab0bba1a2c372844907f6118424582a90bf611fc0e586070912095c2b09395009e0d44744832b114e0ae49e68b4c855308cc355810b0bba11241fd868b08c2122c372835d07be060c10d86ad211611fc1c6839702f245cc155945b1d120aa418988c7114e12241a38561272a3a0a119c2330bc20a460858448846708cc2f083fb0306042c10d850d002a43f42c68a53052108ce2f08d30843711a402c850d0306086c198817f02f235d423586070ff6118411284b90b2a) (q (ReplayFast.packedGroup 6 0x89c114826b15b6058c57e8299000603ec0c38449002e06e42a6820b116107162d190948373000c224825b018202c490a82d6830f15344c2417182e211a4027811a82e32d8c14c8163000600b42a682f5211604343c886bd030e03a44bc824d027e095c4e4933302e1061e2a68447084905c610588a6805b00b41838c0b02e20a14034802d04fa061c3ec87130fa209ec56b4171805a2d8c0b182f515fa05c4446898312660c1c605824f182505c60168b6302c60bd457e81710e4e0a1413e89830136054488881b90946262a0dcc98316c64d3c0dc8849052a50720dcc307171905c61838a76805b2d8c17a802d044a1e4c415402d850a27cc5d68205005a1c9c5d884cb0fb21c4c3ea87a121721f5c3de8ba916c6260c0b88437111a16cc0dc8a5b0bfe01a407c80b7819a02da0dcc62f040a026c2518b7d01ee08f406381d703b2190c21a81b908ee0efc08a81c507e905c65d3828513e6081426591930fa608dc8608143a2a602de13d8ac6805b2d8c4c1822f050a0bd413d802d112a0a448458849130a50fc3bc91aa805b09ec5b1816313060054117828505ea02dc54585090a164b7c0a1810d105650fc0168253265e096a0a1cb6305ea260c00a80b70286142417482d08287142496f884902e2050a149c22f04b50a465b1822f05ea22548458985050f11a412d402d93062d8c17a8003071a50fc11780151e5600b4015805921161ad431c889522ee4b7c88a814384163bca016cf030b860f7c01680c10eca10442aa85c51d81039e00a84370b660f4c21980e7028509f61838a02849f12ac8d78a76803f007c80383b71fc108be006804f0bc2176c4c2421793ba275c24b89d484270abc1098e7305663b22107ce291e560fcc79341f98cf20c920f3c38100cd071e1c0801082ab0194429413596a64cfc5b2412d802a0f6208bc37f125d044e42b8dac81ff165c310409da5f22f8a048c53f06c901162358044810b09ac1f0407d8e9a071a03dc4fb1e550046008806788da3c0a02ec25b003247da008cf03002200fc2d78f0300221614480401180223c0c02e898526ba09ec2b2405d80223c0c2e08dbd10da09749ad826b1d82017403d80671e4a0aac053841f20d20f7c2008f2711a63c6203dcec1042e00347958e7d1c52091c03d87410e12019c7928377022a1bd403586c10139019e155812d08ca4ada02ed35b04d63b040068f2b1cfa21b412e805d1c52091c3a080670222044c768861105dd019e38f86c102690176760800d1e563ca427d803108023c9c78c880d0f6a1fbc37b90328047261400dc08f1e59004678181e7003612b4006802326b63bcc00884db09ba1444118822f1d6a0064170815d04a6000c14486b110f20cb40ca829312ba103c4614011895a008c9ad8ef3002201740078231078a08b427280a704a611ac0ae83c505a64da4006829300060a240fc85e9207623744ae85ad1186164432c405d84aa11ac256800d0d2a2c2c011935b27d63bcc0e58067250a14dc03e8eb500ba09f4946407d94662904107867b022d019e256800d111d0046256800d0021008e256800d0a16008c008c011010a02444474023802a12b41c4850b011e152c545854d04a60a0c214851f06460d8a00dc1e71e06006c235898500ce3cac0118ef280cf142c2ed80fe80473cb422f8e7d0a0221b4792841b1e4d006e0f38f03001a006c0478f2b1de6008c33c8f2c8047003400d808f1616008c18a825a8047023c00682f50a9a0a140a08695156e277459480cd050601bc4268b1c803700349ad8ef300460f1400d86111cfa21b422f8f29064e3c9c0d9807c8047000c779800d04b6019c14486b1112e0cac054802308d60b4a054c0c30061019e006825b0006029c9ad8ef306d20a0c0ae836b061e018c554814102aa11ac05480670cf219f479d41e79e06161430c890083cb0d843b8881506f103ce8bd87a9228d037606e8f968177013c4c6404581760a5c018800d01e61d2c9bf845f03ca01146df40f381760a5c018850f0722117c07940bb849e0a5c236849f0062003422f828726fe004405d8ee503ce3b9a05dd031052202ec11e8f3e852308f474140bb817608f479840bb857a116405d8f3708f611f4a0f8f1e850f3ca47968f251dc2116473e424f88da127c018800d08be093c3a58011005a3cb47928e291cfa3c9c3ac83e901763c6423d941e83cf0f7c00080311c423b741f983e9076a3ba476f8ee10bc2143c23692610d7e072c76c846b272e0a4451941e595be38820e6c0df050a16141eb83da83830e341ca943f034504be191825a8247141c1cd41078ade16e205fc019002201da055cb6905f62f12049c2871ced023e3a583970a1211ac2f88093011e00344a5408f8e960e5c047800d08b5023e047846108de11ac1cb80930a12041c8bb85f1223e155c20b840d010e02ac05f84ce81572a2c28e81230a9a0f7c0558e150506082a091d2310efa0ca2055c7e30245023e049846b08de0e5c1ef86710c461b148bb854d0a3e14742e1808f0506056c0558e751df60a1c51f8eec824739d477d82871dda0e142818ebd1d963aa477a8eef0ef615542fa812281271ae404985e50891024e0979177151611bc0e581c1039a39a42308ba103ca024c46a41e5a2ee11bc88586230a3e1574151854c839b45dc27584e7020e142447f81c188de) (ReplayFast.packedGroup 6 0x2b4a0a2c20306ba00b41b387750fb605145fc92bf17e90516101835d005a0d9c3b690c10ee2205443e806184f60d74016921900c2302c4598bfc81f73034076c35d005a486206ac33f0d0e1834736844f0d46194432982eb028902d61028bac815f03b453a80d5181225644ad80fb050228040578b8b016a0b6c60840b581f62c9406a8281140203b453a8933273a2fb42248259013638a2057c0fb164a035418780d504ee2b541408a01019a03ec59281e116c2055405780ed2726303c17f80b51efd055631185ea81f7035410880d501f602bc076939314ea0b0c60883451ded03ee05780ed272629d406a8b8b067203ec1468b61181e0c141868f7e81f702bc0768a7517160ce46018c09212e1d843ed84f3181d03b603180d5981202bc60180ed01aa12540938bec81ab03540768c0f18122ebc077830308722c92076c0ed00d2000c5008c09175e1b7410380af14ea4e4c07d833117d903ee6048baf015e29d49c980fb01ab03546088155181202bc6018497224a2eba0aacbaf066e0d045c58b25032a5162076cbaf181202bc601801501da2fb424a80ef224a0bd40aa8a95033d05565d7800301da30240578c0317da1254077844914021b740aa8a75031a026c2498e65164a09649ce415585ea054e0a5910c81db02bc0768153012a030c0fa4153981202bc60180ed1822125c5d780d5224a0d049998b2481ab30240578c031822125c06a40ed98122ebc05780ed105229d49c980fb92662c9419f912481db02540618c0f175e02bc6018a752726063425c8933164903565d7819f224902d653a8c11067a2e2c1a28b2503c22d8460480af1806303c3958bfe815f02bc6048153182203ec06a8bed053622fc53a40af81aa302405a8baf01f6054c60880ed015e111c0aa88b714e905562528fd0815f054c60880d5181225644ad80af230e29d4a3d8b8a82a702d45d781398cc20486871800d273d03ee05a8baf01f6304433085f30952438c53a8b25001a0ce41b68b8b03be095c19740fb816a2ebc06a8c09117e29d48ac833d0fa62e2c86082770ebe2b5412280cd23fe428c5fb918717d902d61ae80b501f622fc0cf40fb816a22fc53a833f01f62c944998bec81ab000c50040bb845e0c72022c00d1b5900be0178e2307ce3bca017cef308da01142028efb07f23bc477b83c31b6a00bc04a8e751662117c05d8ef50e324a72022c46d008a3bec04a8ef703962cc421740bb8aa6416c0d3845f1de902ae3c28721001206aa03dd43908a500ce104814b0066015e0ca805708fe44ea019c0d501560f7c117828500ea16cc01993a700f600fc71f4033817602ac1ef80750b660a141c680d5029600cc09d85e70bca12fc88e812108fe0dc2090c5b301560f7c10483490472015a05dc0ab050a0f5c06a84690175035606a820902960a1433640d580660a1406a827b081246ac273838d054d0356019828501aa058c1c682c681ab0a0c44240ab8412052c0198285071a02ac33682a10296058c142838d015600cc06a909d058e0f5c23940ab815600cc141888504f604a2055c12710520a0c06f8209006608bc03a807b0bee15242d98195088a21ec545818102a623ea026c0ab05fe0c1c5aa4033806608240a5822f050a09ec234866d2356096c41384e5118900ce142814b041219b415581a5002a08bc16a82cb011e11ac2fd81211e12422c31c925b024e4ccc17b80330aa239cc09c871b0fe208bc2e1804d0afa086a090c28504c50476142802d05ca2dbc46881fd02be464c055863d060e0bfc0668ab8820f2ec41278c0a80fb08bc21b90ac80f700ec1e54075a876006a019c1cd050a0a0c016803300764e9403b807b00aa1aca019c285050600b401d822f274a01dc234807b00aa50ec4118569088a041c2a2401d8a9a006e7938011006608bc2e18f2b0dee006c9c38a3e8037007412a822f1e563b042aa8179003500ce117801107da3caa00ece2902e238a40aa803300ea023c00e8f2c806700bc6de401d845e01d4047807d102200743858785043e004200ec01d045e096c7149269023a0c4c7798581006504762e28f18806708bc2e187f320fa3caa00ec22f04b601d404781210d85006e1178f2b00ea170c6de8033003a006a03ac0751e5101f603e811c80f700ec9d2848a80eb079c714853102aa36f40dc822f00f63bcc1078e7d035e0044a0b8075076e511c11d8f2d0f0a3abc4c2874f0b7608f4792420f845e079c1078067045e079c0aa8dbd037201ec2e183b7102e1dfc3f886f70afd08f626680a683cf079c0088531070232d42fb900283cf079c6de8283030600b477041e78022079c034886d0372095476085550b8608f20f3c1e70372095476085550b863c0c019823d86a61d920dcc22f1e5505560bc81550b0a3c0c0478e291cfa08bc7958f2d00ea3bca090cb0b02420ad20aac183002206e413d838102aa46620dcc22f1c5206e4a0b81b91e060f7c0e6c22f039906e613d8e29037208bc44a86b10b86004401b936b070e1dfc3f88f291e563b843b288070afe134c78c8671089a17144298641248e46ac79683a311a908de38083c2837308bc2e18e29037200dc00841b980224dac1c3877f0fe23b0483f8f2a82e30fbc00840fb86ba0694604888b09460cfc19a819f01de2c945c582a916c5005e5b1817105ea00b42a6825d1b5a))))) (q (q (q (ReplayFast.packedGroup 6 0x13c011800d0162087e1089111030a462c12940b3801a02ec117854d030e43f4357804f00460a3405983188177008c117824f043e089405d421f845e095c4bc824e80470964117823d009e0cac10f80231616072c29b8a3280470034011421f801a087c361808f08d6400a10fc32b001a008c10f81c708e5087e22f821e865711b4006832b08de1b0c10fc04f043e38549fd9002865708bc11e40238c0e008a10fc22f0ae602bc10f8b23189a2c82194c229049d0c9e2cd8187809e08bc1ba800d030d02ee11791b10b7e03a405d8374864b05440ae4321805e3bb218dc92b064105c6185817080bf017c453421d860a14f442186a51199000e13e86110c4605a4144806d001a4bbc018861f049e09c404782f5062208a415183750006089423180a70636087218ec203028d0bb697782ec812714cc049431b90fe1cb20f2cbb903ca309204dc0610d8d000e001809a84bf000c12f40bb800602ea10bc003042d005600a8a428633000c18e42b980060ae218bc00308850c5600a856a857f000c15f4313800648320f9c00303e50a9600182a48607000c1a84169800605a217bc0150a510bbe001837a85db005448342eb802a14d2172c0150b790b6e001882281c7005407140f1802a03c209fc003027d0b5e001851485a3000c1c640eb800603aa0cec00303390b1e00188c88583000c45242bd802a20ea15ac003265d0ace00187ac855f000c17242a980062a42153c01514990a8e00a89928543000c4ae413d800604f214dc01510a90a5e00a88628523005431b428d802a1c3a145c00309dd0a26001926e850b005426842818006313a13ec0032189098e00a831884a7005418b40c580060312127c003051108f600184468477000c42542398006272a11ac00313b908ae00189cc843f000c4e7420f8006275a015c015005507fe00189ec83f7000c4f541f5800627920f7c01505ed07b600189a483cf000c4df41df800627020ebc003138907560018a12839f000c4f941c3800628120e0c003138506e600189fe835f000c50841ab800627e20d3c0031411069600189d2833f000c4ec418f800627820c6c003138d060600189d082fb000c4d341778006277a0b3c0031359056e00189b882af000c4d44155800626ea0a3c003136d051600189e28287000c50b41318006286208bc00313ed045600189fa81fb000c4d940ed800626f2070c00313e903560018a1481a3000c4fe40b78006275205ad3f9041502c61c789208137005427284ed075a23fc23a8434812f01bc1cf406d802a025c0368033152901b611792ef00da0a149378097244619840c090a708fe01d4415899510ce10d48de8646812f08bc34a8623045e4bbc34a808f050a01b404b828304f643140a382f5244619840c090a70c0e198c36f840b242a1b1c0b484bf0e7a058c4ca809b025602c41998ef701a2150403040b1845e0a14051940103da219c0fd80b101a202d4467802e816b1dcc334893c81633bdc46780ef0f4a45c40ab409b81fa050477b88cf11ca16448b84097845e1a540c09215002a07540a5910b100202f414180970d8e130c29a822b1325025e117939c80db05dc047806d08d217dc36f8015045e4bbc205861f120d01b6036862304f61b7c1179223242a198c047807d01360a0c06080b108de20ac1d780b5012e08d205ac1670426221408b409b802a08bc203831a80db08bc047809b00da101c44b409b81861b7c1178285007605f421d90af038101b630f8623011e1b7c03e806d075e0a0c18880978c9a0182036c623011e1b7c11792ef0816488c331807d002a241c00a8283018202c4188831712210186030828300590186030801b045e000c036828313e62eb405a817102960c2c3938b0d012e2ecc36f82ed01c2516c857827b0bae2dd45d28bab158e063c32d8495019a120c0a783e5012a209c65488f0812f01b4141806102e20c2c5868bb1000627cc05a8bad0c1a45c45d4406d850601845d68a5b00da1c4c3ec8727234101b604b806114b6000c5d68ba7057e01b4393806114b646843e990c10fae20545d88ba90c5e50b40a1409780c2296c0018bad13e6006c21b8ba5013602dc3f2406d800627cc00d8b7d214a2e9421b8ba680c30184185806d05ea03b41ae801b000627fc4a9895514e6302c3938b23040607fc19f87710eea1dbc40a87ab0fda0454606834717d610dc5fa80cf124e063404b81b101a90456076806d14e6000c4ff806106ba1c9c00d830b16460cfc60582f503fe1dd49028c01022a10dc0a24115800627fc5f588a30d0901b6076806105ea000c4ff835d0e4e01b4456892680db03b4001806d13fd01860b8806080db03340aa406186ba01b401686d700c203b4001908b238227fc110828b04061c943b690c10eba29cc08a8bf522a6055208ac203003616cc21b8beb0136249c0eb81c3181a1b7c0ad81ef1712193c19a818a80db03b4605406b8bca006a030c0ed000627fc60586d702e20d74016862901da006c10180610e4a106421b87710eea2fac4a9895517fa29cc3de88150e2a026c5be892700da01ac0eb81d9019204c4739864b039e11e408a86eb0fd504c6098815123122c8a0b8c16302e101861ae802d04061c9436b80ed17ea018443e418d8ea630349cc860d058101863b690c10ee2205436b806082e300cc57e415584f6) (ReplayFast.packedGroup 6 0xc2c04b80dd008a0a2408f807912c60fb41e3938080f301e404b864d1112400a03cc079015a039404b81010126011414480dd06160a0c03685c3023e370c6dd8db70aa60f8c3b2854111ed047e11783c726d901e604b80ad008a0a2406e80e506160a0c11783c726da0e84448936704aa033c0a48ea306860cd403c40dd815a025c072830b008a0a241e39362812f006c08f80ad01ca101c21b83fd008a0c2c14182f500da025406e81c7029e173c4a4813d012e4c3a0a7c0d906061584184839f16d607da06ec0950e4e082c9cc81f301ba48642a1814f174d047e056840702f6024c1ef811e838f308400f40e5815a0a0c022809b00da02540b488dd01ca025c150411f845e170c12a8efb1dda267475e40d98a8601bc18140ad838e02b4141802d00d620ac4ca864c815b08bc0e3882b015a047c06c83df0566235a06cc1c71b6608bc2e181db03f20364374857f0fea1e0c2478eda83f311bc05641db845e3ba2056c1c71056265412a81db011e22c40e3882b132a09540ed808f06fe36cc141806d015a02d42a1834c83b7024c11785c31dd23bac8f68edb1d7607e476c41c78062101c00d40ad95fa02b405e8252836f22ec0ce41038342040c67c410b81a6299206ec3fd0b9d030e04380c48143093c13580c304b5017e1d792e104e900de1fc83fb1e120ff47728db3030a05e473980a11c4100266d981790e9600e40558185070208bc7848e730a721e1402f8e731b66061401c80370e962afc3858721083a00248fc40ab830a0e041178f091b6600dc02c83af00ee00f4739810b01ba10740d880ab0a71042e0db8db280a310dc6d980390e96061402883af021606de03084b4821708bc2e1803702161be40db4051830a00e401b874b00a100de01b8e2080a301440c241b790423eca085cf9f07623e4a028c22f0b8606dc10d40398e9606146d9810b0b8608bc02883fd08d205e4739821b007206de2448edf0aa60d52028cdb300a2042e1ba83fd1b6600ec085847f047a0d240df86af21fa093a0c2c1851db501460198050830b004409dcdb308da04ea09bc2ab2605019e0db801b026e4e7c033821102c6018c0c290b5017e0ad413b86ad211646ac26d82dc826f06dc0e3406785060dd40338381004615340ed9199026e054441a88fd17de2c7c1828fa483b7089405cc211017106de1418374821320cc717810907d24072070c60f01c1064e0ba824e81c3182484240cf977203845d28bbd00de12ec06780cd0cd5033e0708bb9174a4afc3ec8713040a03e40668ac90daa464c5da8bbb06ea4f3ca2640a9962e08ac0c98a3103fa067458c80a90b4a033c58681db163a12946a38a87076a001a054cb1101522c340a082f504ae067458c853b04561534442806f04e609640db8805049109ce8d887931c1106de0c98a3101d216fc0ce8b19161a1b4c58b81b7054a10d458a83bf0b8d09661158193146207f40ce8b190fb64a2c58b42578282067458c822b1556169c0c98a3103fa4d2c58b421f8a7a04968ba928b0d4a0492054c141161a067458c80a9162d079621b801a833b064c5188b0d162e08ac00d8141257e1f64389819d161e10dc58880cf09750676115806f16f9053e067814e83272c34115806f04562c5c0c9819d09961f6438988ad01e9076e5868b170456050458c853b279a181c0118694836f2c6429f8b1704562c641c986d9033a01bc8eb41938daa05020c8c37f00c1061e11e837507f206fa0b5c3ab26c505a63e28320829b08bc14f4101829605a2045c08b020104de0a5816a826b08bc856412d845e225201ac035026d048e1e6813c820708bc30b40e382960b9205dc1eb01c502a60ce82608147028c022854d0306008c41484412006030c1ba40a3808a15340c180450296028c0548829117a516c0cb82f524320dd437e80310a9a2302054c09f008a0bd4104814b01a60cec89d8279012a02a42158209029618ec17e40a9841e0d0406a40a3808a02a40518c450a7e3be2054c04505ea486448e8ef88147150477c409f824e0c3c02283750a9a0bd41288f28808b052c1418045039622f40368191032e027c0b8806b28b60bdc13d809b0146016403280a908a60f2400f40a3808a22f40a58801013e0a0c0b8806b039601b4a2d8075032209ec2d982f7017610d41a48001039602540118103014625949b141038046050405183168177011445e814b1002027c03581cb28b602f403a819104f6040c0c984230175040e2d981910046225415e93ef00ca040c7bb409f8296072c0368283117a065c188801b04f604b4069945b0dfa01d405e85e502460dcc04f412d8036052c1418311117a065c0e5806d008a0bd4011921928b601d409188890002218430380a3129a079409a41238296516c16d81cb117a064417b80bd03262004104844509ca076c05dc183062902ce2f38398809f03545b88c33036e2ba2022c14b04122cfa011c02302a2011400682d4808b02cc1938045030e08bc006808f08de11ac12b804f269a40049ff816104b2048c10f83a90175048e0a68046816708bc059824e817708f48cc8706816702cc027822f001a048c006804f130a02ce0c3822f07f608f412b887281630a2c0584045809e061c2cc822f001a0e6c1fd823d04e604b42a68045044a005417740b18b220c7415f4023816602ec0c3825704b2)) (q (ReplayFast.packedGroup 6 0x7c13d800f003204a414a8001006208bc49a8414803f003c00f802100c20064017897b0c9a003c00f8021003600041fc800f02a2006488883a4805f000421b849100f9007e025899500320a0c016800f0002007c236846b059e22a413d8295261e04f44a480e7024612ea010c561060e0c9418440198062003c117825b04f600040108283008a00bc15583df0b86006c21b85e707f217942eb805102a200642e78033006e0b4c024832302e6060c0b5851b17064e049b69485018e184c18483030976013a01bc46b005d006600d85d70bce00bc13d8031045e096c23580210506003c0a88001086e0062017c283008a00c4007802102a200e400d8051006600bc11785e50bce175c01f829d04b60b4c191889f006d00fe00d85d70bce179413d8021001e054401c8051000210dc017852b007e0066169839d0092006201fc03f017e000400d843700a603ac0b6405383460b4401f4051800224cc007403385ea1c9c000801b086e02c401080150a86041c13d803301de20bc263403396be2fd4600803315a500e601c801b005e00c4117827b0bca179c0e8801504b6003c0008031045e05441698415116a05cc0c194848073006c010802f001e0004018822f0bca096c13d85e70bae05441698473082a22d422e803783061932017c00f058a00ba019c6550c62035a017c031045e00040a6803880430c2c007400980d206141c0800107be00c41178417029a1054004803680330c4c28d400f800207940078061003600bc0358001006208bc12d828304f600cc17a8051004218e417183a700324f5402982910a221052029c35f253100860b180b305e6180c2b68323004101460a0819d0dae4cec107806f10bd00ce00d800f005e447413d8031045e175c2f3806b1b5a02fc16880eb097e1cc43e0402f80d6003c000801b086e01841d7805300ca00bc02e828300a206dc1bf402f80ca014c01786070506003c0a0819d006647040588629036e1d42032c001003610dc1d7800f00c201740c1806b0c990176235802e80a7006c0178001086e0ebc007806100d6019400d800f00d601840008437075e00bc02e8183042611c4029405d803600bc0008437075e003c030806b05c20ba417380b300ba0196235864c80bb0004018822f017e0b4430c91130e51014e0bc864c80a3006c00782e1000210dc0358069036e014a017c001003610dc1d7800f00c2175c2f3806b006208bc34a805105c20ba417380b300ba00bc20a864d0ace02fc168911307b901761a7822f006204bc1be4051845e1a54000801b086e0ebc007806100d601449ea903480a3000400d8437006208bc017803980321052017c2830036000421b83eb0282067401c8307005e4cec46e4039800200c411782df03950066018822f04f6242412d400f8036179400d800f04f600c41178283110a1b7c01c85d70032096a01cc6df006208bc3a4822d0cc60172007c001003610dc3638031045e0a0c442825b0bce175c13d800f003200cc01c4019800210dc3638dad1d4e0b44028872f1211003e000801b04f61b1c1418885001e3a9c01b8050801f491c11688b1001e006407188c280730ebc029806900de22c41bf813d07d600e42e7830280a700041ef8031015500fe01881c9045e4db400083df0b86293a013c027175900e609d80690a4900ce01880331289005607d8bb2800300fc018822f007220c40008015030600e4035803f006208bc236846b00a61b1c04d80670211014e00d806d0bce000401f85d700ea10d40f1801508da11ac1698053030600e40358064807300e400a8283019e0bd40228079029100e600a8045002a0a0c06782f500720c2c90c8283019e069c6128b650c6207dc5f54039807239d40bd801480730a0c199843b0d51005600d803f007201d416d8071002a10d2038c039132a20aa036c03f000206fc03a403f807201b4415899500e200fc2f282ac80e301cc15b806d00e6037c01c822f08da11ac16a87b90d2a01c40524073807e01b401c882b132a01cc09a809700f602b40188847045e007c2108450815b00e403680311289025e141806100da00c404b802d0ccd025e0678b5d05f621ea039c06d007e00e441589950b6600c411786e30dbe179c219919903d600b471f918d070501b601f8031045e006c213825b0b8a33e40d0851a80cf1504032814105c239e2032c031045e296201fc22f0b0600c412d403d80624cca01cc03d030601d401c803f003609ec2f385e50b6600c4117837100ca102492391ab05d213940398831084e1f0201ec183006600e401e80970e3a019c06788e7015a4cfc03640ad83a60cca04bc0330292060c01c803d1ce601e414180ce80f301e46128beb034e099c60d40798d964cfa036c307184900e603b807500da015401c80790f8200c408185c480f300c4149406d8b660d2201cc183039900c6018803b017e01e406280390062060c00d840707fa11a4117874b04aa01b42898297211500e601880790506006c0348183007205e41fe8469045e023c12a806d21160a5c312848900b6229c0d988e080db00c403c827b003601a40c18039086e0a0c036811c80f300c4019c045006500c60358097006201e404b80ad008a0374072830b05060a24036825504f608b4080875f016a01bc09e410180da06249ba40799b6e01b4056828301ca) (ReplayFast.packedGroup 6 0x9dc05dc21503cd01a60348003800620a2034c09d046a00fc03180a9040e082405d804b00d2049c45f90dd030202dc3ea85770f4243341fb82390782065432e8df7034902ee025809d03ce169c0a0803f00c602a41038868813b027403680bb013a02f455b8141007e0814025939f05ea087a05ec09d007e012c05d81410a7a018c1088a1b22b21f5c39980bd154e0c3485a86ad2116088455680bf80de08fa05ec09d007e009455640bb807e0814455804a813b09dc0a0809d015102d632b80b5037a51c43b190990c5a18ac84a40b58eba1b640de86571bda51c416c833d0ec6182c87a85ef038902ce31882ff0a7a21c202ec2770151012e01f8141009602bc054827700ba033425d8096815f050404ec36f007d01a645f8216807f00fc03488bb015100fe03482f5007e083c04e939f168e1b3413b8ab1278a2c8a04ec20f03fa018c51d406980d200fc1078b23016614fc05780a900da028c36d820309ae21f42408a3b04fe025459a86a3044202740ba8245063e2c12057c03f041e09dc18680af156102ce591806f041d02be0dd8af6815b41ac0ee4069841e01a46d9806f164501a60bc820f028200fc5918485015214ec0348b3903ba206c40c876b0ff20eec8b293b907262cd455891b1010e0054772945b273e13da04ec00d04b500a60568be3022a01045ed809d14d2456436c82b9005247a45684029815a2f8c0208bdb013a29a48ac87d50fda1f4c3ae84a50db2097405780b31702252426487630052195c2ce818b048e15d435d8682816702b45f18bdb013a29a425281150082461c2e78bc5077e03ca057c0ad17c60454020809d14d2033c0828d55170102760568be317b6010401180af019e02742508015204502be0cb804117b61b6408a852d015e2f148c383cf23a246a40cd86b50d6e112c05d8435179e089490887d70f7a18d439e8b5a815f2f6c08a8041179e45ac5d840ad97b6045402080af015a29a48e980b5234502b605789330166045456880cd0082169c5ed86d9057202b2059c0bd0342232c5e781e917b60ae408a80410166342c18d844b25161f5c3de863516b62ec48b58bc5037e0894422807102d102ce0578bdb022a01041df83cf016502f6057804117b604548b686fb016b0efc059c4a7178902be5ed81150082033c05788bf14d21bb456880b30342477a059c0410db204545c088cb113102be011939c815b45445d8403b807605bc0bf8063058102ae19788ae803b007422b40a7811e4662050cc0d0386025c60992bf0fbe1ddc36c820523d2509c56c82771765000600080a0814b00040c9409b8002061a04bc001015d0246000809081270004216408780020a92041c00125d90206000810e80ff000416b407d80020d9203dc00104a101e600080da80ef000448e4075800208ca039c001238901c6000854c80db0004127406b800208f2033c0010dc9019600081fe80c300045cf405f80022b3a02ec0011565014e0008a9a80a300045b6404f800206ba026c0010355012e000819e809300040ad40458002299a021c00116b101060008bde807f00045a1403d80022f6201cc00116fd00de0008bd2806b000457540338002050a018c001026100be0008ae4805b0004514402b80022922013c001187d00860008c44803f00045b9401b80022f3200cc00115410056000837480270004614400b8002311a004c61f02421b842fc82ec8007002405e80c1008200ec00983ff0c3e188c011921508c24bbc00592310d2e21d4a2b91110006130a005c00106ea023c03f80a726060e6c170935a8013000400d80230d2a023c30d861f273a4bbc00c82550936002c127831102c6007c26082710652089c00a82a305d6021c02180c300120f4401583df00be04443268e7d014e0864781401f8002093c047825512f208f49ad400b8936006c0118695011e186c30f921525de006412a867104ee1b848f7887506d2057403180f1155214bc005827d07be11ac049936d04ca155400793668017018c00580810106146a005c00b0055006e0118695273a4bbc00c8153273e11bc000808f0c8e11ac09f82250036007c257823d1309007e00082c88037000401183df01860dd415840198002008c03b84690bee153402a80010d2a187c30d92ef05da1b8409f401584c615c40f7400f8a0641e41c5400987fa030a000c06b001e000400f801b086e0a0c499803d016200240168b6f055e057c265806f0041002600a846d08be0024007803d000224cc00d83f9070200640c29111091a03641a640098506003c01e80b1000224cc00d8437003e002200ac01b003e003c0008437050624cc01e80b1002a0026034800916de057c2658021855e1f6438990a50099002600c8008802b003c01e827b0bce000421b801f003220ac01082211cbe1d241bf864f0002003c499801905060054393827b003e24cc0a88e73004e486412f939914e606c40cc4021803e0064000800f126609ec1418437005a0abc153806f0239007e00f80190012007c00c802108be20ac112819080430064007934d02a2058c14c800102ca00844bd8225086e0434096873c8043018400f8019001e4d346d9817100020dfc41c852507f2123449980d8803f014400f803d001d007e007801f003200041ef8031045e170c010861911b2237c244815100b600d43fa82368043))) (q (q (ReplayFast.packedGroup 6 0x1c477c800b0daa006c59d83390402098400f87d72341007e39988150c92181c121806f00621a3c032401b84ee006c01680390091006e130820503da169c05680fc801701c400485411df2001401f8013001e006c0378db3061a002c523805304ee1d14513400b802600242a0800f000a00fc0388ef9003601bc6d9830d06d608441a2801f00a2002c13b8aa91b9600ba00fc0090a82003c0098005007e01c477c801b03fa0d1403786d3278a382400f827715d1007e00a80711df200fc19c827700962b1200dc023009e051c13b86d3068a0ce40eb80d503f61a3ca488607031e18c43aa8812800b004c00780090a82008c0388d8b061e12f47d98ddd00de09dc77c801f0036013c0eb80d50b4e19d419e800503f607840c7401f81da07b402486790575006e1008261006212947d6401380120c1401f815100260bd4108807102ba444413b81128033054401f401382f201c40048541001e0bd417f8305007e004c1688211004605bc00c90b500ba1ab4235908b08d2016413b87a70462096c03484e52072021200cc2f5017a0172009c1e11df209dc923805b0026055c50e8a47284a00aa009c1b30911003e03180090a8201c4007807e801301c400f806d002614fc00c80210012004c29f80272492080426286a30b3e169c0f887d30fb206343e1871300de006c5be946b07262b74063843506b60efc4018ae2804f004c29f807105022b9c0ea85a700de07f48a880f9219e1a6436687110e1a31243c790c10f860ef41dd90e10702140c1c99199002a01ac1ef8419281e1fbc82d927d100604e461d40099df2004c0108023035a06d4013828115ce075486780f700de19f4388870d18921e3c8608695077609a41c982210011009e24c84a526a2169c576813915c500860aa8a2b284a2a7200cc01f00c601b2009c023004200d401980cd00de081407c87130fb2024c26286e10d26198401384950932004c1068018803f00a40108277000e486445d82fb267e003c00f8019096e0cd40304029808201c401e802905ea09dc021897900d6214a021c00705f622ec007853f0442010c5b781d5153a2b6c0378b9b230a1dc4399823e80870884003853f25164cfc3eb8733017e051456d82c6807b010401e827705ea09ac137826d00e2001c05d800f117636b44538179272e0462020c277000e0ae410181d4807b09dc29f80070db60d9c90c877103aa1ccc01bc06f048500a629f802904ee001a014c6db06ce48643e3877103aa30c4399806f15f225e2012c2f5061e0c2c01280ef00fa06e460584d516bd003e0038301007e00a40078023015d00a60038301007e246403880150849006e03791e4802301bc07a400f85ea0a9a003c07700e20134012803f000e01cc1828011007a24dc49d810b175a034c145806f0b522f0c00d822104821cdc39a87330e2a20643ff8b7d001e172200dc0a5119e3be2008c007009a0814012803f060a01dc0088125012d00461028305264a098400d400f860a173410e86a50b42168c0708644800f013403b807100462f6c020802917622f540378007019e005424a8011204e0fc40ac4007976201dc0268025007e2f6c10280410db216a403793c515a22f142df80e9024e2f140148bd500821b64102894314d225a464c85ab000e0564924915b0fae1f5406580990d4616843c790b90b8e0efc1ac843502660e4c1a2800f07710096026807700ae02c40128bdb008200a45d88a690db24f142d48bd512d201bc5688bc51932001c0ac924922b616ac2df80e90fae032404c86a30f1e171c1df8ccd086a416c1c9877b07160ee2012c0570162013403b8025175a025c0929425002e2b1a012c0570162013403b8025006e0e4c01e806f07761e343ca878f0f761c5c3ff80f9269207643528479179500de012805701620134039803d0b522f0c9e28acd01d216fc03b8071037e10cc04a801501360f4401b8b5716de01bc059881d0e72090a01bc023053212dc05b80670cde496c14d4025809a01bc039805700e218540128393257e1f5c3c792c10702466405a8043008a00dc02f8039819a12ea01bc06b096e021c0df8039006e0efc52f40b580e218541c9806f257e1f5c3c792c10702466403580b100ee008ca35934b279a031c2cf8607086a025434a88651e6d015e02680d3040a01dc03880b500ae0bd40518a571761015e104814b054e0b4402b8999017b4ea404e40b5804602d42ff404d80ee01c401181cf022a02f402680a3054e02d605788f5024e033a057c469015d01360268117039e008c058928b0fae1f4c3ea87d9102a42e43f687f9016624e40bb81df096e02d406084e90c850306352934a816b07d40b3804d0db208ec06882a9027a02d205ec115039e045c026807700e200fc18280bd022a00fc18281cf00ff028c0a5945b00fd02f605882608177511403640b781fe07bc114824c815f046c03640a988d611b402e40a7859a40d401f409d8596084c01f409580d60f3c00a406980ba01ac053405d8f720b5401f404b8cc6466a01fc09d00ba025401f882902f900fe025809d00d202a413b81e70b4e00fc10081410a7a4d42034c03f00d222ec0774069807e01740da933e80bb02bc0a0809d00d205f401f804b0db202a405e8235027202dc64c87d90ff2017405d40bd828200fc04e806902fa012c8ac87d90ff2) (ReplayFast.packedGroup 4 0x9544bc801a804300fc0009363000a025c036800704b6216c125820b0d2a00940588607036a4d8453b4001800a0bd40108001002a01ec7944021812e001c058921900f601d433f8c0a803f0c04003401b80d64d6a007c00f248d005e00b803e801f0c3c10890b50d5a1aac1d181630046003a00bc06d000a005a008c2770021004e004805c802301b4008830f000a0c34031802300261a5400d803e8027181c0028ad70382025c00993cd15a5004e56b853d012d00460388011002600fc036939f00c6001400dcabb15ae2b4c56c8a2105f22cea009c01100da018c0028013003e229c0bc801b0c0e266200dc17900362aec56b8ad30382025c02d81a905fe087a00fc0131b59006e01681ed144e10fc515401380da08440089247269a215a008c06d0422008c0b1800b03c242d435682f1064a003e8d584e501120a1a005d39f0012057405c91ab11aa0172004c071029605ec0bc800508de008c01f80a7128e1a542a18985012a0c6a002c009000a001c183933b0012001400780b100da001c183872500e2002c008828f009d0046125800701620c1c39287750e2a008c94a80108017001c2a0800b028e07ec19a8ef88017001c05883070e4a1dc43998541006d001600980090a8201c400281831dcd0016002803f0026003c00485410046)) (q (ReplayFast.packedGroup 3 0x5e000805d011e005c006c07b1dcd000600680710001009e09b821280170aac12e800a80130aac00440138556004a007c25d001e00fa012c25d0115008612e808c8037097442b4015850a00fa001d001007d00060c180050006018c00a8003061a00041558009012e0dac1b490e305861a5433092570256024403c808104ee12645549380802b000c18680010142025c155801504460d143c580790a863cda00acef91dee02442528078800f005437b40038036028c00082f5000e01ec77c83410006028200dc00105560bd40038005010602c404b836700f63be433f849c800300fc0c1830f007e027c000806d0042) (q (ReplayFast.packedGroup 2 0x404e805d000a005c0088211273e42d405086ad003a0954001846b02de003c17880210046001c20b80250829000e10890b500ba02742fd86470006057445780a902c240f40238014803b084485a86af00ba02742fd802304b600a401d847f0bee0154257806b003900a610890b50d564444323815d0155) (ReplayFast.packedGroup 1 0xe01c4001800100120b4400280110016009c00940078006002403880012222000c00280110422002c00d8dac800b007c00640038032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29869 : (runProg 6 (evenMask 217) (s29869,get4 s29869 0) p29869).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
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
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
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
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h18 h20 h40 h76 h82 h84 h86 h88 h94 h100 h106 h108 h110
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u76 Z2272 76) 106) 108)
  have u112 := (R u108 (R u106 (R u76 Z2281 76) 106) 108)
  have u124 := (R u108 (R u106 (R u76 Z2284 76) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29869 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3829,(R Z7779 u40 40),(R u1 Z3 1)⟩,⟨(R u15 Z762 15),(R Z4865 u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1957,(R (R Z5779 u100 100) u112 112),Z1957,Z1957⟩,⟨(R u113 Z2955 113),Z6857,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4158,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5162,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2312,(R (R Z6036 u18 18) u82 82),Z2312,Z2312⟩,⟨Z3199,(R (R (R Z7049 u18 18) u82 82) u110 110),Z3199,Z3199⟩⟩,⟨⟨Z386,(R Z4462 u124 124),Z386,Z386⟩,⟨(R u20 Z1405 20),Z5523,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u49 Z2546 49),(R (R Z6223 u18 18) u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3345,(R (R Z7249 u18 18) u82 82),Z3345,Z3345⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R (R Z4678 u107 107) u112 112),(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨Z1712,(R Z5661 u124 124),Z1712,Z1712⟩,⟨(R Z2778 u22 22),Z6668,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3637,(R Z7640 u94 94),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3868,(R (R Z7827 u40 40) u110 110),(R u65 Z28 65)⟩,⟨Z917,(R Z5092 u100 100),Z917,Z917⟩,⟨(R Z2002 u40 40),Z5810,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3009,(R (R Z6905 u18 18) u82 82),Z3009,Z3009⟩⟩,⟨⟨(R Z270 u22 22),Z4322,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1282,(R Z5190 u124 124),Z1282,Z1282⟩,⟨Z2362,Z6108,Z2362,Z2362⟩,⟨(R u63 Z3237 63),(R Z7167 u110 110),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4510,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1490,(R Z5543 u100 100),Z1490,Z1490⟩,⟨(R u113 Z2623 113),Z6416,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3420,(R (R Z7270 u18 18) u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z660 79),(R Z4730 u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1789,Z5706,Z1789,Z1789⟩,⟨(R u63 Z2808 63),Z6735,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3672,Z7665,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3994,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u20 Z995 20) u24 24),Z5114,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R (R Z2078 u100 100) u112 112),Z5867,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨Z3086,(R Z6978 u110 110),Z3086,Z3086⟩⟩,⟨⟨(R u86 Z292 86),Z4370,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R Z1314 u18 18),Z5445,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2470,Z6168,Z2470,Z2470⟩,⟨(R u127 Z3260 127),(R (R (R Z7195 u18 18) u40 40) u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u76 Z486 76),Z4544,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1513,Z5580,Z1513,Z1513⟩,⟨(R u20 Z2667 20),(R (R Z6519 u94 94) u110 110),(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3524,(R (R Z7292 u18 18) u82 82),Z3524,Z3524⟩⟩,⟨⟨Z708,Z4802,Z708,Z708⟩,⟨Z1873,(R Z5726 u107 107),Z1873,Z1873⟩,⟨Z2855,(R (R (R Z6760 u18 18) u82 82) u110 110),Z2855,Z2855⟩,⟨Z3724,(R Z7695 u94 94),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4042 u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1142,(R Z5142 u107 107),Z1142,Z1142⟩,⟨(R u108 (R u106 Z2165 106) 108),Z5983,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u127 Z3153 127),(R Z7012 u110 110),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4414 u124 124),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1369,(R Z5486 u124 124),Z1369,Z1369⟩,⟨(R u113 Z2528 113),(R (R Z6198 u18 18) u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3294 127),(R (R (R Z7231 u18 18) u40 40) u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4586 u100 100),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1628 u24 24),(R Z5614 u100 100),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2731 113),(R Z6604 u40 40),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3595,(R (R Z7440 u94 94) u110 110),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z743 79),(R Z4834 u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1929,Z5751,Z1929,Z1929⟩,⟨(R u88 Z2901 88),(R Z6829 u94 94),(R u88 Z2901 88),(R u88 Z2901 88)⟩,⟨Z3765,(R Z7737 u110 110),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3842,(R Z7792 u110 110),(R u1 Z12 1)⟩,⟨(R u79 (R u76 Z785 76) 79),(R Z4872 u112 112),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1966,(R (R Z5783 u100 100) u112 112),Z1966,Z1966⟩,⟨Z2969,(R Z6866 u40 40),Z2969,Z2969⟩⟩,⟨⟨(R u65 Z232 65),(R Z4174 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5168 u112 112),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2341,Z6072,Z2341,Z2341⟩,⟨Z3208,Z7065,Z3208,Z3208⟩⟩,⟨⟨(R u88 Z395 88),Z4470,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1421,(R Z5530 u124 124),Z1421,Z1421⟩,⟨(R u113 Z2569 113),(R (R Z6228 u18 18) u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3378,(R (R Z7255 u18 18) u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z619 15),(R Z4694 u112 112),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1736 u42 42),(R (R Z5668 u100 100) u112 112),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2787,(R Z6695 u110 110),Z2787,Z2787⟩,⟨Z3644,Z7644,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3878,(R Z7831 u40 40),(R u65 Z32 65)⟩,⟨Z961,Z5099,Z961,Z961⟩,⟨Z2009,(R Z5814 u124 124),Z2009,Z2009⟩,⟨Z3018,(R (R (R Z6910 u18 18) u40 40) u82 82),Z3018,Z3018⟩⟩,⟨⟨Z275,(R Z4332 u100 100),Z275,Z275⟩,⟨Z1287,Z5419,Z1287,Z1287⟩,⟨(R Z2369 u42 42),(R Z6128 u94 94),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u63 Z3247 63),(R (R (R Z7177 u18 18) u82 82) u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4520,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1494 u94 94),(R Z5550 u100 100),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2634 113),Z6460,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3458,(R (R (R Z7275 u18 18) u40 40) u82 82),Z3458,Z3458⟩⟩,⟨⟨Z683,Z4755,Z683,Z683⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5711 u100 100) u107 107),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u63 Z2820 63),(R Z6744 u110 110),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3684,(R Z7672 u40 40),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z88,Z4006,Z88,Z88⟩,⟨(R Z1048 u22 22),Z5124,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R Z2082 u100 100) u112 112),(R (R Z5871 u112 112) u124 124),(R (R Z2082 u100 100) u112 112),(R (R Z2082 u100 100) u112 112)⟩,⟨(R Z3095 u44 44),(R Z6984 u94 94),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z302 15),Z4380,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1330,Z5455,Z1330,Z1330⟩,⟨(R Z2478 u40 40),(R (R Z6175 u18 18) u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3264,(R (R Z7215 u18 18) u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u76 Z497 76),Z4550,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R Z1525 u22 22),(R Z5584 u124 124),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6536,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3543,Z7299,Z3543,Z3543⟩⟩,⟨⟨(R (R Z721 u94 94) u110 110),Z4813,(R (R Z721 u94 94) u110 110),(R (R Z721 u94 94) u110 110)⟩,⟨Z1893,(R Z5738 u107 107),Z1893,Z1893⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6775 u110 110),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3742,(R (R Z7705 u40 40) u94 94),Z3742,Z3742⟩⟩⟩,⟨⟨⟨Z141,Z4130,Z141,Z141⟩,⟨(R Z1154 u24 24),(R Z5146 u124 124),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2172 106),Z5996,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3164 127),(R Z7020 u40 40),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4422,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1382,(R Z5505 u112 112),Z1382,Z1382⟩,⟨(R u113 Z2532 113),(R (R Z6203 u18 18) u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3318,(R (R Z7236 u18 18) u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z594 76),(R Z4606 u112 112),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u88 Z1649 88),(R Z5630 u124 124),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2739 113),(R Z6615 u110 110),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3604,(R Z7454 u40 40),Z3604,Z3604⟩⟩,⟨⟨(R u79 Z747 79),Z4840,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1933,(R Z5756 u100 100),Z1933,Z1933⟩,⟨Z2906,(R Z6836 u94 94),Z2906,Z2906⟩,⟨Z3774,(R Z7744 u110 110),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,(R (R Z7799 u40 40) u110 110),(R u65 Z20 65)⟩,⟨(R u79 (R u76 Z790 76) 79),(R Z4898 u112 112),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1973,(R Z5787 u100 100),Z1973,Z1973⟩,⟨(R Z2986 u42 42),(R Z6878 u110 110),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4182 u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1259,(R Z5182 u107 107),Z1259,Z1259⟩,⟨(R Z2345 u110 110),(R Z6087 u110 110),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R (R Z3226 u94 94) u110 110),Z7128,(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩⟩,⟨⟨Z406,Z4478,Z406,Z406⟩,⟨(R (R Z1442 u84 84) u124 124),Z5534,(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨(R u113 Z2575 113),Z6264,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3394,(R (R (R Z7261 u18 18) u82 82) u110 110),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z645 79),(R Z4710 u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1761 u100 100),(R Z5676 u112 112),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2793,(R (R Z6714 u18 18) u82 82),Z2793,Z2793⟩,⟨Z3656,Z7650,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3883,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z966 u84 84),Z5104,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2027,(R (R Z5833 u112 112) u124 124),Z2027,Z2027⟩,⟨(R u63 Z3025 63),(R (R Z6915 u18 18) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u86 Z283 86),(R Z4354 u112 112),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1292,(R Z5427 u112 112),Z1292,Z1292⟩,⟨(R Z2374 u42 42),(R Z6143 u40 40),(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R u127 Z3251 127),(R (R Z7182 u18 18) u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z459,(R Z4532 u107 107),Z459,Z459⟩,⟨Z1499,(R Z5557 u124 124),Z1499,Z1499⟩,⟨Z2647,(R Z6480 u110 110),Z2647,Z2647⟩,⟨Z3467,(R (R Z7280 u18 18) u82 82),Z3467,Z3467⟩⟩,⟨⟨Z689,Z4759,Z689,Z689⟩,⟨Z1821,(R (R Z5715 u100 100) u124 124),Z1821,Z1821⟩,⟨(R u127 Z2837 127),(R (R Z6751 u18 18) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3699,(R Z7684 u110 110),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4014,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u86 Z1058 86),Z5129,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2105 u42 42),Z5956,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3125 63),Z6992,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z315 15),Z4392,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1338 u82 82),(R Z5462 u124 124),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u49 Z2512 49),(R (R Z6186 u18 18) u82 82),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u63 Z3268 63),(R (R (R Z7220 u18 18) u40 40) u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u106 (R u76 Z501 76) 106),(R Z4572 u100 100),(R u106 (R u76 Z501 76) 106),(R u106 (R u76 Z501 76) 106)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5598 u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2700,(R Z6555 u110 110),Z2700,Z2700⟩,⟨Z3561,Z7324,Z3561,Z3561⟩⟩,⟨⟨(R u15 Z728 15),Z4817,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1900,(R Z5743 u112 112),Z1900,Z1900⟩,⟨Z2886,(R Z6814 u110 110),Z2886,Z2886⟩,⟨Z3756,(R (R (R Z7714 u40 40) u94 94) u110 110),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4138,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u88 Z1161 88),(R Z5152 u100 100),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2182 106),(R Z6015 u110 110),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3177,(R (R Z7040 u18 18) u82 82),Z3177,Z3177⟩⟩,⟨⟨Z364,Z4434,Z364,Z364⟩,⟨Z1392,Z5510,Z1392,Z1392⟩,⟨(R u113 Z2536 113),(R (R (R Z6208 u18 18) u40 40) u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3322,(R (R (R Z7240 u18 18) u82 82) u94 94),Z3322,Z3322⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R Z4616 u124 124),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5649 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2750,(R Z6632 u40 40),Z2750,Z2750⟩,⟨Z3616,(R Z7585 u94 94),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z751 79),Z4848,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1943,(R Z5760 u100 100),Z1943,Z1943⟩,⟨(R u49 Z2927 49),Z6846,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3813,(R Z7752 u40 40),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3862,Z7805,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4902,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1977,(R Z5802 u107 107),Z1977,Z1977⟩,⟨(R Z2991 u42 42),Z6891,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z258,Z4314,Z258,Z258⟩,⟨Z1265,Z5186,Z1265,Z1265⟩,⟨Z2352,(R (R Z6102 u18 18) u82 82),Z2352,Z2352⟩,⟨(R u63 Z3232 63),(R Z7145 u40 40),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4500 u112 112),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1464,Z5539,Z1464,Z1464⟩,⟨(R u49 Z2598 49),Z6287,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3412,(R (R (R Z7265 u18 18) u40 40) u82 82),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z656 79),(R Z4718 u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1785,Z5701,Z1785,Z1785⟩,⟨(R u86 Z2798 86),(R Z6724 u40 40),(R u86 Z2798 86),(R u86 Z2798 86)⟩,⟨Z3665,Z7657,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3966 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z979 20),Z5110,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2060,(R Z5863 u112 112),Z2060,Z2060⟩,⟨(R u127 Z3062 127),(R Z6960 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z288,(R Z4362 u124 124),Z288,Z288⟩,⟨Z1300,Z5432,Z1300,Z1300⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6156 u110 110),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3255 127),(R (R Z7187 u18 18) u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),(R Z4538 u112 112),(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨Z1506,(R (R Z5573 u107 107) u112 112),Z1506,Z1506⟩,⟨(R u20 Z2660 20),(R Z6503 u94 94),(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3515,(R (R (R Z7288 u18 18) u82 82) u110 110),Z3515,Z3515⟩⟩,⟨⟨Z693,Z4765,Z693,Z693⟩,⟨(R Z1841 u40 40),(R Z5721 u112 112),(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R u127 Z2847 127),(R (R Z6755 u18 18) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3706,(R Z7689 u94 94),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4030,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z5137,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u106 Z2116 106),(R (R Z5962 u18 18) u82 82),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3138 63),Z6998,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4406 u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1343,(R Z5472 u100 100),Z1343,Z1343⟩,⟨(R u49 Z2524 49),(R (R (R Z6192 u18 18) u82 82) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3272 63),(R (R (R Z7227 u18 18) u82 82) u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4577 u100 100),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5605,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2717 49),Z6580,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3578,(R (R Z7349 u94 94) u110 110),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z735 15),Z4823,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1920,(R Z5747 u112 112),Z1920,Z1920⟩,⟨Z2897,(R Z6822 u40 40),Z2897,Z2897⟩,⟨Z3761,(R (R Z7727 u94 94) u110 110),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z194,Z4148,Z194,Z194⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5156 u100 100),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z2214 u44 44),Z6028,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3195,(R (R Z7044 u18 18) u82 82),Z3195,Z3195⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4454 u112 112),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u20 Z1396 20),(R Z5519 u124 124),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2541,(R (R (R Z6218 u18 18) u82 82) u110 110),Z2541,Z2541⟩,⟨Z3327,(R (R (R Z7245 u18 18) u82 82) u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R Z4644 u124 124),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5655,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2774,(R Z6647 u40 40),Z2774,Z2774⟩,⟨Z3620,(R Z7633 u94 94),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z757 79),Z4856,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1951,(R (R Z5766 u100 100) u124 124),Z1951,Z1951⟩,⟨(R u113 Z2943 113),(R Z6852 u110 110),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3823,Z7766,Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3830,(R Z7780 u40 40),(R u1 Z4 1)⟩,⟨(R u15 Z766 15),(R (R Z4866 u100 100) u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1960,(R Z5780 u100 100),Z1960,Z1960⟩,⟨(R u113 Z2956 113),(R Z6859 u110 110),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4166 u107 107),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z5163 u124 124),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2319,Z6063,Z2319,Z2319⟩,⟨Z3200,(R (R Z7050 u18 18) u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u88 Z389 88),(R Z4464 u124 124),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1407,(R Z5526 u107 107),Z1407,Z1407⟩,⟨(R u49 Z2547 49),(R (R Z6224 u18 18) u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3352,(R (R (R Z7250 u18 18) u40 40) u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R (R Z4680 u107 107) u112 112),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨(R Z1733 u42 42),Z5662,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R Z2779 u22 22),Z6670,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3639,(R Z7641 u94 94),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3873,(R (R Z7828 u40 40) u110 110),(R u65 Z29 65)⟩,⟨(R u20 Z922 20),Z5093,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2004,(R Z5811 u112 112),Z2004,Z2004⟩,⟨(R u106 Z3010 106),(R (R (R Z6906 u18 18) u82 82) u94 94),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R Z271 u22 22),Z4326,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1283,Z5191,Z1283,Z1283⟩,⟨Z2363,Z6112,Z2363,Z2363⟩,⟨(R u63 Z3238 63),(R (R Z7173 u18 18) u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4514 u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1491,(R (R Z5547 u100 100) u112 112),Z1491,Z1491⟩,⟨(R u113 Z2624 113),(R Z6424 u40 40),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3452,(R (R Z7271 u18 18) u82 82),Z3452,Z3452⟩⟩,⟨⟨Z669,(R Z4732 u124 124),Z669,Z669⟩,⟨Z1791,(R Z5707 u124 124),Z1791,Z1791⟩,⟨(R u63 Z2811 63),(R Z6737 u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3680,(R (R Z7669 u40 40) u110 110),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3996,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u20 (R Z996 u18 18) 20) u24 24),Z5116,(R (R u20 (R Z996 u18 18) 20) u24 24),(R (R u20 (R Z996 u18 18) 20) u24 24)⟩,⟨(R Z2079 u100 100),(R Z5868 u124 124),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R Z3092 u44 44),Z6979,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u86 Z293 86),Z4374,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1317,Z5446,Z1317,Z1317⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R Z6170 u18 18) u82 82),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3261 127),(R (R Z7196 u18 18) u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4545 u124 124),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1516,(R Z5581 u112 112),Z1516,Z1516⟩,⟨Z2668,(R Z6522 u94 94),Z2668,Z2668⟩,⟨Z3525,Z7294,Z3525,Z3525⟩⟩,⟨⟨(R Z718 u94 94),(R Z4803 u100 100),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1879,(R Z5728 u112 112),Z1879,Z1879⟩,⟨Z2859,(R (R Z6761 u18 18) u82 82),Z2859,Z2859⟩,⟨Z3733,(R (R Z7698 u40 40) u94 94),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4044 u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1150 u24 24),Z5143,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5986 u94 94),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u127 Z3154 127),Z7014,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4416 u124 124),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1371,(R Z5501 u124 124),Z1371,Z1371⟩,⟨(R u113 Z2529 113),(R (R Z6199 u18 18) u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3299 127),(R (R Z7232 u18 18) u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4588 u100 100),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1629,(R (R Z5615 u100 100) u124 124),Z1629,Z1629⟩,⟨(R u113 Z2732 113),Z6607,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3596,(R Z7441 u94 94),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z744 79),(R Z4836 u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1930,(R Z5752 u124 124),Z1930,Z1930⟩,⟨(R u88 Z2903 88),(R Z6830 u94 94),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3769,Z7739,Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3845,Z7794,(R u1 Z15 1)⟩,⟨(R u79 Z786 79),Z4875,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1969,(R (R (R Z5784 u100 100) u112 112) u124 124),Z1969,Z1969⟩,⟨Z2976,(R Z6867 u40 40),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z233 65),(R Z4176 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1235,Z5171,Z1235,Z1235⟩,⟨(R Z2342 u110 110),(R Z6075 u40 40),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3214,Z7115,Z3214,Z3214⟩⟩,⟨⟨(R u88 Z398 88),Z4472,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R u76 Z1423 76),Z5531,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u113 Z2570 113),(R (R Z6230 u18 18) u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3380,(R (R Z7256 u18 18) u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z621 15),(R Z4696 u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1737 u42 42),(R Z5669 u100 100),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u86 Z2788 86),(R Z6700 u110 110),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3647,(R Z7645 u40 40),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3879,(R Z7832 u40 40),(R u65 Z34 65)⟩,⟨Z963,(R Z5100 u124 124),Z963,Z963⟩,⟨Z2010,(R Z5816 u124 124),Z2010,Z2010⟩,⟨(R u63 Z3019 63),(R (R Z6911 u18 18) u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u86 Z276 86),Z4334,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1288,Z5420,Z1288,Z1288⟩,⟨(R Z2370 u42 42),Z6132,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u127 Z3248 127),(R (R Z7178 u18 18) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4522,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1495 u94 94),Z5554,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2635 113),Z6463,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3460,(R (R (R Z7276 u18 18) u40 40) u82 82),Z3460,Z3460⟩⟩,⟨⟨Z686,Z4756,Z686,Z686⟩,⟨(R Z1814 u100 100),(R Z5712 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z2824 63),Z6745,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3686,Z7675,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4007,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u86 Z1051 86),(R Z5125 u124 124),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2083,(R Z5872 u124 124),Z2083,Z2083⟩,⟨(R Z3096 u44 44),(R (R Z6985 u40 40) u94 94),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4384 u100 100),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z5458 u107 107),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z6176 u18 18) u82 82),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3265 63),(R (R (R Z7216 u18 18) u82 82) u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z4552,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨(R Z1526 u22 22),Z5585,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R (R (R Z2697 u84 84) u100 100) u124 124),Z6540,(R (R (R Z2697 u84 84) u100 100) u124 124),(R (R (R Z2697 u84 84) u100 100) u124 124)⟩,⟨Z3553,Z7305,Z3553,Z3553⟩⟩,⟨⟨(R (R Z722 u94 94) u110 110),Z4814,(R (R Z722 u94 94) u110 110),(R (R Z722 u94 94) u110 110)⟩,⟨Z1894,(R (R Z5739 u107 107) u112 112),Z1894,Z1894⟩,⟨(R (R Z2883 u24 24) u40 40),Z6776,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3745,(R (R Z7708 u94 94) u110 110),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z4132,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R u88 Z1156 88),Z5147,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6000,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u127 Z3165 127),(R Z7031 u110 110),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z349,Z4426,Z349,Z349⟩,⟨Z1388,(R Z5506 u124 124),Z1388,Z1388⟩,⟨(R u113 Z2533 113),(R (R Z6204 u18 18) u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3319,(R (R Z7237 u18 18) u82 82),Z3319,Z3319⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R Z4608 u112 112),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨(R u88 Z1650 88),(R (R Z5639 u107 107) u112 112),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2743 113),Z6624,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3613,(R Z7472 u40 40),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z748 79),(R Z4845 u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1934,(R (R Z5757 u100 100) u112 112),Z1934,Z1934⟩,⟨Z2912,Z6839,Z2912,Z2912⟩,⟨Z3794,Z7746,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3858,(R Z7800 u40 40),(R u65 Z21 65)⟩,⟨Z811,(R (R Z4899 u112 112) u124 124),Z811,Z811⟩,⟨(R Z1974 u110 110),(R (R Z5788 u100 100) u124 124),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z2988 u42 42),Z6881,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z244,(R Z4184 u124 124),Z244,Z244⟩,⟨Z1260,(R Z5183 u112 112),Z1260,Z1260⟩,⟨Z2347,Z6095,Z2347,Z2347⟩,⟨(R (R Z3227 u94 94) u110 110),(R Z7133 u110 110),(R (R Z3227 u94 94) u110 110),(R (R Z3227 u94 94) u110 110)⟩⟩,⟨⟨(R u1 Z414 1),Z4482,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1447,(R Z5536 u107 107),Z1447,Z1447⟩,⟨(R Z2593 u82 82),(R Z6267 u40 40),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3395,(R (R Z7262 u18 18) u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z646 79),(R Z4712 u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1765,Z5677,Z1765,Z1765⟩,⟨(R u86 Z2794 86),(R Z6720 u94 94),(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3658,Z7652,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3884,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z967 u84 84),(R Z5105 u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2028,(R Z5834 u112 112),Z2028,Z2028⟩,⟨(R u63 Z3036 63),(R (R Z6916 u18 18) u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z284,(R Z4356 u112 112),Z284,Z284⟩,⟨Z1294,Z5428,Z1294,Z1294⟩,⟨Z2401,(R Z6144 u40 40),Z2401,Z2401⟩,⟨(R u127 Z3252 127),(R (R (R Z7184 u18 18) u82 82) u110 110),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z465,Z4534,Z465,Z465⟩,⟨Z1501,Z5558,Z1501,Z1501⟩,⟨Z2653,Z6482,Z2653,Z2653⟩,⟨Z3510,(R (R Z7281 u18 18) u82 82),Z3510,Z3510⟩⟩,⟨⟨Z690,(R Z4762 u107 107),Z690,Z690⟩,⟨Z1822,(R Z5716 u100 100),Z1822,Z1822⟩,⟨(R u127 Z2840 127),(R (R Z6752 u18 18) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3701,Z7685,Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z113,Z4016,Z113,Z113⟩,⟨Z1075,(R Z5134 u112 112),Z1075,Z1075⟩,⟨(R Z2107 u42 42),Z5959,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3126 63),Z6993,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4400 u107 107),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z5469 u100 100) u112 112),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u49 Z2514 49),(R (R Z6188 u18 18) u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3269 63),(R (R Z7221 u18 18) u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4573 u100 100) u112 112),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5599,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2706 49),Z6564,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3566,(R Z7325 u40 40),Z3566,Z3566⟩⟩,⟨⟨(R u15 Z729 15),Z4818,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1901,Z5744,Z1901,Z1901⟩,⟨(R u88 Z2889 88),(R Z6818 u94 94),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3758,(R (R Z7715 u40 40) u94 94),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4140,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u88 Z1162 88),(R (R Z5153 u100 100) u112 112),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z6016 u110 110),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3182,(R (R Z7041 u18 18) u82 82),Z3182,Z3182⟩⟩,⟨⟨(R Z374 u24 24),(R Z4448 u107 107),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1393,(R Z5511 u100 100),Z1393,Z1393⟩,⟨(R u113 Z2537 113),(R (R Z6210 u18 18) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3324,(R (R (R (R Z7241 u18 18) u40 40) u82 82) u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z603 76),Z4618,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5650 u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2753,(R (R Z6639 u40 40) u110 110),Z2753,Z2753⟩,⟨Z3617,(R Z7593 u110 110),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z752 79),(R Z4849 u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1944,(R Z5763 u100 100),Z1944,Z1944⟩,⟨(R u49 Z2930 49),Z6847,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3814,(R Z7755 u110 110),Z3814,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3863,(R Z7813 u110 110),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5088,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1990,(R (R Z5803 u107 107) u112 112),Z1990,Z1990⟩,⟨(R u106 Z2997 106),(R Z6894 u40 40),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z262,Z4316,Z262,Z262⟩,⟨Z1267,(R Z5187 u112 112),Z1267,Z1267⟩,⟨Z2356,(R (R Z6103 u18 18) u82 82),Z2356,Z2356⟩,⟨(R u63 Z3233 63),(R (R Z7154 u40 40) u110 110),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4502,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1465,(R Z5540 u124 124),Z1465,Z1465⟩,⟨(R u49 Z2610 49),Z6328,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3415,(R (R Z7266 u18 18) u82 82),Z3415,Z3415⟩⟩,⟨⟨(R u79 Z657 79),(R Z4720 u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1786,(R (R Z5703 u112 112) u124 124),Z1786,Z1786⟩,⟨(R u86 Z2799 86),(R Z6727 u110 110),(R u86 Z2799 86),(R u86 Z2799 86)⟩,⟨Z3666,Z7658,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3978,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z980 20),(R Z5111 u112 112),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2066,(R (R Z5864 u112 112) u124 124),Z2066,Z2066⟩,⟨(R (R Z3068 u107 107) u124 124),Z6972,(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨(R u86 Z289 86),(R Z4364 u124 124),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1301,(R Z5433 u100 100),Z1301,Z1301⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6159,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3256 127),(R (R Z7190 u18 18) u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R Z4539 u112 112),(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1507,(R (R Z5575 u107 107) u124 124),Z1507,Z1507⟩,⟨Z2664,(R (R Z6507 u40 40) u94 94),Z2664,Z2664⟩,⟨Z3517,(R (R (R Z7289 u18 18) u82 82) u110 110),Z3517,Z3517⟩⟩,⟨⟨Z694,(R Z4766 u124 124),Z694,Z694⟩,⟨(R (R Z1843 u40 40) u44 44),Z5722,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u127 Z2849 127),(R (R Z6756 u18 18) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3716,(R (R Z7690 u40 40) u94 94),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4032,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R Z5138 u100 100),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R u106 Z2119 106),(R (R Z5963 u18 18) u82 82),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u63 Z3140 63),Z6999,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4408 u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1363,(R Z5477 u112 112),Z1363,Z1363⟩,⟨(R u113 Z2525 113),(R (R Z6194 u18 18) u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3273 63),(R (R Z7228 u18 18) u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4579 u100 100),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5606 u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2719 49),(R Z6587 u110 110),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3579,(R Z7350 u94 94),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z739 15),(R Z4824 u124 124),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1922,(R (R Z5748 u112 112) u124 124),Z1922,Z1922⟩,⟨(R u88 Z2898 88),(R Z6825 u110 110),(R u88 Z2898 88),(R u88 Z2898 88)⟩,⟨Z3762,(R Z7730 u94 94),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4150 u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5159 u107 107),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2295,Z6031,Z2295,Z2295⟩,⟨Z3196,(R (R Z7045 u18 18) u82 82),Z3196,Z3196⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4456 u112 112),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u20 Z1399 20),Z5520,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u49 Z2542 49),(R (R (R Z6219 u18 18) u82 82) u110 110),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3335,(R (R (R Z7246 u18 18) u82 82) u94 94),Z3335,Z3335⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z4648,(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5657 u107 107),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2775 u22 22),(R Z6648 u40 40),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3632,(R Z7634 u94 94),Z3632,Z3632⟩⟩,⟨⟨Z758,(R Z4857 u124 124),Z758,Z758⟩,⟨Z1953,(R (R Z5774 u100 100) u107 107),Z1953,Z1953⟩,⟨(R u113 Z2947 113),Z6853,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3826,Z7767,Z3826,Z3826⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3831,(R Z7781 u40 40),(R u1 Z5 1)⟩,⟨(R u15 Z767 15),(R Z4867 u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1962,(R (R Z5781 u100 100) u124 124),Z1962,Z1962⟩,⟨(R u113 Z2958 113),(R Z6863 u40 40),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4168 u107 107),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5164,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2339,Z6064,Z2339,Z2339⟩,⟨Z3201,(R (R Z7051 u18 18) u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u88 Z391 88),Z4466,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u20 Z1409 20),(R Z5528 u112 112),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u49 Z2549 49),(R (R Z6226 u18 18) u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3372,(R (R (R Z7253 u18 18) u82 82) u110 110),Z3372,Z3372⟩⟩,⟨⟨(R u76 Z612 76),(R (R Z4688 u107 107) u124 124),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R Z1734 u42 42),(R Z5663 u100 100),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2781,(R Z6690 u110 110),Z2781,Z2781⟩,⟨Z3641,(R Z7642 u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3874,(R (R Z7829 u40 40) u110 110),(R u65 Z30 65)⟩,⟨Z936,Z5094,Z936,Z936⟩,⟨Z2006,(R (R Z5812 u112 112) u124 124),Z2006,Z2006⟩,⟨(R u106 Z3011 106),(R (R Z6907 u18 18) u82 82),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R Z272 u22 22),Z4328,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1285,(R Z5192 u124 124),Z1285,Z1285⟩,⟨Z2364,Z6120,Z2364,Z2364⟩,⟨(R u63 Z3241 63),(R (R Z7175 u18 18) u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4516 u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1492,(R Z5548 u100 100),Z1492,Z1492⟩,⟨(R u113 Z2632 113),(R Z6450 u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3455,(R (R (R Z7272 u18 18) u40 40) u82 82),Z3455,Z3455⟩⟩,⟨⟨Z671,Z4753,Z671,Z671⟩,⟨Z1810,(R Z5708 u100 100),Z1810,Z1810⟩,⟨(R u63 Z2814 63),Z6738,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3682,(R Z7670 u40 40),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3998,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,(R Z5117 u100 100),Z1023,Z1023⟩,⟨(R Z2080 u112 112),(R (R Z5869 u112 112) u124 124),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨Z3093,Z6980,Z3093,Z3093⟩⟩,⟨⟨Z295,Z4376,Z295,Z295⟩,⟨Z1318,(R Z5450 u112 112),Z1318,Z1318⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R Z6172 u18 18) u82 82),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3262 127),(R (R (R Z7198 u18 18) u82 82) u110 110),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),(R Z4546 u124 124),(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨Z1519,(R (R Z5582 u112 112) u124 124),Z1519,Z1519⟩,⟨(R (R Z2694 u100 100) u124 124),(R Z6528 u94 94),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3536,(R Z7296 u94 94),Z3536,Z3536⟩⟩,⟨⟨(R Z719 u110 110),(R Z4809 u112 112),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1885,(R Z5730 u124 124),Z1885,Z1885⟩,⟨(R Z2880 u40 40),(R (R Z6762 u18 18) u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3735,(R (R Z7701 u94 94) u110 110),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4046,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1151 u24 24),(R Z5144 u112 112),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u106 Z2170 106),Z5992,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3162 127),(R (R Z7018 u40 40) u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4418,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1376,(R Z5503 u112 112),Z1376,Z1376⟩,⟨(R u113 Z2530 113),(R (R Z6200 u18 18) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R (R Z3316 u112 112) u124 124),(R (R (R Z7234 u18 18) u82 82) u110 110),(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4598 u107 107),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1630 u24 24),(R Z5621 u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2733 113),Z6608,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3602,(R Z7446 u40 40),Z3602,Z3602⟩⟩,⟨⟨(R u79 Z745 79),Z4838,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1931,(R Z5753 u100 100),Z1931,Z1931⟩,⟨(R u88 Z2904 88),(R (R Z6832 u40 40) u94 94),(R u88 Z2904 88),(R u88 Z2904 88)⟩,⟨Z3771,Z7740,Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3847,Z7795,(R u1 Z18 1)⟩,⟨(R u79 Z787 79),(R Z4894 u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1971 u110 110),(R (R Z5785 u100 100) u112 112),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2978,(R Z6868 u40 40),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z237 65),Z4178,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1236,(R Z5178 u107 107),Z1236,Z1236⟩,⟨(R Z2343 u110 110),(R Z6076 u40 40),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R Z3224 u110 110),(R (R Z7121 u40 40) u94 94),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u88 Z399 88),(R Z4474 u100 100),(R u88 Z399 88),(R u88 Z399 88)⟩,⟨(R u76 Z1426 76),(R Z5532 u100 100),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u113 Z2572 113),(R (R Z6231 u18 18) u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3392,(R (R (R Z7258 u18 18) u40 40) u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z622 15),(R Z4704 u124 124),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u106 Z1755 106),(R (R Z5670 u100 100) u124 124),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u86 Z2789 86),Z6712,(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3652,(R Z7648 u110 110),Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z35,Z3880,(R Z7849 u110 110),Z35⟩,⟨(R Z964 u84 84),Z5102,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2024,(R (R Z5824 u107 107) u112 112),Z2024,Z2024⟩,⟨(R u63 Z3023 63),(R (R (R Z6913 u18 18) u82 82) u110 110),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4348 u107 107),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1289,(R Z5421 u100 100),Z1289,Z1289⟩,⟨(R Z2371 u42 42),Z6136,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u127 Z3249 127),(R (R Z7180 u18 18) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4524,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1496 u94 94),(R Z5555 u112 112),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2636 113),(R Z6467 u40 40),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3464,(R (R (R Z7277 u18 18) u40 40) u82 82),Z3464,Z3464⟩⟩,⟨⟨Z687,Z4757,Z687,Z687⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5713 u100 100) u112 112),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u63 Z2826 63),(R (R Z6748 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3688,(R Z7682 u110 110),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4008,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u86 Z1053 86),Z5127,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2096,Z5882,Z2096,Z2096⟩,⟨(R Z3097 u44 44),(R Z6989 u94 94),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z308 15),Z4386,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5460 u112 112),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u49 Z2510 49),(R (R Z6182 u18 18) u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3266 63),(R (R Z7217 u18 18) u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4556 u100 100),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5586 u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R (R Z2698 u84 84) u100 100) u124 124),(R Z6543 u40 40),(R (R (R Z2698 u84 84) u100 100) u124 124),(R (R (R Z2698 u84 84) u100 100) u124 124)⟩,⟨Z3557,(R Z7321 u94 94),Z3557,Z3557⟩⟩,⟨⟨(R (R Z723 u94 94) u110 110),Z4815,(R (R Z723 u94 94) u110 110),(R (R Z723 u94 94) u110 110)⟩,⟨Z1896,(R Z5740 u107 107),Z1896,Z1896⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6786 u40 40),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3746,(R Z7709 u94 94),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z4134,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨(R u88 Z1158 88),(R Z5148 u100 100),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z6004 u40 40),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u127 Z3166 127),(R Z7032 u110 110),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z353,(R Z4430 u100 100),Z353,Z353⟩,⟨Z1389,(R Z5508 u124 124),Z1389,Z1389⟩,⟨(R u113 Z2534 113),(R (R (R Z6206 u18 18) u40 40) u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3320,(R (R (R Z7238 u18 18) u82 82) u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u76 Z599 76),Z4610,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R Z1655 u94 94),(R Z5647 u112 112),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2744 113),Z6628,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3614,(R Z7571 u40 40),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z749 79),Z4846,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1941,(R Z5758 u100 100),Z1941,Z1941⟩,⟨(R u49 Z2920 49),(R Z6841 u40 40),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3808,(R (R Z7750 u40 40) u110 110),Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,(R Z7801 u40 40),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4900 u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1975 u110 110),Z5791,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z2989 u42 42),Z6882,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z247,Z4186,Z247,Z247⟩,⟨Z1262,Z5184,Z1262,Z1262⟩,⟨Z2350,Z6096,Z2350,Z2350⟩,⟨(R (R Z3228 u94 94) u110 110),Z7134,(R (R Z3228 u94 94) u110 110),(R (R Z3228 u94 94) u110 110)⟩⟩,⟨⟨(R u1 Z415 1),Z4494,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1452,Z5537,Z1452,Z1452⟩,⟨Z2594,(R Z6279 u110 110),Z2594,Z2594⟩,⟨Z3397,(R (R Z7263 u18 18) u82 82),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4714 u112 112) u124 124),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1770,(R Z5678 u124 124),Z1770,Z1770⟩,⟨(R u86 Z2795 86),Z6721,(R u86 Z2795 86),(R u86 Z2795 86)⟩,⟨Z3660,(R Z7653 u40 40),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3885,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z969,Z5106,Z969,Z969⟩,⟨Z2029,(R (R Z5853 u107 107) u112 112),Z2029,Z2029⟩,⟨(R u63 Z3037 63),(R Z6921 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u86 Z285 86),Z4358,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1295,(R Z5429 u124 124),Z1295,Z1295⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6148,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3253 127),(R (R Z7185 u18 18) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z480 u12 12),Z4536,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1503,(R Z5562 u112 112),Z1503,Z1503⟩,⟨(R u20 Z2654 20),Z6487,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3512,(R (R Z7282 u18 18) u82 82),Z3512,Z3512⟩⟩,⟨⟨Z691,Z4763,Z691,Z691⟩,⟨Z1828,Z5717,Z1828,Z1828⟩,⟨(R u127 Z2841 127),(R (R (R Z6753 u18 18) u82 82) u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3703,Z7687,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4026 u107 107),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z5135,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z2108 u42 42),Z5960,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3127 63),(R Z6994 u40 40),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z318 15),Z4402,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5470 u100 100),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u49 Z2518 49),(R (R (R Z6190 u18 18) u82 82) u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3270 63),(R (R Z7224 u18 18) u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z4575 u100 100) u112 112),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5600,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2707 49),Z6572,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3572,Z7330,Z3572,Z3572⟩⟩,⟨⟨(R u15 Z730 15),Z4821,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1918,(R Z5745 u124 124),Z1918,Z1918⟩,⟨(R u88 Z2892 88),Z6819,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3759,(R (R Z7716 u40 40) u94 94),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4142,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1181,(R Z5154 u100 100),Z1181,Z1181⟩,⟨(R Z2210 u44 44),Z6019,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3186,(R (R (R Z7042 u18 18) u82 82) u94 94),Z3186,Z3186⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4450,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1394,Z5512,Z1394,Z1394⟩,⟨(R u113 Z2538 113),(R (R Z6211 u18 18) u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3325,(R (R (R Z7242 u18 18) u82 82) u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R Z4634 u112 112),(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5653 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2764,(R (R Z6640 u40 40) u110 110),Z2764,Z2764⟩,⟨Z3618,(R Z7616 u40 40),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z753 79),Z4850,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1946 u40 40),(R (R Z5764 u100 100) u112 112),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u49 Z2932 49),Z6848,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3816,(R Z7763 u110 110),Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3864,Z7815,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5089,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1999 u40 40),(R Z5807 u112 112),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u106 Z3001 106),Z6898,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R Z268 u22 22),Z4318,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1268,(R (R Z5188 u112 112) u124 124),Z1268,Z1268⟩,⟨Z2357,(R (R Z6104 u18 18) u82 82),Z2357,Z2357⟩,⟨(R u63 Z3234 63),(R Z7155 u40 40),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4506 u124 124),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1470,Z5541,Z1470,Z1470⟩,⟨(R u113 Z2621 113),Z6348,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3417,(R (R (R Z7268 u18 18) u82 82) u110 110),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z658 79),(R Z4724 u124 124),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1787,(R Z5704 u112 112),Z1787,Z1787⟩,⟨Z2800,Z6728,Z2800,Z2800⟩,⟨Z3668,(R Z7663 u110 110),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3980,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z990 20),Z5112,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2072,(R Z5865 u112 112),Z2072,Z2072⟩,⟨Z3073,Z6973,Z3073,Z3073⟩⟩,⟨⟨(R u86 Z290 86),Z4366,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1304,Z5443,Z1304,Z1304⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6163,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3257 127),(R (R (R Z7191 u18 18) u82 82) u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4540 u112 112),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1510,(R Z5577 u112 112),Z1510,Z1510⟩,⟨(R u20 Z2665 20),(R (R Z6508 u40 40) u94 94),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3521,(R (R Z7290 u18 18) u82 82),Z3521,Z3521⟩⟩,⟨⟨Z695,Z4767,Z695,Z695⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z5723 u124 124),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u127 Z2850 127),(R (R (R Z6757 u18 18) u40 40) u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3719,(R (R Z7693 u94 94) u110 110),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4034 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1129,Z5139,Z1129,Z1129⟩,⟨(R Z2135 u107 107),(R (R Z5964 u18 18) u82 82),(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R u127 Z3151 127),Z7006,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4410,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1364,(R Z5479 u124 124),Z1364,Z1364⟩,⟨(R u113 Z2526 113),(R (R Z6195 u18 18) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3274 63),(R (R Z7229 u18 18) u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4580 u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1606,(R Z5608 u100 100),Z1606,Z1606⟩,⟨Z2724,Z6596,Z2724,Z2724⟩,⟨Z3589,(R Z7392 u110 110),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z741 15),Z4825,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1923,(R Z5749 u112 112),Z1923,Z1923⟩,⟨Z2899,Z6826,Z2899,Z2899⟩,⟨Z3763,Z7733,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4152 u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 Z1217 88),Z5160,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2300,(R (R Z6034 u18 18) u82 82),Z2300,Z2300⟩,⟨Z3197,(R (R (R Z7046 u18 18) u40 40) u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u88 Z382 88),Z4458,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1401,Z5521,Z1401,Z1401⟩,⟨(R u49 Z2543 49),(R (R (R Z6220 u18 18) u82 82) u110 110),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3341,(R (R (R Z7247 u18 18) u82 82) u94 94),Z3341,Z3341⟩⟩,⟨⟨(R u76 Z608 76),(R Z4674 u107 107),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5659 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2776 u22 22),(R Z6652 u40 40),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3633,(R (R Z7636 u40 40) u94 94),Z3633,Z3633⟩⟩,⟨⟨(R u15 Z760 15),Z4858,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1954,(R (R (R Z5775 u100 100) u107 107) u112 112),Z1954,Z1954⟩,⟨(R u113 Z2952 113),Z6854,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3827,Z7773,Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3832,(R Z7791 u110 110),(R u1 Z9 1)⟩,⟨(R u15 Z768 15),Z4871,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1963,(R Z5782 u100 100),Z1963,Z1963⟩,⟨Z2965,(R (R Z6865 u40 40) u110 110),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z227 65),Z4170,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1228 88),(R Z5166 u107 107),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2340,Z6071,Z2340,Z2340⟩,⟨Z3203,(R (R Z7052 u18 18) u82 82),Z3203,Z3203⟩⟩,⟨⟨Z392,Z4468,Z392,Z392⟩,⟨(R u20 Z1412 20),Z5529,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u113 Z2568 113),(R (R Z6227 u18 18) u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3376,(R (R Z7254 u18 18) u82 82),Z3376,Z3376⟩⟩,⟨⟨Z618,(R Z4692 u107 107),Z618,Z618⟩,⟨Z1735,(R Z5664 u100 100),Z1735,Z1735⟩,⟨(R u86 Z2783 86),(R Z6691 u110 110),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3642,Z7643,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,(R Z7830 u40 40),(R u65 Z31 65)⟩,⟨Z960,(R Z5098 u112 112),Z960,Z960⟩,⟨Z2007,(R Z5813 u112 112),Z2007,Z2007⟩,⟨(R Z3013 u124 124),(R (R Z6909 u18 18) u82 82),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R Z273 u22 22),(R Z4330 u100 100),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1286,Z5418,Z1286,Z1286⟩,⟨Z2368,Z6123,Z2368,Z2368⟩,⟨(R u63 Z3244 63),(R (R Z7176 u18 18) u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4518,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1493,(R (R Z5549 u100 100) u124 124),Z1493,Z1493⟩,⟨(R u113 Z2633 113),Z6459,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3456,(R (R (R (R Z7274 u18 18) u40 40) u82 82) u110 110),Z3456,Z3456⟩⟩,⟨⟨Z682,Z4754,Z682,Z682⟩,⟨(R (R Z1812 u100 100) u107 107),(R Z5709 u100 100),(R (R Z1812 u100 100) u107 107),(R (R Z1812 u100 100) u107 107)⟩,⟨(R u63 Z2815 63),Z6739,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3683,(R Z7671 u40 40),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4002,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R Z1046 u22 22),(R Z5123 u112 112),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z5870 u112 112),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R Z3094 u44 44),(R Z6982 u94 94),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z300,Z4378,Z300,Z300⟩,⟨Z1324,(R Z5454 u100 100),Z1324,Z1324⟩,⟨(R Z2477 u44 44),(R (R Z6174 u18 18) u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3263 127),(R (R Z7199 u18 18) u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4548 u124 124),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R Z1521 u22 22),(R Z5583 u112 112),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R (R Z2695 u84 84) u124 124),(R Z6532 u94 94),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3542,Z7297,Z3542,Z3542⟩⟩,⟨⟨(R (R Z720 u94 94) u110 110),(R Z4811 u124 124),(R (R Z720 u94 94) u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨Z1892,Z5731,Z1892,Z1892⟩,⟨(R Z2881 u24 24),(R (R Z6763 u18 18) u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3739,(R Z7702 u94 94),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z139,Z4048,Z139,Z139⟩,⟨(R Z1153 u24 24),Z5145,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2171 106),Z5994,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3163 127),(R Z7019 u40 40),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4420,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1381,(R (R Z5504 u112 112) u124 124),Z1381,Z1381⟩,⟨(R u113 Z2531 113),(R (R Z6202 u18 18) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3317,(R (R Z7235 u18 18) u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z555 79),Z4602,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1631 u24 24),(R Z5623 u124 124),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2738 113),(R Z6614 u110 110),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3603,(R Z7449 u110 110),Z3603,Z3603⟩⟩,⟨⟨(R u79 Z746 79),(R Z4839 u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1932,(R (R Z5755 u100 100) u107 107),Z1932,Z1932⟩,⟨(R u88 Z2905 88),(R (R Z6835 u94 94) u110 110),(R u88 Z2905 88),(R u88 Z2905 88)⟩,⟨Z3773,(R Z7741 u40 40),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3848,(R Z7797 u40 40),(R u65 Z19 65)⟩,⟨(R u79 (R u76 Z789 76) 79),Z4897,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1972 u110 110),(R (R Z5786 u100 100) u124 124),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2980,(R Z6870 u110 110),Z2980,Z2980⟩⟩,⟨⟨(R u65 Z238 65),Z4180,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1254,(R (R Z5179 u107 107) u112 112),Z1254,Z1254⟩,⟨(R Z2344 u110 110),Z6079,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R Z3225 u94 94),(R Z7125 u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z401,(R Z4476 u100 100),Z401,Z401⟩,⟨(R u76 Z1432 76),Z5533,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u113 Z2573 113),(R (R Z6232 u18 18) u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3393,(R (R Z7259 u18 18) u82 82),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z634 15),Z4706,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u106 Z1756 106),(R Z5671 u100 100),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u86 Z2792 86),Z6713,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3654,Z7649,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3881,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z965 u84 84),Z5103,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2025,Z5831,Z2025,Z2025⟩,⟨(R u63 Z3024 63),(R (R Z6914 u18 18) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z282,Z4350,Z282,Z282⟩,⟨Z1291,Z5422,Z1291,Z1291⟩,⟨(R Z2373 u42 42),Z6140,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u127 Z3250 127),(R (R (R Z7181 u18 18) u40 40) u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z455,(R Z4530 u107 107),Z455,Z455⟩,⟨(R Z1497 u94 94),Z5556,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2645,Z6471,Z2645,Z2645⟩,⟨Z3465,(R (R (R Z7279 u18 18) u82 82) u110 110),Z3465,Z3465⟩⟩,⟨⟨Z688,(R Z4758 u100 100),Z688,Z688⟩,⟨(R Z1817 u107 107),(R Z5714 u100 100),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u127 Z2834 127),(R (R Z6749 u18 18) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3697,(R Z7683 u110 110),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4012 u100 100),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u86 Z1057 86),(R Z5128 u100 100),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2104 u42 42),Z5922,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3124,(R Z6990 u94 94),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z309 15),Z4388,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1337 u94 94),Z5461,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u49 Z2511 49),(R (R Z6184 u18 18) u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3267 63),(R (R Z7218 u18 18) u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),(R (R Z4568 u100 100) u107 107),(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5588 u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R (R Z2699 u84 84) u100 100) u124 124),(R Z6544 u40 40),(R (R (R Z2699 u84 84) u100 100) u124 124),(R (R (R Z2699 u84 84) u100 100) u124 124)⟩,⟨Z3560,Z7322,Z3560,Z3560⟩⟩,⟨⟨(R u15 Z727 15),(R Z4816 u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1899,(R (R Z5741 u107 107) u124 124),Z1899,Z1899⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6789 u110 110),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3747,(R Z7710 u94 94),Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4136,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u88 Z1159 88),(R (R Z5151 u100 100) u107 107),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6008,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3175,(R (R Z7037 u18 18) u82 82),Z3175,Z3175⟩⟩,⟨⟨Z354,(R Z4432 u100 100),Z354,Z354⟩,⟨Z1390,Z5509,Z1390,Z1390⟩,⟨(R u113 Z2535 113),(R (R (R Z6207 u18 18) u40 40) u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3321,(R (R (R Z7239 u18 18) u82 82) u94 94),Z3321,Z3321⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R Z4614 u124 124),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1659,(R (R Z5648 u112 112) u124 124),Z1659,Z1659⟩,⟨(R u113 Z2745 113),(R Z6631 u40 40),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3615,(R (R Z7581 u40 40) u94 94),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z750 79),(R Z4847 u124 124),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1942,(R (R Z5759 u100 100) u124 124),Z1942,Z1942⟩,⟨(R u49 Z2921 49),(R Z6844 u110 110),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3810,(R Z7751 u40 40),Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R Z7802 u40 40),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4901 u124 124),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1976 u110 110),(R Z5792 u112 112),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R Z2990 u42 42),(R (R Z6884 u18 18) u82 82),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z249,Z4188,Z249,Z249⟩,⟨Z1264,(R Z5185 u124 124),Z1264,Z1264⟩,⟨Z2351,Z6100,Z2351,Z2351⟩,⟨(R (R Z3229 u94 94) u110 110),Z7142,(R (R Z3229 u94 94) u110 110),(R (R Z3229 u94 94) u110 110)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4498 u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1456,(R Z5538 u112 112),Z1456,Z1456⟩,⟨(R u49 Z2597 49),Z6283,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3399,(R (R Z7264 u18 18) u82 82),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4716 u112 112) u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1783,Z5679,Z1783,Z1783⟩,⟨(R u86 Z2797 86),Z6722,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3661,(R Z7656 u110 110),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3886,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z978 20),(R Z5109 u107 107),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2059,(R Z5856 u107 107),Z2059,Z2059⟩,⟨(R u127 Z3057 127),(R Z6935 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u86 Z287 86),Z4360,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1298,Z5430,Z1298,Z1298⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6155 u110 110),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3254 127),(R (R Z7186 u18 18) u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R Z4537 u112 112),(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1504,(R Z5564 u124 124),Z1504,Z1504⟩,⟨Z2659,(R Z6500 u94 94),Z2659,Z2659⟩,⟨Z3514,(R (R (R Z7287 u18 18) u82 82) u110 110),Z3514,Z3514⟩⟩,⟨⟨Z692,(R Z4764 u112 112),Z692,Z692⟩,⟨Z1834,Z5720,Z1834,Z1834⟩,⟨(R u127 Z2846 127),(R (R Z6754 u18 18) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3704,(R Z7688 u94 94),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4028 u107 107),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z5136 u124 124),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u106 Z2115 106),(R (R Z5961 u18 18) u82 82),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3128 63),(R Z6997 u110 110),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4404,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1341,(R (R Z5471 u100 100) u124 124),Z1341,Z1341⟩,⟨(R u49 Z2520 49),(R (R (R Z6191 u18 18) u82 82) u94 94),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3271 63),(R (R Z7226 u18 18) u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z512,(R (R Z4576 u100 100) u112 112),Z512,Z512⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5604 u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2712 49),(R Z6576 u40 40),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3575,Z7340,Z3575,Z3575⟩⟩,⟨⟨(R u15 Z732 15),(R Z4822 u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1919,Z5746,Z1919,Z1919⟩,⟨(R u88 Z2895 88),Z6820,(R u88 Z2895 88),(R u88 Z2895 88)⟩,⟨Z3760,(R (R Z7717 u40 40) u94 94),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4146,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5155 u100 100) u124 124),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R Z2212 u44 44),Z6024,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3194,(R (R Z7043 u18 18) u82 82),Z3194,Z3194⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4452,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1395,(R Z5517 u112 112),Z1395,Z1395⟩,⟨(R u113 Z2540 113),(R (R Z6212 u18 18) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3326,(R (R (R (R Z7244 u18 18) u82 82) u94 94) u110 110),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z605 76),(R Z4636 u112 112),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5654,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2767,(R Z6643 u40 40),Z2767,Z2767⟩,⟨Z3619,(R Z7617 u40 40),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z754 79),(R Z4855 u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1948 u40 40),(R Z5765 u100 100),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2940 113),(R Z6849 u40 40),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3817,(R Z7764 u110 110),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3866,(R Z7820 u40 40),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5091,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2001 u40 40),(R Z5809 u124 124),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u106 Z3008 106),(R (R Z6901 u18 18) u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z269,Z4320,Z269,Z269⟩,⟨Z1273,(R Z5189 u112 112),Z1273,Z1273⟩,⟨Z2358,Z6107,Z2358,Z2358⟩,⟨(R u63 Z3235 63),(R Z7156 u40 40),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4508 u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1471,(R Z5542 u100 100),Z1471,Z1471⟩,⟨(R u113 Z2622 113),(R Z6408 u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3418,(R (R Z7269 u18 18) u82 82),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z659 79),Z4726,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1788,(R Z5705 u124 124),Z1788,Z1788⟩,⟨Z2806,(R (R Z6731 u18 18) u82 82),Z2806,Z2806⟩,⟨Z3670,Z7664,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3990,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u20 (R Z993 u18 18) 20) u24 24),(R Z5113 u124 124),(R (R u20 (R Z993 u18 18) 20) u24 24),(R (R u20 (R Z993 u18 18) 20) u24 24)⟩,⟨(R (R Z2077 u100 100) u112 112),(R Z5866 u124 124),(R (R Z2077 u100 100) u112 112),(R (R Z2077 u100 100) u112 112)⟩,⟨Z3082,(R Z6975 u40 40),Z3082,Z3082⟩⟩,⟨⟨Z291,Z4368,Z291,Z291⟩,⟨Z1307,(R Z5444 u100 100),Z1307,Z1307⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6164,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3258 127),(R (R Z7194 u18 18) u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z4542,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨Z1512,(R Z5579 u124 124),Z1512,Z1512⟩,⟨(R u20 Z2666 20),(R (R Z6518 u94 94) u110 110),(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3522,(R (R Z7291 u18 18) u82 82),Z3522,Z3522⟩⟩,⟨⟨Z702,Z4799,Z702,Z702⟩,⟨Z1871,Z5724,Z1871,Z1871⟩,⟨(R u127 Z2852 127),(R (R Z6758 u18 18) u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3722,(R Z7694 u94 94),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4036 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1141,Z5140,Z1141,Z1141⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5967,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u127 Z3152 127),(R Z7009 u40 40),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4412,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1366,(R Z5484 u112 112),Z1366,Z1366⟩,⟨(R u113 Z2527 113),(R (R Z6196 u18 18) u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3292 127),(R (R Z7230 u18 18) u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4584 u100 100) u124 124),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1622,(R (R Z5613 u100 100) u112 112),Z1622,Z1622⟩,⟨(R u113 Z2727 113),Z6600,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3591,Z7431,Z3591,Z3591⟩⟩,⟨⟨(R u79 Z742 79),Z4827,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1924,(R Z5750 u124 124),Z1924,Z1924⟩,⟨(R u88 Z2900 88),Z6827,(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3764,(R Z7734 u40 40),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4154,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 Z1218 88),(R Z5161 u112 112),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2303,(R (R Z6035 u18 18) u82 82),Z2303,Z2303⟩,⟨Z3198,(R (R Z7047 u18 18) u82 82),Z3198,Z3198⟩⟩,⟨⟨(R u88 Z385 88),Z4460,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u20 Z1403 20),(R Z5522 u100 100),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u49 Z2544 49),(R (R Z6222 u18 18) u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3342,(R (R Z7248 u18 18) u82 82),Z3342,Z3342⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R Z4676 u107 107),(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5660,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2777 u22 22),(R Z6659 u110 110),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3635,(R (R Z7639 u94 94) u110 110),Z3635,Z3635⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4864 u100 100) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1956,(R (R Z5776 u100 100) u107 107),Z1956,Z1956⟩,⟨(R u113 Z2953 113),Z6855,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3828,(R (R Z7778 u40 40) u110 110),Z3828,Z3828⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29869 ok29869)
