import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s35149 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522875) (lf 1062952873400696880) (lf 57349)) (node (lf 221207) (lf 1135026965952036954) (lf 221207) (lf 221207)) (node (lf 98530627489893313900199942) (lf 131953878499386) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13429788193594314408036) (lf 7453151213295266594824) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 40134926016521) (lf 3260771) (lf 7674737350748855124028) (lf 40134926016521)) (node (lf 8486322021408760414342) (lf 8265069165716397735952) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12396644407632502259728) (lf 747672311309844488) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1675407239156768882) (lf 7453376393276635529224) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 13892706439) (lf 1080971122617221136) (lf 13892706439) (lf 13892706439)) (node (lf 7583703081) (lf 981902372551442456) (lf 7583703081) (lf 7583703081)) (node (lf 138003542139091) (lf 108864469516324) (lf 138003542139091) (lf 138003542139091)) (node (lf 141304224653501) (lf 1098959680723877908) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 5838921751) (lf 837769597188259894) (lf 5838921751) (lf 5838921751)) (node (lf 33539064487979) (lf 117659019165736) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990885) (lf 909832140437930040) (lf 1990885) (lf 1990885)) (node (lf 3260685) (lf 1062960569982205988) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597575) (lf 3211591) (lf 945870276460675120) (lf 1597575)) (node (lf 1564815) (lf 1080943082922508304) (lf 1564815) (lf 1564815)) (node (lf 12101424440460528091144) (lf 113257751363656) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7449731119) (lf 1062924286098178056) (lf 7449731119) (lf 7449731119))) (node (node (lf 1006739467) (lf 3228021) (lf 1006739467) (lf 1006739467)) (node (lf 101716168335497) (lf 837755296490422296) (lf 101716168335497) (lf 101716168335497)) (node (lf 14698602707) (lf 1062954524547579912) (lf 14698602707) (lf 14698602707)) (node (lf 7986896951) (lf 7748299120674179547148) (lf 7986896951) (lf 7986896951))) (node (node (lf 79724190736521) (lf 1597464) (lf 79724190736521) (lf 79724190736521)) (node (lf 8929061901273685835922) (lf 6862972507520915324956) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725987057693) (lf 860288695038050342) (lf 68725987057693) (lf 68725987057693)) (node (lf 974943) (lf 9002920916466635718676) (lf 974943) (lf 974943))) (node (node (lf 3959660571) (lf 12482723875) (lf 3959660571) (lf 3959660571)) (node (lf 9224227824150619963546) (lf 8264979110216524578862) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7315693637) (lf 909834883244310596) (lf 7315693637) (lf 7315693637)) (node (lf 3391773) (lf 1098969576328527910) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630683653) (lf 3490127) (lf 7748515314347014651954) (lf 4630683653)) (node (lf 123156108116112) (lf 6715398548333900709904) (lf 123156108116112) (lf 123156108116112)) (node (lf 1695823) (lf 123159932829786) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323242064) (lf 891787497708060680) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 13624500363) (lf 3441021) (lf 13624500363) (lf 13624500363)) (node (lf 15771984011) (lf 837765192095219736) (lf 15771984011) (lf 15771984011)) (node (lf 14832787605) (lf 990868890211549196) (lf 14832787605) (lf 14832787605)) (node (lf 2056315) (lf 990868890009862156) (lf 2056315) (lf 2056315))) (node (node (lf 3422724115) (lf 13087506460) (lf 3422724115) (lf 3422724115)) (node (lf 1499191) (lf 837755300651417628) (lf 1499191) (lf 1499191)) (node (lf 794719) (lf 882810541734133802) (lf 794719) (lf 794719)) (node (lf 8658067577) (lf 103358119936036) (lf 8658067577) (lf 8658067577))) (node (node (lf 15944730714125) (lf 13087211592) (lf 15944730714125) (lf 15944730714125)) (node (lf 16980091037) (lf 9298086850338686091310) (lf 16980091037) (lf 16980091037)) (node (lf 1892519) (lf 1098987168514957382) (lf 1892519) (lf 1892519)) (node (lf 3162407) (lf 882798990016774186) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4765048839) (lf 3490139) (lf 8707746009480191049784) (lf 4765048839)) (node (lf 56628540203047) (lf 102264245534736) (lf 56628540203047) (lf 56628540203047)) (node (lf 8191291231262545068174) (lf 1080987063925211232) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7852679219) (lf 7674674271766769500168) (lf 7852679219) (lf 7852679219))) (node (node (lf 702640716170477700) (lf 878297594512916496) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 61026184060967) (lf 1135007169977434136) (lf 61026184060967) (lf 61026184060967)) (node (lf 12617996332616565440534) (lf 945837291984273428) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 70926889558125) (lf 747678904554389524) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 15944596496389) (lf 837761900606865448) (lf 15944596496389) (lf 15944596496389)) (node (lf 9076653869361651925158) (lf 1134992876326813724) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17248821469) (lf 115455096930352) (lf 17248821469) (lf 17248821469)) (node (lf 3219847) (lf 990893079265738788) (lf 3219847) (lf 3219847))) (node (node (lf 88521223348365) (lf 16912449571) (lf 88521223348365) (lf 88521223348365)) (node (lf 1630403) (lf 117659958689846) (lf 1630403) (lf 1630403)) (node (lf 8255283307) (lf 630578717038575624) (lf 8255283307) (lf 8255283307)) (node (lf 3178801) (lf 990889780730806320) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 90119) (lf 3440961) (lf 936856480001851440) (lf 90119)) (node (lf 778255) (lf 1135039058432458864) (lf 778255) (lf 778255)) (node (lf 127008023109831) (lf 8855446063959214129210) (lf 127008023109831) (lf 127008023109831)) (node (lf 1639378441600868452) (lf 9002677715489687502856) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 79791760605869319544422404) (lf 3178861) (lf 8117477227315245695044) (lf 79791760605869319544422404)) (node (lf 31338833174565) (lf 963849493148254224) (lf 31338833174565) (lf 31338833174565)) (node (lf 132505178595473) (lf 801715506838388744) (lf 132505178595473) (lf 132505178595473)) (node (lf 16980549875) (lf 8117477194329896861704) (lf 16980549875) (lf 16980549875))) (node (node (lf 26939175854089) (lf 89620666875928) (lf 26939175854089) (lf 26939175854089)) (node (lf 1466419) (lf 1135026961187029016) (lf 1466419) (lf 1466419)) (node (lf 138003407855819) (lf 114362027737124) (lf 138003407855819) (lf 138003407855819)) (node (lf 139104127525053) (lf 9002839851673342902292) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14429642887) (lf 13087719478) (lf 14429642887) (lf 14429642887)) (node (lf 11585104750433446281242) (lf 138549740404776) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1990887) (lf 990893079467360312) (lf 1990887) (lf 1990887)) (node (lf 3490065) (lf 1099008059235991588) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1335443) (lf 3342663) (lf 990907372917112880) (lf 1335443)) (node (lf 2214830097) (lf 6862891436130552741904) (lf 2214830097) (lf 2214830097)) (node (lf 12175328519692063694914) (lf 119854821228616) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175194287) (lf 7231871349203642138632) (lf 16175194287) (lf 16175194287))) (node (node (lf 2885804043) (lf 3252619) (lf 2885804043) (lf 2885804043)) (node (lf 101166412513416) (lf 1080949679992307736) (lf 101166412513416) (lf 101166412513416)) (node (lf 14698569875) (lf 666609717040283660) (lf 14698569875) (lf 14698569875)) (node (lf 16577880279) (lf 76969035464716) (lf 16577880279) (lf 16577880279))) (node (node (lf 114908697043081) (lf 123158389325848) (lf 114908697043081) (lf 114908697043081)) (node (lf 12685041813) (lf 8855220867485170778140) (lf 12685041813) (lf 12685041813)) (node (lf 15101305051) (lf 936839988334166054) (lf 15101305051) (lf 15101305051)) (node (lf 2105591) (lf 9002956945263654748180) (lf 2105591) (lf 2105591))) (node (node (lf 6107389979) (lf 1008913531397734458) (lf 6107389979) (lf 6107389979)) (node (lf 8389107771) (lf 11677532206) (lf 8389107771) (lf 8389107771)) (node (lf 6778560549) (lf 945863680263340100) (lf 6778560549) (lf 6778560549)) (node (lf 3359007) (lf 7305739406784581795878) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221568645) (lf 3244369) (lf 8117504239017405317170) (lf 13221568645)) (node (lf 417827) (lf 7895990169053459496976) (lf 417827) (lf 417827)) (node (lf 43435743043599) (lf 131956428636256) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194349) (lf 990866690986606600) (lf 16175194349) (lf 16175194349))) (node (node (lf 9887580933094851559428) (lf 3383707) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 15906201741) (lf 963865983540641816) (lf 15906201741) (lf 15906201741)) (node (lf 1810581) (lf 105013292859412) (lf 1810581) (lf 1810581)) (node (lf 16980599027) (lf 7231952416195958210572) (lf 16980599027) (lf 16980599027))) (node (node (lf 5570453523) (lf 963877533110681628) (lf 5570453523) (lf 5570453523)) (node (lf 11437233557518980268054) (lf 113260167282716) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 1843423) (lf 1098971775352168490) (lf 1843423) (lf 1843423)) (node (lf 8658034801) (lf 114354578391076) (lf 8658034801) (lf 8658034801))) (node (node (lf 33537050976269) (lf 13826023502) (lf 33537050976269) (lf 33537050976269)) (node (lf 4094107697) (lf 1008901982096457774) (lf 4094107697) (lf 4094107697)) (node (lf 16577781927) (lf 945870277333106768) (lf 16577781927) (lf 16577781927)) (node (lf 3326247) (lf 7231925411090868355114) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208302727) (lf 3293533) (lf 9002902921859335503928) (lf 11208302727)) (node (lf 88859811120685952419553314) (lf 8855274904083629555728) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1712209) (lf 12818571300) (lf 1712209) (lf 1712209)) (node (lf 16846332147) (lf 9002839845076273135624) (lf 16846332147) (lf 16846332147))) (node (node (lf 5301739535) (lf 878304191582781456) (lf 5301739535) (lf 5301739535)) (node (lf 96218744414351) (lf 1135009369000722456) (lf 96218744414351) (lf 96218744414351)) (node (lf 16577650899) (lf 1098959680724262932) (lf 16577650899) (lf 16577650899)) (node (lf 68726792364093) (lf 936830091722522644) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1243008891927830532) (lf 1134999476013858856) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 1515577) (lf 95668786282536) (lf 1515577) (lf 1515577)) (node (lf 17248821409) (lf 134153237332016) (lf 17248821409) (lf 17248821409)) (node (lf 3293443) (lf 909830483788398628) (lf 3293443) (lf 3293443))) (node (node (lf 103914386137229) (lf 963883580894396494) (lf 103914386137229) (lf 103914386137229)) (node (lf 1459221259681833026) (lf 12214796342) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 109412288176133265261412394) (lf 7231754255613330292744) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3162419) (lf 891813885987192880) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 1098986069003108400) (lf 1106053)) (node (lf 1319055) (lf 783705503086870544) (lf 1319055) (lf 1319055)) (node (lf 963883583311200390) (lf 1135009369001230394) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175177957) (lf 801715503818375176) (lf 16175177957) (lf 16175177957))) (node (node (lf 92918464454789) (lf 3285391) (lf 8707809066472044118084) (lf 92918464454789)) (node (lf 31338833174537) (lf 1008885489422041104) (lf 31338833174537) (lf 31338833174537)) (node (lf 131955422773392) (lf 882780300131205128) (lf 131955422773392) (lf 131955422773392)) (node (lf 16980549861) (lf 8117513223126915891208) (lf 16980549861) (lf 16980549861))) (node (node (lf 44533509398541) (lf 107214061027352) (lf 44533509398541) (lf 44533509398541)) (node (lf 12550856883) (lf 131949449314328) (lf 12550856883) (lf 12550856883)) (node (lf 8191345281055680184474) (lf 120959097602084) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445872513899808129212) (lf 8117414150532183326740) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 18143619751945) (lf 981884785264377910) (lf 18143619751945) (lf 18143619751945)) (node (lf 138001394393259) (lf 100067235512366) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925315) (lf 882810542942093372) (lf 1925315) (lf 1925315)) (node (lf 3277077) (lf 7453250308979743342630) (lf 3277077) (lf 3277077)))) (node (node (node (lf 872488965) (lf 3162443) (lf 1098999263142838320) (lf 872488965)) (node (lf 270361) (lf 702640714760290320) (lf 270361) (lf 270361)) (node (lf 99740291233317385788735498) (lf 131955220676686) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911023) (lf 7231889363602151653384) (lf 16040911023) (lf 16040911023))) (node (node (lf 9597722763) (lf 3449251) (lf 9597722763) (lf 9597722763)) (node (lf 10994736881380318601250) (lf 819747494782369816) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 133605092909203) (lf 76972189679628) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577650871) (lf 945832893064970252) (lf 16577650871) (lf 16577650871))) (node (node (lf 7674566190327676371080) (lf 756694358065217564) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16443220153) (lf 100066027552796) (lf 16443220153) (lf 16443220153)) (node (lf 14832853149) (lf 990883183862710310) (lf 14832853149) (lf 14832853149)) (node (lf 2056431) (lf 828753594659684388) (lf 2056431) (lf 2056431))) (node (node (lf 14698127515) (lf 1135009371618508858) (lf 14698127515) (lf 14698127515)) (node (lf 12685107357) (lf 119858445107246) (lf 12685107357) (lf 12685107357)) (node (lf 16443613413) (lf 1062957271447494724) (lf 16443613413) (lf 16443613413)) (node (lf 3490079) (lf 8707745999584586399782) (lf 3490079) (lf 3490079)))) (node (node (node (lf 882786900221427845) (lf 3195219) (lf 9003074055346641010738) (lf 882786900221427845)) (node (lf 1315073083908046852) (lf 9297942718657935556624) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 131405666967755) (lf 138554572243056) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175177937) (lf 7231925392399170682888) (lf 16175177937) (lf 16175177937))) (node (node (lf 1206980094371930116) (lf 3539327) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 15839084684) (lf 1135002771930857496) (lf 15839084684) (lf 15839084684)) (node (lf 16443482309) (lf 105013292957716) (lf 16443482309) (lf 16443482309)) (node (lf 16846315739) (lf 7748515293456293724172) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161191059) (lf 1008913529384468508) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957927) (lf 131951865233436) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843297) (lf 107764957872176) (lf 1843297) (lf 1843297)) (node (lf 1056881) (lf 134148203610148) (lf 1056881) (lf 1056881))) (node (node (lf 85835946946058649289785356) (lf 14631329882) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1441222253529727008) (lf 1135002771931463726) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 16108011748) (lf 990907373118521426) (lf 16108011748) (lf 16108011748)) (node (lf 3162411) (lf 7231970447087142141994) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208417415) (lf 3408225) (lf 8707809059874974351416) (lf 11208417415)) (node (lf 96218610196615) (lf 1134986279256653840) (lf 96218610196615) (lf 96218610196615)) (node (lf 62128917192783) (lf 134153237332063) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577880243) (lf 7674692286165279014920) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301985295) (lf 13087408144) (lf 5301985295) (lf 5301985295)) (node (lf 1071961176664260750) (lf 14362001432) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9076798001593970114710) (lf 12818186276) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792886373586534460) (lf 9002758786880050085908) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10537312389) (lf 11678277678) (lf 10537312389) (lf 10537312389)) (node (lf 66524279136281) (lf 8264961092519480180776) (lf 66524279136281) (lf 66524279136281)) (node (lf 942181) (lf 891810589130145842) (lf 942181) (lf 942181)) (node (lf 3408135) (lf 1062952873400696868) (lf 3408135) (lf 3408135))) (node (node (lf 8117288054694580748428) (lf 113260637388878) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1459221259480481796) (lf 1008906380142968886) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15906726059) (lf 9002641686692668473352) (lf 15906726059) (lf 15906726059)) (node (lf 3309875) (lf 990893079265738800) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1597573) (lf 3260741) (lf 1062958370958917680) (lf 1597573)) (node (lf 1564827) (lf 927820693310210064) (lf 1564827) (lf 1564827)) (node (lf 40136939708425) (lf 15033172040) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 891787497707962376) (lf 1957999) (lf 1957999))) (node (node (lf 92368171745412) (lf 3482023) (lf 8117504252211544850506) (lf 92368171745412)) (node (lf 31339370061833) (lf 1134986279257047056) (lf 31339370061833) (lf 31339370061833)) (node (lf 12470404365078690807826) (lf 945860934235734024) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8121147507) (lf 666609713080860684) (lf 8121147507) (lf 8121147507))) (node (node (lf 82209907429028706310520840) (lf 10939334680) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 16308986035) (lf 92369446043676) (lf 16308986035) (lf 16308986035)) (node (lf 1810525) (lf 134153237332004) (lf 1810525) (lf 1810525)) (node (lf 1056863) (lf 8117450179329202356244) (lf 1056863) (lf 1056863))) (node (node (lf 10330428900450345598996) (lf 100066497855542) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 138001260044443) (lf 819750797746552878) (lf 138001260044443) (lf 138001260044443)) (node (lf 1597603) (lf 1098983325056270396) (lf 1597603) (lf 1597603)) (node (lf 3408153) (lf 882796790993518630) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1409392645) (lf 3293515) (lf 9002839868166017318962) (lf 1409392645)) (node (lf 794657) (lf 92368640737296) (lf 794657) (lf 794657)) (node (lf 981897982089117834) (lf 123159664394326) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129856946257) (lf 9002776794681489833992) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11476787339) (lf 3219847) (lf 11476787339) (lf 11476787339)) (node (lf 11745452171) (lf 981877083783626776) (lf 11745452171) (lf 11745452171)) (node (lf 2007251) (lf 882782499154460684) (lf 2007251) (lf 2007251)) (node (lf 13872528070710259515448) (lf 828739301008605196) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 936836693155217544) (lf 878304192388087836) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 134153036562610) (lf 819740902141902876) (lf 134153036562610) (lf 134153036562610)) (node (lf 139103322218653) (lf 1098969576328912934) (lf 139103322218653) (lf 139103322218653)) (node (lf 1958111) (lf 93461709930532) (lf 1958111) (lf 1958111))) (node (node (lf 14698111115) (lf 117660831105096) (lf 14698111115) (lf 14698111115)) (node (lf 139100906021021) (lf 138550143057966) (lf 139100906021021) (lf 139100906021021)) (node (lf 6912794663) (lf 945864779774967878) (lf 6912794663) (lf 6912794663)) (node (lf 3227941) (lf 9002920926362240368678) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764803079) (lf 3342675) (lf 7305793459875714990136) (lf 4764803079)) (node (lf 1368103) (lf 8264961079325340647440) (lf 1368103) (lf 1368103)) (node (lf 131405532717255) (lf 1008919574282502222) (lf 131405532717255) (lf 131405532717255)) (node (lf 1990771) (lf 6936804508817045258248) (lf 1990771) (lf 1990771))) (node (node (lf 86321394720901) (lf 734172510832263184) (lf 86321394720901) (lf 86321394720901)) (node (lf 1433647) (lf 963870381587218456) (lf 1433647) (lf 1433647)) (node (lf 1098999269451923604) (lf 891817739512496148) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16846119099) (lf 8707809035685718540300) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161240211) (lf 1134996726765027356) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669479) (lf 1008892086491807772) (lf 135802102669479) (lf 135802102669479)) (node (lf 12987084341976450695200) (lf 111057050353712) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17248952545) (lf 882806686598234148) (lf 17248952545) (lf 17248952545))) (node (node (lf 86322065875085) (lf 983075) (lf 86322065875085) (lf 86322065875085)) (node (lf 581699) (lf 12214403126) (lf 581699) (lf 581699)) (node (lf 16108011688) (lf 1062970471157170268) (lf 16108011688) (lf 16108011688)) (node (lf 3309867) (lf 828760191729549360) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1122313) (lf 3514795) (lf 7748515319844572790844) (lf 1122313)) (node (lf 100617059360903) (lf 123154966773776) (lf 100617059360903) (lf 100617059360903)) (node (lf 53331750363153) (lf 666607518017028104) (lf 53331750363153) (lf 53331750363153)) (node (lf 9224480056519836713138) (lf 7674728314962298044424) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892722831) (lf 963877532305375248) (lf 13892722831) (lf 13892722831)) (node (lf 3288719377) (lf 983064) (lf 3288719377) (lf 3288719377)) (node (lf 51133398278219) (lf 105015708942372) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067180221) (lf 882786895388868628) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 3691192343) (lf 1008913530592428078) (lf 3691192343) (lf 3691192343)) (node (lf 66524279021593) (lf 11274879016) (lf 66524279021593) (lf 66524279021593)) (node (lf 942187) (lf 860290895269298232) (lf 942187) (lf 942187)) (node (lf 3293449) (lf 1062957271447273508) (lf 3293449) (lf 3293449))) (node (node (lf 8117414157133615890572) (lf 1008926176385433690) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 56630687899719) (lf 1135007169977974838) (lf 56630687899719) (lf 56630687899719)) (node (lf 16846250155) (lf 6567707497755597504520) (lf 16846250155) (lf 16846250155)) (node (lf 3359035) (lf 891816085010481200) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 1098981670956531760) (lf 90117)) (node (lf 221199) (lf 123156242038880) (lf 221199) (lf 221199)) (node (lf 98531217785703672605851654) (lf 12483231802) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1639371844329750628) (lf 7674512142180183867400) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 40134926082057) (lf 3309923) (lf 9002902924058358759484) (lf 40134926082057)) (node (lf 8486322024707295297670) (lf 927820696129224720) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12396716473473078771728) (lf 105012487651336) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1675405039932162148) (lf 8117459179931387346952) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 13892968591) (lf 89619862323216) (lf 13892968591) (lf 13892968591)) (node (lf 62125695639569) (lf 1080981565829988376) (lf 62125695639569) (lf 62125695639569)) (node (lf 138003542139083) (lf 108858027065380) (lf 138003542139083) (lf 138003542139083)) (node (lf 139104664527069) (lf 8117369114535909539860) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12282159251) (lf 12214255651) (lf 12282159251) (lf 12282159251)) (node (lf 32439015923739) (lf 123156577386536) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876163) (lf 936853738202202168) (lf 1876163) (lf 1876163)) (node (lf 3293453) (lf 990906273405468708) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1204363) (lf 3227975) (lf 990906273405468720) (lf 1204363)) (node (lf 8191210140627507527822) (lf 79172890460176) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1477224663142154248) (lf 981902372551442504) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 16175194347) (lf 1098953083654012936) (lf 16175194347) (lf 16175194347))) (node (node (lf 1812045835) (lf 3277173) (lf 1812045835) (lf 1812045835)) (node (lf 12416524455) (lf 10469212184) (lf 12416524455) (lf 12416524455)) (node (lf 16309215443) (lf 1062924286098661384) (lf 16309215443) (lf 16309215443)) (node (lf 7986798679) (lf 8117234002149041668108) (lf 7986798679) (lf 7986798679))) (node (node (lf 114908697059469) (lf 113260637044760) (lf 114908697059469) (lf 114908697059469)) (node (lf 12685090995) (lf 95667980976156) (lf 12685090995) (lf 12685090995)) (node (lf 1567320846489067610) (lf 860290894061338662) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 909407) (lf 8117504222524730900500) (lf 909407) (lf 909407))) (node (node (lf 6107144219) (lf 12483584058) (lf 6107144219) (lf 6107144219)) (node (lf 9224227823600260169882) (lf 8855274920576303972398) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315693605) (lf 936856487451033668) (lf 7315693605) (lf 7315693605)) (node (lf 3440925) (lf 7453286337776762372134) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630814725) (lf 3539279) (lf 9002893911361545863218) (lf 4630814725)) (node (lf 303139) (lf 6862972500923845558288) (lf 303139) (lf 303139)) (node (lf 44535523139655) (lf 131956025983066) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577380161132323242032) (lf 909801896485978120) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 1155085) (lf 3506557) (lf 1155085) (lf 1155085)) (node (lf 8633913991695749628042) (lf 95662343831576) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16443400341) (lf 1062926485121916940) (lf 16443400341) (lf 16443400341)) (node (lf 8389615707) (lf 1098955282677366796) (lf 8389615707) (lf 8389615707))) (node (node (lf 5570207763) (lf 927831143905607708) (lf 5570207763) (lf 5570207763)) (node (lf 31339772796967) (lf 10469572636) (lf 31339772796967) (lf 31339772796967)) (node (lf 778331) (lf 882798991828877354) (lf 778331) (lf 778331)) (node (lf 8658067569) (lf 107756703318052) (lf 8658067569) (lf 8658067569))) (node (node (lf 33537051025429) (lf 138549404860488) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564859) (lf 8855401021365870575662) (lf 1564859) (lf 1564859)) (node (lf 16040911047) (lf 945866978798223434) (lf 16040911047) (lf 16040911047)) (node (lf 3211559) (lf 936842186350526506) (lf 3211559) (lf 3211559)))) (node (node (node (lf 79187223900077411688054791) (lf 3178845) (lf 9002893914660080746552) (lf 79187223900077411688054791)) (node (lf 56628003266567) (lf 7600896307069098344464) (lf 56628003266567) (lf 56628003266567)) (node (lf 8781650092566125297806) (lf 9298240000213807661152) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8255332403) (lf 7748461248061741924360) (lf 8255332403) (lf 8255332403))) (node (node (lf 1171471) (lf 819744752043212816) (lf 1171471) (lf 1171471)) (node (lf 11142328842871013457934) (lf 12482723864) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 12618104422856248672278) (lf 990873288258060308) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727329366109) (lf 81367081975828) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10182728842672787832836) (lf 11275624488) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9076653869361651925142) (lf 6715398561528040243240) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 141302345474257) (lf 120959097602096) (lf 141302345474257) (lf 141302345474257)) (node (lf 3227907) (lf 1062950674377408548) (lf 3227907) (lf 3227907))) (node (node (lf 103914654638229) (lf 16912769148) (lf 103914654638229) (lf 103914654638229)) (node (lf 1663171) (lf 119858981978166) (lf 1663171) (lf 1663171)) (node (lf 7315742795) (lf 630578717843881992) (lf 7315742795) (lf 7315742795)) (node (lf 3211569) (lf 1098976173398310960) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 155655) (lf 3473729) (lf 945863679390810160) (lf 155655)) (node (lf 10551960966120767406094) (lf 138549404860536) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 118211393151111) (lf 9298167921729048674362) (lf 118211393151111) (lf 118211393151111)) (node (lf 139104396091627) (lf 747672307484622856) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 79791760605869320014209030) (lf 3195245) (lf 9002920942854914785348) (lf 79791760605869320014209030)) (node (lf 22542605918217) (lf 9298122862643030704144) (lf 22542605918217) (lf 22542605918217)) (node (lf 132506252353681) (lf 860288693024784392) (lf 132506252353681) (lf 132506252353681)) (node (lf 16980549875) (lf 8707773004689676255240) (lf 16980549875) (lf 16980549875))) (node (node (lf 44531361898505) (lf 107212852920344) (lf 44531361898505) (lf 44531361898505)) (node (lf 32439284424723) (lf 1080987063388209176) (lf 32439284424723) (lf 32439284424723)) (node (lf 120410684874907) (lf 114355585286180) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445872513900345131228) (lf 7305757411287486660628) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14429905047) (lf 927841589735833654) (lf 14429905047) (lf 14429905047)) (node (lf 11585104750433446215706) (lf 1008898683561574440) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1892547) (lf 1062950674377728056) (lf 1892547) (lf 1892547)) (node (lf 3522833) (lf 765703199339659302) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1597587) (lf 3375433) (lf 1062964968028782640) (lf 1597587)) (node (lf 270365) (lf 85771570872336) (lf 270365) (lf 270365)) (node (lf 12175256455500754599946) (lf 1135030259721961544) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040943823) (lf 7305658325498614562824) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033287691) (lf 3375481) (lf 5033287691) (lf 5033287691)) (node (lf 1400875) (lf 85769960259608) (lf 1400875) (lf 1400875)) (node (lf 16309182611) (lf 105012755988492) (lf 16309182611) (lf 16309182611)) (node (lf 16577880247) (lf 828739301008506892) (lf 16577880247) (lf 16577880247))) (node (node (lf 114909770817677) (lf 10939727896) (lf 114909770817677) (lf 114909770817677)) (node (lf 16443220147) (lf 783712105122873372) (lf 16443220147) (lf 16443220147)) (node (lf 139103322218715) (lf 945860936248999974) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105583) (lf 9003001981259928535060) (lf 2105583) (lf 2105583))) (node (node (lf 10537361555) (lf 1080966176089964602) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860061) (lf 1080959575597318190) (lf 68723570860061) (lf 68723570860061)) (node (lf 1941733) (lf 990899682979577924) (lf 1941733) (lf 1941733)) (node (lf 3408159) (lf 7674674288259443916838) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10000375941) (lf 3293521) (lf 9002947954557074407474) (lf 10000375941)) (node (lf 1368227) (lf 8264925050528321617936) (lf 1368227) (lf 1368227)) (node (lf 100949364644900102929465358) (lf 15033368672) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192107217) (lf 1062924286098276360) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1206973497100812292) (lf 3408255) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 15906349197) (lf 1008901980485435416) (lf 15906349197) (lf 15906349197)) (node (lf 2007237) (lf 81370236092436) (lf 2007237) (lf 2007237)) (node (lf 16980599019) (lf 7674674273965792755724) (lf 16980599019) (lf 16980599019))) (node (node (lf 10134659219) (lf 981874339434151964) (lf 10134659219) (lf 10134659219)) (node (lf 11437512781245968695334) (lf 117658213859356) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1827035) (lf 105015306240048) (lf 1827035) (lf 1827035)) (node (lf 8658034785) (lf 115454224236580) (lf 8658034785) (lf 8658034785))) (node (node (lf 51129237020685) (lf 14362632278) (lf 51129237020685) (lf 51129237020685)) (node (lf 3825606689) (lf 9298167915131978907694) (lf 3825606689) (lf 3825606689)) (node (lf 15503777959) (lf 990906280049344592) (lf 15503777959) (lf 15503777959)) (node (lf 3424553) (lf 9002812842170206535722) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13355786375) (lf 3342685) (lf 8707773031077955321912) (lf 13355786375)) (node (lf 88859811084653856798556166) (lf 837748703581650960) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 53331750412361) (lf 12818571312) (lf 53331750412361) (lf 53331750412361)) (node (lf 16443662547) (lf 7231970428395444469768) (lf 16443662547) (lf 16443662547))) (node (node (lf 3154239499) (lf 89619861930000) (lf 3154239499) (lf 3154239499)) (node (lf 131403384971431) (lf 589848) (lf 131403384971431) (lf 131403384971431)) (node (lf 14430134423) (lf 105014500835364) (lf 14430134423) (lf 14430134423)) (node (lf 114852675792889672658419772) (lf 990873288056274964) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10537312403) (lf 819750800632234030) (lf 10537312403) (lf 10537312403)) (node (lf 3825655849) (lf 8264925063722461151272) (lf 3825655849) (lf 3825655849)) (node (lf 9445746397716005126304) (lf 134148203995184) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3318163) (lf 936852081955274788) (lf 3318163) (lf 3318163))) (node (node (lf 121506572181645) (lf 963883583041880142) (lf 121506572181645) (lf 121506572181645)) (node (lf 1459205866317692932) (lf 138550679928886) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 16040960235) (lf 7748263089678137262088) (lf 16040960235) (lf 16040960235)) (node (lf 3195187) (lf 909828284765110320) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 936857579513495600) (lf 1138821)) (node (lf 1564833) (lf 819734300642705424) (lf 1564833) (lf 1564833)) (node (lf 1035941177349128326) (lf 13825065032) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16980517101) (lf 828737101985251336) (lf 16980517101) (lf 16980517101))) (node (node (lf 756683911430455428) (lf 3375473) (lf 8707854102468317904964) (lf 756683911430455428)) (node (lf 31339370061861) (lf 9298167898639304491024) (lf 31339370061861) (lf 31339370061861)) (node (lf 131956429430928) (lf 891817738707189768) (lf 131956429430928) (lf 131956429430928)) (node (lf 2072821) (lf 9002956938666584981512) (lf 2072821) (lf 2072821))) (node (node (lf 44533509398537) (lf 100066497314840) (lf 44533509398537) (lf 44533509398537)) (node (lf 12282388627) (lf 1135039055815114776) (lf 12282388627) (lf 12282388627)) (node (lf 9224371956933029675162) (lf 120952655151140) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9335178535360133824700) (lf 9002857866071852417044) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 31337759285257) (lf 1008906383028650038) (lf 31337759285257) (lf 31337759285257)) (node (lf 102816351084699) (lf 7896026214343152943150) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925283) (lf 882808887433527356) (lf 1925283) (lf 1925283)) (node (lf 3293461) (lf 801731996492890150) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1409359877) (lf 3195211) (lf 1099008059235991600) (lf 1409359877)) (node (lf 6509830169) (lf 6420223621556246741008) (lf 6509830169) (lf 6509830169)) (node (lf 129207314800843) (lf 13825409102) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040714415) (lf 7453250292487068925960) (lf 16040714415) (lf 16040714415))) (node (node (lf 10403029131) (lf 3506553) (lf 10403029131) (lf 10403029131)) (node (lf 10994736874783047434250) (lf 837761893560287256) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8929206034056095482002) (lf 860288693293219852) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1112522164304265398) (lf 990868890009763852) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 936828446616682632) (lf 819744752848519196) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16443187349) (lf 7600878299267658596380) (lf 16443187349) (lf 16443187349)) (node (lf 139103053766813) (lf 1062954526560845862) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056383) (lf 882796790993436708) (lf 2056383) (lf 2056383))) (node (node (lf 12550627475) (lf 1335368) (lf 12550627475) (lf 12550627475)) (node (lf 16980091067) (lf 123156980039726) (lf 16980091067) (lf 16980091067)) (node (lf 15906676933) (lf 1098986074036666436) (lf 15906676933) (lf 15906676933)) (node (lf 3522847) (lf 7748542329347709157414) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1105927) (lf 3227987) (lf 7231970454783723536440) (lf 1105927)) (node (lf 1315106069458231330) (lf 6863008529720864587792) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 114912858300559) (lf 16912449656) (lf 114912858300559) (lf 114912858300559)) (node (lf 141303419347153) (lf 7453286321284087955464) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 86321394720907) (lf 1335363) (lf 86321394720907) (lf 86321394720907)) (node (lf 129754989936780) (lf 837769590141796376) (lf 129754989936780) (lf 129754989936780)) (node (lf 14832672917) (lf 81370236190740) (lf 14832672917) (lf 14832672917)) (node (lf 16846315707) (lf 9002893890470824935436) (lf 16846315707) (lf 16846315707))) (node (node (lf 12013723795) (lf 1080953531236483100) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957911) (lf 10469965852) (lf 101717107957911) (lf 101717107957911)) (node (lf 70925010313297) (lf 107758515421232) (lf 70925010313297) (lf 70925010313297)) (node (lf 1056865) (lf 846774590507466788) (lf 1056865) (lf 1056865))) (node (node (lf 85837127537679366701088780) (lf 15033720928) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1441222253529661472) (lf 102266795671606) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 131956832239784) (lf 1062964968028889170) (lf 131956832239784) (lf 131956832239784)) (node (lf 3195179) (lf 7305793452179133595690) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13355901063) (lf 3440993) (lf 7305793462074738245692) (lf 13355901063)) (node (lf 127005338443943) (lf 113259361976336) (lf 127005338443943) (lf 127005338443943)) (node (lf 53331750412305) (lf 860264503768612872) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846315731) (lf 8707709954294892953608) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956875) (lf 927831143100301328) (lf 9731956875) (lf 9731956875)) (node (lf 1071961176664227982) (lf 14630469656) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1843415) (lf 6375735332) (lf 1843415) (lf 1843415)) (node (lf 139105067245805) (lf 9002776801278559600660) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1286293) (lf 13087653934) (lf 1286293) (lf 1286293)) (node (lf 3825541145) (lf 819747499211669544) (lf 3825541145) (lf 3825541145)) (node (lf 827459) (lf 936853737799548978) (lf 827459) (lf 827459)) (node (lf 3457287) (lf 891820483057057828) (lf 3457287) (lf 3457287))) (node (node (lf 8117414157133615939732) (lf 1135020366734786638) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 125357547602052) (lf 9298167919530025418806) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040943819) (lf 666607514057605128) (lf 16040943819) (lf 16040943819)) (node (lf 3326259) (lf 1062950674377408560) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1138823) (lf 3293509) (lf 1098987168514752560) (lf 1138823)) (node (lf 1826971) (lf 963849490866044944) (lf 1826971) (lf 1826971)) (node (lf 44535120453641) (lf 16107044936) (lf 44535120453641) (lf 44535120453641)) (node (lf 7584211023) (lf 909801896485879816) (lf 7584211023) (lf 7584211023))) (node (node (lf 92368641532038) (lf 3506545) (lf 8117513262709334491216) (lf 92368641532038)) (node (lf 10920724719606218145828) (lf 756690501989793816) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 12470512451469747699730) (lf 945830694914506760) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8121147495) (lf 6567707499954620760076) (lf 8121147495) (lf 8121147495))) (node (node (lf 82209907429036952849072140) (lf 286744) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16308920467) (lf 756690507358601244) (lf 16308920467) (lf 16308920467)) (node (lf 68725987057755) (lf 134148203995172) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007735) (lf 9002893894868871446548) (lf 1007735) (lf 1007735))) (node (node (lf 10330428900450345598984) (lf 107214598504502) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 7010609527555859234970) (lf 102266258800686) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8929278100447367282850) (lf 891820491177246788) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424537) (lf 909818389160394790) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483134469) (lf 3342667) (lf 7231970451485188653106) (lf 2483134469)) (node (lf 10805813393) (lf 8264898028930557345808) (lf 10805813393) (lf 10805813393)) (node (lf 1053955576127045770) (lf 131955757547606) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129856946225) (lf 828737101985349640) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 13624270987) (lf 3375485) (lf 13624270987) (lf 13624270987)) (node (lf 15772016811) (lf 92367030124568) (lf 15772016811) (lf 15772016811)) (node (lf 1728661) (lf 891817738975625228) (lf 1728661) (lf 1728661)) (node (lf 1693419988264583224) (lf 846753699786522636) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 1204243) (lf 89620667236380) (lf 1204243) (lf 1204243)) (node (lf 134152768077972) (lf 102265050841116) (lf 134152768077972) (lf 134152768077972)) (node (lf 16980353181) (lf 93464864096298) (lf 16980353181) (lf 16980353181)) (node (lf 1958079) (lf 846770192460890148) (lf 1958079) (lf 1958079))) (node (node (lf 14698373275) (lf 123156241842248) (lf 14698373275) (lf 14698373275)) (node (lf 1548445) (lf 7896134300734210031662) (lf 1548445) (lf 1548445)) (node (lf 1958119) (lf 990900776048754758) (lf 1958119) (lf 1958119)) (node (lf 3260709) (lf 8117504232420335550502) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617368583) (lf 3359063) (lf 7674728341350577111096) (lf 2617368583)) (node (lf 30239724216359) (lf 8855256889685120040976) (lf 30239724216359) (lf 30239724216359)) (node (lf 113813078204559) (lf 1135020364117508174) (lf 113813078204559) (lf 113813078204559)) (node (lf 7986913395) (lf 7231952413996934955016) (lf 7986913395) (lf 7986913395))) (node (node (lf 9731940485) (lf 878287698908119056) (lf 9731940485) (lf 9731940485)) (node (lf 26941189349415) (lf 1008906378532012056) (lf 26941189349415) (lf 26941189349415)) (node (lf 1761367) (lf 891794096455729172) (lf 1761367) (lf 1761367)) (node (lf 9298289549712696230074) (lf 9002956940865608237068) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14161436819) (lf 1135014318951071772) (lf 14161436819) (lf 14161436819)) (node (lf 100617327796375) (lf 9298167905236374257692) (lf 100617327796375) (lf 100617327796375)) (node (lf 106390194929471084095471648) (lf 114362027737136) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 141304157569248) (lf 891813885987192868) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 103914386186389) (lf 1335416) (lf 103914386186389) (lf 103914386186389)) (node (lf 614467) (lf 963870381587365942) (lf 614467) (lf 614467)) (node (lf 16107995304) (lf 1062970465587028060) (lf 16107995304) (lf 16107995304)) (node (lf 3326251) (lf 882803388063301680) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13745036271623) (lf 3539297) (lf 8117450201319434911804) (lf 13745036271623)) (node (lf 127005875364007) (lf 131951059927056) (lf 127005875364007) (lf 127005875364007)) (node (lf 62127843385361) (lf 105012487553032) (lf 62127843385361) (lf 62127843385361)) (node (lf 2007157) (lf 8117450172732132589576) (lf 2007157) (lf 2007157))) (node (node (lf 11745222795) (lf 1008895936393117712) (lf 11745222795) (lf 11745222795)) (node (lf 7583703087) (lf 16912449560) (lf 7583703087) (lf 7583703087)) (node (lf 104576584825608357357961242) (lf 105015977410596) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224719085) (lf 936830091722620948) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 5838675991) (lf 1080971124630487086) (lf 5838675991) (lf 5838675991)) (node (lf 12416639145) (lf 1008898681950765096) (lf 12416639145) (lf 12416639145)) (node (lf 106994141370981130044981282) (lf 882810542673657912) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326217) (lf 1098986069003108388) (lf 3326217) (lf 3326217))) (node (node (lf 270359) (lf 1080983768276009050) (lf 270359) (lf 270359)) (node (lf 56630687948871) (lf 12482838586) (lf 56630687948871) (lf 56630687948871)) (node (lf 15772246187) (lf 6936642379230459625480) (lf 15772246187) (lf 15772246187)) (node (lf 3391803) (lf 909830483788398640) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 155653) (lf 3375425) (lf 891820483057057840) (lf 155653)) (node (lf 188431) (lf 1135030262339436640) (lf 188431) (lf 188431)) (node (lf 98531217821732469624815622) (lf 138550948364346) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1639378441600868458) (lf 8117233999950018412552) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 79790579942186610048679940) (lf 3342691) (lf 8117504244514963456060) (lf 79790579942186610048679940)) (node (lf 1384489) (lf 8043744265628499492880) (lf 1384489) (lf 1384489)) (node (lf 132506252353743) (lf 74773166424072) (lf 132506252353743) (lf 132506252353743)) (node (lf 1675407238955417700) (lf 8707754990291166740488) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 1187857) (lf 107212048367632) (lf 1187857) (lf 1187857)) (node (lf 7583703057) (lf 1008926169741606936) (lf 7583703057) (lf 7583703057)) (node (lf 121510733373595) (lf 111063492804644) (lf 121510733373595) (lf 121510733373595)) (node (lf 139104664527037) (lf 9002812830075578630164) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14429642899) (lf 12215148598) (lf 14429642899) (lf 14429642899)) (node (lf 11584825526706189451290) (lf 131952670539816) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1876131) (lf 936849883938816056) (lf 1876131) (lf 1876131)) (node (lf 3440913) (lf 1062963868517138468) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1335435) (lf 3260743) (lf 1062963868517138480) (lf 1335435)) (node (lf 1318945) (lf 1134986279256260624) (lf 1318945) (lf 1318945)) (node (lf 1477224663142137864) (lf 117655797940296) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 16175194343) (lf 747672308155727880) (lf 16175194343) (lf 16175194343))) (node (node (lf 2885787659) (lf 3309941) (lf 2885787659) (lf 2885787659)) (node (lf 11342766217) (lf 981870486713761816) (lf 11342766217) (lf 11342766217)) (node (lf 14430134419) (lf 1098983321566609416) (lf 14430134419) (lf 14430134419)) (node (lf 7986798647) (lf 8707529812508821061644) (lf 7986798647) (lf 7986798647))) (node (node (lf 114908697059465) (lf 119859854393368) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416606357) (lf 7600842270470639566876) (lf 12416606357) (lf 12416606357)) (node (lf 1567305453124927516) (lf 882810541465698342) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 14093889000144529899614) (lf 9002947938064399990804) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 3959644179) (lf 963877535123947578) (lf 3959644179) (lf 3959644179)) (node (lf 1548349) (lf 837765196256067630) (lf 1548349) (lf 1548349)) (node (lf 7852564549) (lf 936856481008582724) (lf 7852564549) (lf 7852564549)) (node (lf 3490077) (lf 9002812839971183280166) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9463472261) (lf 3178833) (lf 9002902918560800620594) (lf 9463472261)) (node (lf 319523) (lf 783705504831881232) (lf 319523) (lf 319523)) (node (lf 61028331806791) (lf 14630715482) (lf 61028331806791) (lf 61028331806791)) (node (lf 111225898279995991998988336) (lf 936823494652854280) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 15944059559947) (lf 3539325) (lf 15944059559947) (lf 15944059559947)) (node (lf 12684976269) (lf 11677319192) (lf 12684976269) (lf 12684976269)) (node (lf 1810629) (lf 1098983321835044876) (lf 1810629) (lf 1810629)) (node (lf 8389615675) (lf 7231925394598193938444) (lf 8389615675) (lf 8389615675))) (node (node (lf 3422773267) (lf 927848736091652124) (lf 3422773267) (lf 3422773267)) (node (lf 65424633258023) (lf 1008892084880998428) (lf 65424633258023) (lf 65424633258023)) (node (lf 778327) (lf 990896932791222314) (lf 778327) (lf 778327)) (node (lf 8658067553) (lf 108856349163556) (lf 8658067553) (lf 8658067553))) (node (node (lf 18143888187405) (lf 138551552344136) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564855) (lf 963865985822670894) (lf 1564855) (lf 1564855)) (node (lf 16040911015) (lf 990902975072010314) (lf 16040911015) (lf 16040911015)) (node (lf 3227943) (lf 990885382684278826) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9597689991) (lf 3244381) (lf 7674737348549831868472) (lf 9597689991)) (node (lf 56628540137479) (lf 7896044212248988041232) (lf 56628540137479) (lf 56628540137479)) (node (lf 8781650092566125265038) (lf 1135039055815180400) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7718199347) (lf 8117396129536604045320) (lf 7718199347) (lf 7718199347))) (node (node (lf 1140973579) (lf 878301992559493136) (lf 1140973579) (lf 1140973579)) (node (lf 11142328842871013425166) (lf 1080966172666970136) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 12618104422856248573974) (lf 1062930883168428052) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727329366077) (lf 828743699055018004) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1243006692703223812) (lf 981877088682983464) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 9076653869361651826838) (lf 6862972514117985091624) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17248821457) (lf 120952655151152) (lf 17248821457) (lf 17248821457)) (node (lf 3260675) (lf 1098979471933243428) (lf 3260675) (lf 3260675))) (node (node (lf 103914654638221) (lf 16912449603) (lf 103914654638221) (lf 103914654638221)) (node (lf 1728707) (lf 123157516910646) (lf 1728707) (lf 1728707)) (node (lf 7315742763) (lf 6789032397843495747592) (lf 7315742763) (lf 7315742763)) (node (lf 3244337) (lf 846777889042399280) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 155659) (lf 3506497) (lf 990899676335603760) (lf 155659)) (node (lf 1319067) (lf 702640708586242064) (lf 1319067) (lf 1319067)) (node (lf 127007486173319) (lf 1080966173204283450) (lf 127007486173319) (lf 127007486173319)) (node (lf 16175177963) (lf 765686706262540296) (lf 16175177963) (lf 16175177963))) (node (node (lf 79791760605869320014209028) (lf 3244397) (lf 8117504248913009967172) (lf 79791760605869320014209028)) (node (lf 31339370061863) (lf 981863891657768976) (lf 31339370061863) (lf 31339370061863)) (node (lf 131956429430990) (lf 860290892048072712) (lf 131956429430990) (lf 131956429430990)) (node (lf 2007283) (lf 9002920909869565952008) (lf 2007283) (lf 2007283))) (node (node (lf 26939175837705) (lf 95660598911000) (lf 26939175837705) (lf 26939175837705)) (node (lf 11289920813158002606098) (lf 123153356161048) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 138003407790235) (lf 115461539381284) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445872513900345131196) (lf 7453331363877431509012) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 963870385950048390) (lf 963870386754863158) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 103916399648939) (lf 6863008546213539004462) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892515) (lf 1098983324787834936) (lf 1892515) (lf 1892515)) (node (lf 3178773) (lf 6936741474914936373286) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7158066364012550996100) (lf 3424585) (lf 1098993765584617520) (lf 7158066364012550996100)) (node (lf 6509830173) (lf 8264843985735028801552) (lf 6509830173) (lf 6509830173)) (node (lf 12175328513094792527882) (lf 117661569302606) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040943791) (lf 7674593206973476683784) (lf 16040943791) (lf 16040943791))) (node (node (lf 2885902347) (lf 3408249) (lf 2885902347) (lf 2885902347)) (node (lf 32438747488267) (lf 1134992876326060056) (lf 32438747488267) (lf 32438747488267)) (node (lf 133605361377491) (lf 76972189581324) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781975) (lf 882782497342259212) (lf 16577781975) (lf 16577781975))) (node (node (lf 114909770817673) (lf 13087211544) (lf 114909770817673) (lf 114909770817673)) (node (lf 16443138197) (lf 9297942725255005323292) (lf 16443138197) (lf 16443138197)) (node (lf 123709890977949) (lf 945847187588923430) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105535) (lf 9003074038853966594068) (lf 2105535) (lf 2105535))) (node (node (lf 10537361547) (lf 102265521111098) (lf 10537361547) (lf 10537361547)) (node (lf 8389107741) (lf 95665565270062) (lf 8389107741) (lf 8389107741)) (node (lf 2007269) (lf 990899676537126980) (lf 2007269) (lf 2007269)) (node (lf 3440927) (lf 8707691956389057855526) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221601413) (lf 3342673) (lf 9002956961756329164850) (lf 13221601413)) (node (lf 1400995) (lf 8855220860888101011472) (lf 1400995) (lf 1400995)) (node (lf 100949364644900102929432590) (lf 138553498501216) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194321) (lf 1098953083654111240) (lf 16175194321) (lf 16175194321))) (node (node (lf 1206980094371930122) (lf 3473791) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 12617859212) (lf 1080959575597105176) (lf 12617859212) (lf 12617859212)) (node (lf 1613973) (lf 860278798225293332) (lf 1613973) (lf 1613973)) (node (lf 16980599003) (lf 9002839847275296391180) (lf 16980599003) (lf 16980599003))) (node (node (lf 10403094675) (lf 981891931620196380) (lf 10403094675) (lf 10403094675)) (node (lf 11437512781245968695318) (lf 119857237147676) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1827031) (lf 105015708942384) (lf 1827031) (lf 1827031)) (node (lf 1056889) (lf 120952453464100) (lf 1056889) (lf 1056889))) (node (node (lf 51131384569877) (lf 14362894422) (lf 51131384569877) (lf 51131384569877)) (node (lf 8657510449) (lf 1080959576134516782) (lf 8657510449) (lf 8657510449)) (node (lf 16175128745) (lf 990906273606893648) (lf 16175128745) (lf 16175128745)) (node (lf 3457321) (lf 7453313361573549899818) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11208351879) (lf 3318163) (lf 8117504242315940200504) (lf 11208351879)) (node (lf 88859811120682653817520134) (lf 9664266256) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 62127843434569) (lf 107764958093380) (lf 62127843434569) (lf 62127843434569)) (node (lf 16443662515) (lf 7305757404690416893960) (lf 16443662515) (lf 16443662515))) (node (node (lf 3154239495) (lf 107212047974416) (lf 3154239495) (lf 3154239495)) (node (lf 855780147877691534) (lf 8053653528) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16577650887) (lf 91265840758820) (lf 16577650887) (lf 16577650887)) (node (lf 114852675792889672658288700) (lf 1098959680723779604) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10537312403) (lf 95668450951214) (lf 10537312403) (lf 10537312403)) (node (lf 3825655833) (lf 783718702192640040) (lf 3825655833) (lf 3825655833)) (node (lf 843877) (lf 860288695843356722) (lf 843877) (lf 843877)) (node (lf 3326211) (lf 945859281344233508) (lf 3326211) (lf 3326211))) (node (node (lf 121508719730829) (lf 1008919579315667022) (lf 121508719730829) (lf 121508719730829)) (node (lf 11953940559313576148996) (lf 8265069186607118663734) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16846266603) (lf 8117197971152999383048) (lf 16846266603) (lf 16846266603)) (node (lf 3227955) (lf 936849882931986480) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 945864778902454320) (lf 1204357)) (node (lf 1269911) (lf 837748699420622864) (lf 1269911) (lf 1269911)) (node (lf 1035945575395639430) (lf 14362001480) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16980484325) (lf 846751500763168776) (lf 16980484325) (lf 16980484325))) (node (node (lf 79174032212100) (lf 3441009) (lf 9003074065242245660740) (lf 79174032212100)) (node (lf 26940786647049) (lf 1080943083460100112) (lf 26940786647049) (lf 26940786647049)) (node (lf 1728595) (lf 936853734980976648) (lf 1728595) (lf 1728595)) (node (lf 2007269) (lf 9003001974662858768392) (lf 2007269) (lf 2007269))) (node (node (lf 82208726765350394861289480) (lf 107214597963800) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16308953267) (lf 138546787581976) (lf 16308953267) (lf 16308953267)) (node (lf 9224371956933029609626) (lf 129755190755364) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445872510601273245884) (lf 7453367392674450538516) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 84626873552489231146975240) (lf 1008913531129298998) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 138001260109995) (lf 8264961095818015064110) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990851) (lf 891817742196850748) (lf 1990851) (lf 1990851)) (node (lf 3326229) (lf 828753594659766310) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483101701) (lf 3244363) (lf 7231952437086679138354) (lf 2483101701)) (node (lf 270353) (lf 6715371526736136437776) (lf 270353) (lf 270353)) (node (lf 120410416439435) (lf 138552290541646) (lf 120410416439435) (lf 120410416439435)) (node (lf 8855513644349823500462) (lf 8117333079141820743688) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11476770955) (lf 3539321) (lf 11476770955) (lf 11476770955)) (node (lf 10994736881380117200906) (lf 92363808899096) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1810643) (lf 860290892316508172) (lf 1810643) (lf 1810643)) (node (lf 70926621122617) (lf 1062926485121433612) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 936836693155233932) (lf 878301993364799516) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 16443220117) (lf 8264961085922410414108) (lf 16443220117) (lf 16443220117)) (node (lf 16980386013) (lf 1062940778773078054) (lf 16980386013) (lf 16980386013)) (node (lf 2023663) (lf 909818389160312868) (lf 2023663) (lf 2023663))) (node (node (lf 14698111123) (lf 1597512) (lf 14698111123) (lf 14698111123)) (node (lf 12685107357) (lf 131953073193006) (lf 12685107357) (lf 12685107357)) (node (lf 16443547845) (lf 1098986069003329604) (lf 16443547845) (lf 16443547845)) (node (lf 3178789) (lf 8117477210822571278374) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1006706695) (lf 3277139) (lf 7305757431078695960632) (lf 1006706695)) (node (lf 10773348921001831055364) (lf 100065222246416) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 131405666967751) (lf 8265105228598277226574) (lf 131405666967751) (lf 131405666967751)) (node (lf 17248952529) (lf 7748434226463977652232) (lf 17248952529) (lf 17248952529))) (node (node (lf 9731940491) (lf 89619861536784) (lf 9731940491) (lf 9731940491)) (node (lf 129754989936780) (lf 100060390408216) (lf 129754989936780) (lf 129754989936780)) (node (lf 16443482261) (lf 882810540257738772) (lf 16443482261) (lf 16443482261)) (node (lf 16846250203) (lf 8117504218126684389388) (lf 16846250203) (lf 16846250203))) (node (node (lf 14161207443) (lf 89620667629596) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669491) (lf 138548935098396) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332555735073) (lf 108864469516336) (lf 53332555735073) (lf 53332555735073)) (node (lf 17249050865) (lf 1098976173398310948) (lf 17249050865) (lf 17249050865))) (node (node (lf 85837127663781805736280084) (lf 15033983072) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1441222253261226016) (lf 8264979114614571089974) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 131956832239784) (lf 1098993770618060882) (lf 131956832239784) (lf 131956832239784)) (node (lf 3244331) (lf 7453367404769078444074) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13356032135) (lf 3473761) (lf 7453367414664683094076) (lf 13356032135)) (node (lf 100616656707719) (lf 117657408552976) (lf 100616656707719) (lf 100616656707719)) (node (lf 62127843434513) (lf 630578720997998600) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846315699) (lf 9002857859474782650376) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956871) (lf 927848735286345744) (lf 9731956871) (lf 9731956871)) (node (lf 8781505959233624260750) (lf 15033171992) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1835222) (lf 105015306240036) (lf 1835222) (lf 1835222)) (node (lf 139105067245789) (lf 801722100888240148) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1220741) (lf 927848737299611694) (lf 1220741) (lf 1220741)) (node (lf 8120639529) (lf 102265856147496) (lf 8120639529) (lf 8120639529)) (node (lf 876647) (lf 1098983324385181746) (lf 876647) (lf 876647)) (node (lf 3211529) (lf 936856480001851428) (lf 3211529) (lf 3211529))) (node (node (lf 8117414157133615939724) (lf 1135020368882270286) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1630279) (lf 1080963974181027894) (lf 1630279) (lf 1630279)) (node (lf 16040943787) (lf 6272559592575707807752) (lf 16040943787) (lf 16040943787)) (node (lf 3359031) (lf 1098979471933243440) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 936859778536783920) (lf 1204359)) (node (lf 1237135) (lf 981863889643962384) (lf 1237135) (lf 1237135)) (node (lf 44535120437257) (lf 983112) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584210991) (lf 936823494652755976) (lf 7584210991) (lf 7584210991))) (node (node (lf 92368641532036) (lf 3539313) (lf 8707854109065387671632) (lf 92368641532036)) (node (lf 10920724715757726105608) (lf 783712100156669976) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12470512453668770955282) (lf 990896930509520904) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8121147479) (lf 7231790286609372577804) (lf 8121147479) (lf 8121147479))) (node (node (lf 82209907429036952849072136) (lf 1335320) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 133602945163411) (lf 9297915703657241051164) (lf 133602945163411) (lf 133602945163411)) (node (lf 53332555816989) (lf 105014500917286) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007727) (lf 9002902902068126203924) (lf 1007727) (lf 1007727))) (node (node (lf 1269787) (lf 1135007172595253302) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029098) (lf 7600896323561772761134) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876069) (lf 891820484734795844) (lf 1876069) (lf 1876069)) (node (lf 3490073) (lf 936839987327270950) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630618117) (lf 3359055) (lf 9002857882564526833714) (lf 4630618117)) (node (lf 15100813469) (lf 756683910288834576) (lf 15100813469) (lf 15100813469)) (node (lf 1053962173196812426) (lf 14362280022) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 70926084186193) (lf 846751500763267080) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 11476885643) (lf 3391869) (lf 11476885643) (lf 11476885643)) (node (lf 12550758539) (lf 1134999473395925016) (lf 12550758539) (lf 12550758539)) (node (lf 14832787653) (lf 945832893937762316) (lf 14832787653) (lf 14832787653)) (node (lf 1693423836756623416) (lf 882782497342357516) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 1543675923) (lf 107212853280796) (lf 1543675923) (lf 1543675923)) (node (lf 134153036513428) (lf 8264979100320919928860) (lf 134153036513428) (lf 134153036513428)) (node (lf 1135030266232520860) (lf 860288695306485802) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9445859000902036996286) (lf 97859890708516) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8043618171440365453450) (lf 123158389325896) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 2072765) (lf 8265069182209072152622) (lf 2072765) (lf 2072765)) (node (lf 2023655) (lf 1062958370959122502) (lf 2023655) (lf 2023655)) (node (lf 3309861) (lf 801734195516145706) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764852231) (lf 3424599) (lf 7748515317645549535288) (lf 4764852231)) (node (lf 56628540153895) (lf 819734305072136208) (lf 56628540153895) (lf 56628540153895)) (node (lf 131405532717199) (lf 981902374564741206) (lf 131405532717199) (lf 131405532717199)) (node (lf 8255348851) (lf 7305739390291907379208) (lf 8255348851) (lf 8255348851))) (node (node (lf 10537279629) (lf 756694357259911184) (lf 10537279629) (lf 10537279629)) (node (lf 26941189349391) (lf 1080963973643681816) (lf 26941189349391) (lf 26941189349391)) (node (lf 65426781003847) (lf 909808494965243924) (lf 65426781003847) (lf 65426781003847)) (node (lf 2072701) (lf 9003001976861882023948) (lf 2072701) (lf 2072701))) (node (node (lf 7748434236364146507923) (lf 783718705078321192) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968418983) (lf 1080949680529866780) (lf 135801968418983) (lf 135801968418983)) (node (lf 12987084341976450596896) (lf 114355585286192) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3162371) (lf 936849882931986468) (lf 3162371) (lf 3162371))) (node (node (lf 103914386186381) (lf 983107) (lf 103914386186381) (lf 103914386186381)) (node (lf 680003) (lf 1008906378532159542) (lf 680003) (lf 680003)) (node (lf 1925227) (lf 1099008059235991647) (lf 1925227) (lf 1925227)) (node (lf 3359023) (lf 936846584397054000) (lf 3359023) (lf 3359023)))) (node (node (node (lf 22541666230281) (lf 3162467) (lf 8707746011679214305340) (lf 22541666230281)) (node (lf 8486322024707362447522) (lf 9664659472) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 62128917192721) (lf 74773166325768) (lf 62128917192721) (lf 62128917192721)) (node (lf 68727597867123) (lf 8707745983091911983112) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13892706443) (lf 1008913528579162128) (lf 13892706443) (lf 13892706443)) (node (lf 62125695688721) (lf 1008919572671741976) (lf 62125695688721) (lf 62125695688721)) (node (lf 104576584825608357357895706) (lf 107764957872164) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304224719069) (lf 990873288056373268) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 3691175943) (lf 95668451344430) (lf 3691175943) (lf 3691175943)) (node (lf 12416630952) (lf 92367030386728) (lf 12416630952) (lf 12416630952)) (node (lf 1892581) (lf 882806688410271800) (lf 1892581) (lf 1892581)) (node (lf 3178765) (lf 936857579513495588) (lf 3178765) (lf 3178765))) (node (node (lf 270351) (lf 119859854639194) (lf 270351) (lf 270351)) (node (lf 56630687883271) (lf 117660227125306) (lf 56630687883271) (lf 56630687883271)) (node (lf 9224444023324234301610) (lf 7231790284410349322248) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440955) (lf 936852081955274800) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 286725) (lf 3408193) (lf 909834881834975280) (lf 286725)) (node (lf 778263) (lf 1135030264486920288) (lf 778263) (lf 778263)) (node (lf 98531217821735768159698950) (lf 981886981401952314) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1639378441399517284) (lf 8707529810309797806088) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 79791760605864921497911300) (lf 3457387) (lf 7453376426261984362564) (lf 79791760605864921497911300)) (node (lf 26940786663461) (lf 8855401004873196158992) (lf 26940786663461) (lf 26940786663461)) (node (lf 123709085573265) (lf 860285394489851912) (lf 123709085573265) (lf 123709085573265)) (node (lf 1675407239156768868) (lf 9002902895471056437256) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 26939175854093) (lf 1134996725959720976) (lf 26939175854093) (lf 26939175854093)) (node (lf 11216124826914795094032) (lf 1080983764853276696) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 138003542139035) (lf 111057050353700) (lf 138003542139035) (lf 138003542139035)) (node (lf 139104664395965) (lf 7231952420594004721684) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12282159239) (lf 12214362166) (lf 12282159239) (lf 12282159239)) (node (lf 11585104750433446281258) (lf 11275272232) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1925351) (lf 990896933730746424) (lf 1925351) (lf 1925351)) (node (lf 3457297) (lf 1098992666072973348) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1597579) (lf 3293511) (lf 1098992666072973360) (lf 1597579)) (node (lf 2214830105) (lf 6420169578360718196752) (lf 2214830105) (lf 2214830105)) (node (lf 1663051) (lf 1008926169741606984) (lf 1663051) (lf 1663051)) (node (lf 16175194319) (lf 6789149491433807593480) (lf 16175194319) (lf 16175194319))) (node (node (lf 5033271307) (lf 3342709) (lf 5033271307) (lf 5033271307)) (node (lf 12416524425) (lf 1008892084880637976) (lf 12416524425) (lf 12416524425)) (node (lf 16309248211) (lf 1098953083654496264) (lf 16309248211) (lf 16309248211)) (node (lf 7986667575) (lf 9002677717688710758412) (lf 7986667575) (lf 7986667575))) (node (node (lf 88520417976457) (lf 123156241842200) (lf 88520417976457) (lf 88520417976457)) (node (lf 16443187379) (lf 8264925057125391384604) (lf 16443187379) (lf 16443187379)) (node (lf 12839492374438441861148) (lf 882796792805621798) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2105595) (lf 8117513229723985657876) (lf 2105595) (lf 2105595))) (node (node (lf 6107127819) (lf 1008908582051905594) (lf 6107127819) (lf 6107127819)) (node (lf 4094124061) (lf 9297996778346138517550) (lf 4094124061) (lf 4094124061)) (node (lf 7852564517) (lf 945863686705791044) (lf 7852564517) (lf 7852564517)) (node (lf 3522845) (lf 7231952430489609371686) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000343173) (lf 3211601) (lf 9002920932959310135346) (lf 10000343173)) (node (lf 352291) (lf 95667175669776) (lf 352291) (lf 352291)) (node (lf 61028197556295) (lf 138553095848026) (lf 61028197556295) (lf 61028197556295)) (node (lf 13577380161132323012656) (lf 945830694041813000) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 15944059559941) (lf 3359103) (lf 15944059559941) (lf 15944059559941)) (node (lf 15906349227) (lf 927837185984806936) (lf 15906349227) (lf 15906349227)) (node (lf 2007261) (lf 1098955282677751820) (lf 2007261) (lf 2007261)) (node (lf 8255135803) (lf 9002812825677532119052) (lf 8255135803) (lf 8255135803))) (node (node (lf 5570256915) (lf 963859940924637212) (lf 5570256915) (lf 5570256915)) (node (lf 65424633159703) (lf 85769960620060) (lf 65424633159703) (lf 65424633159703)) (node (lf 778319) (lf 1062942977796333610) (lf 778319) (lf 778319)) (node (lf 1056893) (lf 111055640854564) (lf 1056893) (lf 1056893))) (node (node (lf 51131384602653) (lf 13825761358) (lf 51131384602653) (lf 51131384602653)) (node (lf 1564847) (lf 8855446057362144362542) (lf 1564847) (lf 1564847)) (node (lf 16577781959) (lf 1062960569982378058) (lf 16577781959) (lf 16577781959)) (node (lf 3309863) (lf 1098971775351783466) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10134560903) (lf 3277149) (lf 8707755016679445807160) (lf 10134560903)) (node (lf 88858040197222780681601030) (lf 8264979093723850162192) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8781650092016033906830) (lf 105013293342740) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577896691) (lf 8707691939896383438856) (lf 16577896691) (lf 16577896691))) (node (node (lf 3154255887) (lf 837759150552727568) (lf 3154255887) (lf 3154255887)) (node (lf 11142328842320922066958) (lf 102262634922008) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 14430134471) (lf 1098983322371915796) (lf 14430134471) (lf 14430134471)) (node (lf 68727329235005) (lf 882786895388770324) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1243008891726479364) (lf 1008898686447255592) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 9076653868811560468630) (lf 783718698971414568) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101206689) (lf 129749620613168) (lf 15101206689) (lf 15101206689)) (node (lf 3285391) (lf 882808885621522468) (lf 3285391) (lf 3285391))) (node (node (lf 121506840682637) (lf 16913031292) (lf 121506840682637) (lf 121506840682637)) (node (lf 1613893) (lf 131953610063926) (lf 1613893) (lf 1613893)) (node (lf 7181262891) (lf 6936606350433440595976) (lf 7181262891) (lf 7181262891)) (node (lf 3309873) (lf 882806686598234160) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 1062957271447273520) (lf 77978150488493595035746308)) (node (lf 1319063) (lf 756683904919994384) (lf 1319063) (lf 1319063)) (node (lf 1035945575865442498) (lf 9298239979323086733370) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16980484331) (lf 74770012209160) (lf 16980484331) (lf 16980484331))) (node (node (lf 92918464454791) (lf 3260781) (lf 9002947964452679057476) (lf 92918464454791)) (node (lf 26940786663433) (lf 8855446040869469945872) (lf 26940786663433) (lf 26940786663433)) (node (lf 123159329751184) (lf 882810539452432392) (lf 123159329751184) (lf 123159329751184)) (node (lf 16980549861) (lf 8117504215927661133832) (lf 16980549861) (lf 16980549861))) (node (node (lf 44531361882121) (lf 95662008287256) (lf 44531361882121) (lf 44531361882121)) (node (lf 11289920815357025861650) (lf 1135030259721961496) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9224371956933029675210) (lf 115455096930340) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445872513900345000124) (lf 7748479269057321205780) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 13745439023113) (lf 963877534855512118) (lf 13745439023113) (lf 13745439023113)) (node (lf 103916399648923) (lf 819750794525327406) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990891) (lf 1098979471933562936) (lf 1990891) (lf 1990891)) (node (lf 3227925) (lf 7231889380094826070054) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1089541) (lf 3457353) (lf 1062970465587003440) (lf 1089541)) (node (lf 2214797329) (lf 8855139796094808195088) (lf 2214797329) (lf 2214797329)) (node (lf 12175328519691862294538) (lf 123159127523406) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040911055) (lf 9002758780282980319240) (lf 16040911055) (lf 16040911055))) (node (node (lf 5033517067) (lf 3424633) (lf 5033517067) (lf 5033517067)) (node (lf 10994520702000933650442) (lf 783718697226534936) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 120410953375891) (lf 860278797688422412) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577781943) (lf 936825693676011532) (lf 16577781943) (lf 16577781943))) (node (node (lf 720655664502898824) (lf 138549404860440) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12685090965) (lf 6863008536317934354460) (lf 12685090965) (lf 12685090965)) (node (lf 16980353243) (lf 990896932522786854) (lf 16980353243) (lf 16980353243)) (node (lf 2056439) (lf 91262686642212) (lf 2056439) (lf 2056439))) (node (node (lf 12550643867) (lf 107214866939962) (lf 12550643867) (lf 12550643867)) (node (lf 1548475) (lf 117659421818926) (lf 1548475) (lf 1548475)) (node (lf 1876165) (lf 1062957277017636932) (lf 1876165) (lf 1876165)) (node (lf 3473695) (lf 7453367402570055188518) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221666949) (lf 3162451) (lf 9003001997752602951730) (lf 13221666949)) (node (lf 1466531) (lf 783705508053106704) (lf 1466531) (lf 1466531)) (node (lf 114912858300615) (lf 16107110512) (lf 114912858300615) (lf 114912858300615)) (node (lf 17248952557) (lf 6789203534629336137736) (lf 17248952557) (lf 17248952557))) (node (node (lf 1206980094170578948) (lf 3506559) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 15839232170) (lf 95665565057048) (lf 15839232170) (lf 15839232170)) (node (lf 2007189) (lf 747678908379611156) (lf 2007189) (lf 2007189)) (node (lf 16980598971) (lf 7674692288364302270476) (lf 16980598971) (lf 16980598971))) (node (node (lf 12013707411) (lf 1008895937198424092) (lf 12013707411) (lf 12013707411)) (node (lf 11437512781245968597014) (lf 123155772080156) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1827023) (lf 105015977410608) (lf 1827023) (lf 1827023)) (node (lf 8657969249) (lf 129749620228132) (lf 8657969249) (lf 8657969249))) (node (node (lf 51131384569869) (lf 14631067738) (lf 51131384569869) (lf 51131384569869)) (node (lf 1441222253529727024) (lf 9298239972726016966702) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 16175112361) (lf 1062963868517261392) (lf 16175112361) (lf 16175112361)) (node (lf 3506473) (lf 8707691958588081111082) (lf 3506473) (lf 3506473)))) (node (node (node (lf 13355835527) (lf 3375457) (lf 8707800052675719594040) (lf 13355835527)) (node (lf 100617059377319) (lf 1080943082922901520) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535523123217) (lf 115461539487826) (lf 44535523123217) (lf 44535523123217)) (node (lf 16577880275) (lf 7453331357280361742344) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301723143) (lf 10939924496) (lf 5301723143) (lf 5301723143)) (node (lf 1071961176664260774) (lf 13825064984) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14430036119) (lf 105014769303588) (lf 14430036119) (lf 14430036119)) (node (lf 114852675792889672121417788) (lf 747678905225494548) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1220755) (lf 107214061240366) (lf 1220755) (lf 1220755)) (node (lf 8120639543) (lf 100066832859176) (lf 8120639543) (lf 8120639543)) (node (lf 876645) (lf 882810542271004722) (lf 876645) (lf 876645)) (node (lf 3350935) (lf 990895278289027108) (lf 3350935) (lf 3350935))) (node (node (lf 6936696433977169445004) (lf 1080977171206242382) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11953940559313576148996) (lf 8855446061760190873654) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906726091) (lf 8707493781512778776584) (lf 15906726091) (lf 15906726091)) (node (lf 3277107) (lf 945857082320945200) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 990900775847247920) (lf 1335429)) (node (lf 1269903) (lf 9663873040) (lf 1269903) (lf 1269903)) (node (lf 44535120453701) (lf 14630469704) (lf 44535120453701) (lf 44535120453701)) (node (lf 1135039063399416036) (lf 882780298319003656) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 756683911430455428) (lf 3457393) (lf 8117504250012521594950) (lf 756683911430455428)) (node (lf 31338833158153) (lf 9298239956233342550032) (lf 31338833158153) (lf 31338833158153)) (node (lf 12470512453668972421186) (lf 936823495659749384) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2023543) (lf 9003074032256896827400) (lf 2023543) (lf 2023543))) (node (node (lf 82209907356971112272592904) (lf 102265520603160) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12550824083) (lf 6862945485923151052828) (lf 12550824083) (lf 12550824083)) (node (lf 9224371956382669815962) (lf 129749620613156) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056887) (lf 7674728321559367811092) (lf 1056887) (lf 1056887))) (node (node (lf 10330320810210796666888) (lf 1080963977066709046) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 138001260109979) (lf 8855256906177794457646) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990819) (lf 1062952873400983612) (lf 1990819) (lf 1990819)) (node (lf 3375385) (lf 846767993437683750) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630585349) (lf 3260747) (lf 8707691962986127622194) (lf 4630585349)) (node (lf 6509830161) (lf 756683907067609104) (lf 6509830161) (lf 6509830161)) (node (lf 1053962173398212802) (lf 119861129461846) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1974385) (lf 8707628889501600137224) (lf 1974385) (lf 1974385))) (node (node (lf 13624254603) (lf 3187075) (lf 13624254603) (lf 13624254603)) (node (lf 12550791339) (lf 11274616856) (lf 12550791339) (lf 12550791339)) (node (lf 1728709) (lf 882810539720867852) (lf 1728709) (lf 1728709)) (node (lf 1693423836756623476) (lf 1098955282677268492) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 936836693155233928) (lf 837759151358033948) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 103366442500244) (lf 8855256896282189807644) (lf 103366442500244) (lf 103366442500244)) (node (lf 15101304989) (lf 1098983323579875366) (lf 15101304989) (lf 15101304989)) (node (lf 2023615) (lf 936839987327189028) (lf 2023615) (lf 2023615))) (node (node (lf 12550627467) (lf 117658683621448) (lf 12550627467) (lf 12550627467)) (node (lf 16980091067) (lf 11677925422) (lf 16980091067) (lf 16980091067)) (node (lf 1892455) (lf 936857586962661446) (lf 1892455) (lf 1892455)) (node (lf 3195173) (lf 8707773021182350671910) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617319431) (lf 3293523) (lf 7674692312553558081592) (lf 2617319431)) (node (lf 1315106069256880132) (lf 7896026197850478526480) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 114912858267791) (lf 9298122896727891165262) (lf 114912858267791) (lf 114912858267791)) (node (lf 1153054011731837136) (lf 9002812823478508863496) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10537246859) (lf 107212047581200) (lf 10537246859) (lf 10537246859)) (node (lf 15839232140) (lf 12214255640) (lf 15839232140) (lf 15839232140)) (node (lf 16443285653) (lf 882786897200971796) (lf 16443285653) (lf 16443285653)) (node (lf 16846250171) (lf 8117513225325939146764) (lf 16846250171) (lf 16846250171))) (node (node (lf 12013756563) (lf 107212853674012) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 8855446047466539712540) (lf 101717107859607) (lf 101717107859607)) (node (lf 12986944728738600452128) (lf 108858027065392) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 17249050849) (lf 846777889042399268) (lf 17249050849) (lf 17249050849))) (node (node (lf 85837127663781805736280076) (lf 16107462768) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 565315) (lf 837769594302578742) (lf 565315) (lf 565315)) (node (lf 15436906664) (lf 1098993765584724050) (lf 15436906664) (lf 15436906664)) (node (lf 3260715) (lf 8117504234619358806058) (lf 3260715) (lf 3260715)))) (node (node (node (lf 7305658333200028598407) (lf 3490145) (lf 7674728343549600366652) (lf 7305658333200028598407)) (node (lf 127005875314855) (lf 119856431841296) (lf 127005875314855) (lf 127005875314855)) (node (lf 62128917192777) (lf 860268901815189512) (lf 62128917192777) (lf 62128917192777)) (node (lf 16309182643) (lf 7453367386077380771848) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745239183) (lf 963859940119330832) (lf 11745239183) (lf 11745239183)) (node (lf 3288719401) (lf 16107044888) (lf 3288719401) (lf 3288719401)) (node (lf 1794139) (lf 97862910623780) (lf 1794139) (lf 1794139)) (node (lf 139105067180253) (lf 828743699055116308) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1237015) (lf 963877534318641198) (lf 1237015) (lf 1237015)) (node (lf 8120639513) (lf 9297996775047603634216) (lf 8120639513) (lf 8120639513)) (node (lf 942183) (lf 1098976173398679602) (lf 942183) (lf 942183)) (node (lf 3260681) (lf 945863679390810148) (lf 3260681) (lf 3260681))) (node (node (lf 8117414155484147122316) (lf 1008923977362178134) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 47834058006599) (lf 9298239977124063477814) (lf 47834058006599) (lf 47834058006599)) (node (lf 16846250187) (lf 666607514862911496) (lf 16846250187) (lf 16846250187)) (node (lf 3424567) (lf 882808885621522480) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335431) (lf 3162439) (lf 1098989367538040880) (lf 1335431)) (node (lf 1564823) (lf 1008885487810838544) (lf 1564823) (lf 1564823)) (node (lf 1477224663142154308) (lf 16912449608) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 7449927727) (lf 990866690986508296) (lf 7449927727) (lf 7449927727))) (node (node (lf 1138699) (lf 3178869) (lf 9003002014245277368400) (lf 1138699)) (node (lf 10920724719606218145800) (lf 819740897712504856) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 102158438020456222074355730) (lf 990866691188293640) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147447) (lf 7674512144379207122956) (lf 8121147447) (lf 8121147447))) (node (node (lf 82209907429036952849055752) (lf 548888) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 133603213598867) (lf 6715398554930970476572) (lf 133603213598867) (lf 133603213598867)) (node (lf 68725718605853) (lf 860285396503117862) (lf 68725718605853) (lf 68725718605853)) (node (lf 974959) (lf 8707773011286746021908) (lf 974959) (lf 974959))) (node (node (lf 1946378251) (lf 1135014320695902262) (lf 1946378251) (lf 1946378251)) (node (lf 9224227824150620029082) (lf 7896044228741662457902) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852630117) (lf 909834889686761540) (lf 7852630117) (lf 7852630117)) (node (lf 3375389) (lf 945847186716229670) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483200005) (lf 3440975) (lf 7674728338052042227762) (lf 2483200005)) (node (lf 15100813457) (lf 9297915697060171284496) (lf 15100813457) (lf 15100813457)) (node (lf 8634058124478159274122) (lf 138552827412566) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129722499121) (lf 882780298319101960) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 13624369291) (lf 3416479) (lf 13624369291) (lf 13624369291)) (node (lf 15772115115) (lf 819750793317302296) (lf 15772115115) (lf 15772115115)) (node (lf 16443482323) (lf 990896930777956364) (lf 16443482323) (lf 16443482323)) (node (lf 1693423836756607032) (lf 936825693676109836) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 1812111379) (lf 10940022812) (lf 1812111379) (lf 1812111379)) (node (lf 134153036562580) (lf 8855274910680699322396) (lf 134153036562580) (lf 134153036562580)) (node (lf 1826911) (lf 860290894329774122) (lf 1826911) (lf 1826911)) (node (lf 2105473) (lf 101158828245028) (lf 2105473) (lf 2105473))) (node (node (lf 1286173) (lf 10939727944) (lf 1286173) (lf 1286173)) (node (lf 16980091037) (lf 927837188803641390) (lf 16980091037) (lf 16980091037)) (node (lf 1892551) (lf 1098987173548294214) (lf 1892551) (lf 1892551)) (node (lf 3326245) (lf 828755793683021866) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617434119) (lf 3391835) (lf 8117450199120411656248) (lf 2617434119)) (node (lf 30239724199943) (lf 9297978747454954586128) (lf 30239724199943) (lf 30239724199943)) (node (lf 8781650092566125297862) (lf 9298239994716249522262) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7852679251) (lf 7453313342881852227592) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537246853) (lf 783715955024183312) (lf 10537246853) (lf 10537246853)) (node (lf 26941189316623) (lf 100063611633688) (lf 26941189316623) (lf 26941189316623)) (node (lf 47834326425623) (lf 936830092729516052) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727732084845) (lf 9003074034455920082956) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1220629) (lf 819747502097350696) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 9298239962830412316700) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305041) (lf 115461539381296) (lf 15101305041) (lf 15101305041)) (node (lf 3187075) (lf 945857082320945188) (lf 3187075) (lf 3187075))) (node (node (lf 121506572230797) (lf 1597560) (lf 121506572230797) (lf 121506572230797)) (node (lf 1614019) (lf 100063611781174) (lf 1614019) (lf 1614019)) (node (lf 7449976939) (lf 5460866824533992112136) (lf 7449976939) (lf 7449976939)) (node (lf 3506479) (lf 945853783786012720) (lf 3506479) (lf 3506479)))) (node (node (node (lf 40133852274697) (lf 3228003) (lf 9002893916859104002108) (lf 40133852274697)) (node (lf 8486285992611741450374) (lf 138548129792016) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12396716473473078771784) (lf 860278797419986952) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 68727597867109) (lf 9002893888271801679880) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 11745222791) (lf 1080953530431176720) (lf 11745222791) (lf 11745222791)) (node (lf 3288670225) (lf 1135020364117164056) (lf 3288670225) (lf 3288670225)) (node (lf 121510733439179) (lf 107758515421220) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224653533) (lf 1062930883168043028) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 5838659591) (lf 107214061633582) (lf 5838659591) (lf 5838659591)) (node (lf 1531963) (lf 113260972589096) (lf 1531963) (lf 1531963)) (node (lf 1925349) (lf 891817741928415288) (lf 1925349) (lf 1925349)) (node (lf 3244301) (lf 936859778536783908) (lf 3244301) (lf 3244301))) (node (node (lf 778273) (lf 1135026963804553306) (lf 778273) (lf 778273)) (node (lf 98531217821735768226848834) (lf 123157785346106) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1941613) (lf 7305577260705321746440) (lf 1941613) (lf 1941613)) (node (lf 3506491) (lf 990895278289027120) (lf 3506491) (lf 3506491)))))))
set_option maxRecDepth 524288 in
private def p35149 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9f6125827c8507092c14144b387ca12ca20ac3e1082913c62a684f086bf0f141af4363878a0d8a190c24f06410b0e12682c288270f84209440f87c2103a208c3e1082110ee1f1843a887b0f8c21e45178a96145a289c54b0a2514462a585108a2b152c28a50b387c642ca2b5c5490ad5440e1e29102a3db013441c435784960d5a8f5c13723d301b413f51e783324796439879b91621e6a8f1cf510dc63d323d5c7ab0415478602083ee8f9722c43e547f791621fda8efc2b70735477603e8e3aa3b71a0c1f791d9903622928ebc14115bd47563c988a4a3a701b48e6827ea3a306e404e51cf849e1b3c3648320a39b03fc07d802c87df0f5c1f751cb8a821d4c2ac45338d9a14cc38751c9878e03dc87051c784560e9c0d081d4a38b03cc11151c38b56175a3d3c8110f4d46c611c91b0a3831b3c1ce455d8a8215728dfc5c10bad46f631286230b3546ee43988af916222ba8dcc37506ee0dbc55851b781ba07da6efd1b7039a073c6ef51b79c0a07246f645d38b82174a56fc3d7008205948c283ee95772b7c55d51b5835a035c0f751b38eaa184c38651b18a821d4c2ac913d07a546be1f185fb0b350e7e1e1839e96e71794052857b056622143edc8030fb52b7e1b9836d16e52aee56f836b157546b60348280a35717242e2873ca3530adc1ce430d84920c328d3c6cf073d46965a983a718051de64368778a347011c04c51a187c216fc20950cf8496170413e47dda19e1f728cfc0e705c90e861e183a0a33b0f0c36783a0a33706bc0fa51998476037409a42f3878e0bca8cbc2ef232b18c4316859a87d70f5c1f55193848e029415a4de59bca38ec0878eb89bcb04440898de4a323310c628851b1891432e1ed85e7219646328c7c03d2315463612380af0569462e2d083f0903721b440d5189828600fc87b90f102c91e4e4368792a30f0f5c0e590fd2266461640e879590061e528c1c5870b121b6a85bc5cb216d118e2a4848701f2118a8c0c47d0e9e18748bfc87522fb226444b8646a2f7187417e80e705c545e607b8134a2ef1d1c1e851758a821d3c23e855a8e2b037406b871500da00b21f6c3d70b420fb28b9c59f006a443a8b8c59f0dca181a8b7c5a30bca091c0529113056645b63e887b4a2d704e43c65169847e453a3f4c0af056504e645b87e8826704e41088132a2cf03e40984f33a2ce0a5c1488f32a2cf3e9c1458f589ef33de42d385a321293de67bc859f1ef5459614a828f1e65458e7a1828b1f3145860ad84b2a2bf1dd440a515d806e0fb28adc351216d456601690bd063a0d8a8abc0b7087145562a690bf005a06ac111515391921f728a8cee305163bba0e9c5410ab6074c43887a1917e1e82365c6cb0d92166a8a7c0f7026d45367a48f9d0516391213fc24b04fd452e05b843aa16f092c85b51498d9a14cc38850d78a9e040c86b5147816e10f28a2c6d1094e144a8a1c3c10e25450607b8132a27f150411c913b0ab644f6406887790f221da89dc23907a944e602590db005944de36381a9071144d61e186d70c461cf21f9c54b07861b6439e41f9809e0fca0fbc1f7041a07e288bc57b222e181a899c14102cd10162dc8061080944c605e858d0b16161c16181b3005944be145912d92f644ae04391298f6e1dd645c8774a24f18a432b51258eaa1c2a891c88d0f71448642d88c90f2d447e3718606a23b00c408780caa2371d7c40951198af6445e44488b710f944563718684a227090c01d8256a223178c301510f8486095a886c5e50c05442e1f691098c0e441e40b888d91522232882c6e50d091d9e3b388a30d09440e358818b06c520c641888b71025440631b8490a1ff20c445b87b484ab00f412385a904a943f62d2804107e143ee32786490e7943e60a18166a1ef169c12b50f587ba197c0a1849ca1e7059c878c7bb0f2322443c850ef906222dc3be50ed82f61a74875c19b21d31af4873c79d10f222ca872c6270cad438e108820f05e61cd41b250e18c520bca86fc1790d3e0d3c35e90d38fea2324455409d8d9a144a04dc09d0022026a304c3e321a50d5e2e082a306ae01c414046058c1215bc30250dd8bc6181a869c5fb018210ea003c007000a434a86dc14d0296088a86cc7e9116e227a86bc63308c543561e3863305e50bc61e382f0a14f153c31984668e2b07640f080d70446052c85347138e261c9c38a50a78496038401681d903c2429a869c66106191f262a784628edf1dbc3e450d18f8e209e4368826a19f2324449481f916e20c23afc75f103d2086003800510411f4645b87d090671d8441948558ece2152410c3810cc20c3a3f7c7670fdd1d863b08820a19b20d445488528f871f0c45c87eaa19710b4864c76b0fb1431e45c87c290730f7c2d783f285db0f1c176476b8ed620e23e9c7c311721f4a3e0c8b70f8143161ef83f2a1871fb43eac8a90fa9430643a878791321e1a85fc185031200b285ec187030600b285dc0e705f2047285cc5ab0cad42de03a828091771fe446488baa16b023c048802ca16706b40d8843ca163092c010858b050542ae108821703e925ee1218254920342ac4bd82f9120142be60c847d14d942b623b846d185d42ae17d830511c142a603690a780e2088a852c2fb060a293a851d0a3214a00c401a8e98a14b428c6f9803b1bbd428e0198039007e3782850c23907a1) (ReplayFast.packedGroup 6 0x4ac611e9264a5170f0c94552af808e461c01652ad842e04da955c79b10120f52954c6130cad481611c9204a54f06ec1cf52a5826e03d42e682830b361aac87152a387a6075c950c7a510194a7e074811aa53b495c1f751638c3603a48b152298eae48a294dc7550c26449a94cc731247106b60d581ad2169499e0d09266a52f06ac0d6802ca4cf0eac933529582f2066a949c7870f59474e04091d2a52306ac0b681f2a51f1ca43978710a51b1aa439e528b8da60e7c944c6710e7949ae0d7926aa50f01ac04a52858bf20b0a941c6d707414a063ae927f8f6a443a93ec0e70c3a458a93dc2b72472085c8ce527983420e9c0eb5277875a1d1c1e95275905a108a939c22924de49161d59244a4e3039c17c811aa4df14843a2855aa4db0adc393872b0742085c91c518185fa4602935c2b724721cc41d052698342499e362838aa4cb1d642b5526384721d4c2ae52618e8e0f4c92fc6ef1122201a417c82f10e949761378365043a438292dc85d09c9080e0718203242d496611b807f23cb15748f2819aa4af1efc40e52558122036c099525387a247f40cd5251a17a0d92927c0f10899493636c8516a49718442cd524981b6035401652478942145a922c6c5034214843a2822d0a8221bc43887f90f4222441c5838903aa075c37786ed21ee02942f286610282180c44487d102721ecc159830d0d4a187c43f524385f2039c91f52418096038291fc3d3241a046a91dc6d3247548f607a8136a47706cc18f83a2a4730adc17848c58dde1e9e3d388c4a46f08fc07c8136a46b06a4363838aa46706a427e523185860b42917c0f7233148b6034827ea32f465c2ad522b8b8209fa914c23d0a7215aa913c62701f242e48ed8464a44b06c428a522381020472910c5cb082904c610b8130a43f1b0c27e521d8b46444c90dd1230c0d47fe8ff8644a43306ec36c8514a42f0e2c15582f0a42b08ac9075213a412484640688770ab9483e3a883d2a41b1e24406520b81ee0bc2904c75307a5481e07b91f4a40b1d4c1e99203a27a156a900c5ad0bad2276407889c8f331e843cc51ffa3f215728fec79d101947ee8c38096a3f321dc44d478b8f1604728fbc0f7056e47d631482f0a3e718cc17851f189e610528efc62105c9476e2df85d6a3a704743c58646a373215440c44fb8d8613ea8d4c559232f1bbc8c5c89110e1462640688772395461e0328067044545961058880a2c7046c322878b8f1622728aec62708c9456600d8092a26716948ed512f9e8616947a8511f8e8a44562908558a21718a41774801900221ea87bc6ed0b3e1bba38ac04b0e292dce1238b72a1c70f148ac50df87ae442a865c3c7232d074e11681d2a17700d48974abb8496474a468d16522c5233e2cf9114919b169c88248cb8b3e447a464c37121bd231e1e191de917f02bc86548bd878e46a245cd1b9157522de121918891630f5c8c548a987ae4572451c041230d1fa62f387e89133084c8714879807e43da436c5a7221d2186020913284a3090c12842b1848e0ac215ac24705690ace12382b288630f6c2184811846a42ea2adc5410ab50ffe1ec83fe84db09141364269848a09a2135c24504d5099e1228266885b0f6c21642538486094a157c247055d0c3e124830e87d30f5c1f443f187ae0fc224dc3dd093510061ec840088070f64201440787b2101a24bc3dd092d127e1ee849e89330f7424c44fd8a8613f2225c54708951ea640887a8901f20444074801902220023c5c8110f15082e43c820a8f4b21e43d2484190f22102401c87910c11e2643c87888f3b21e43ce400f9006003a3dfc8030f7d1dee401877a8fe7200c3f9476990da1da2434c86d10d1212e436884a8f0721b43c1485790da215a2f4c8990bd11db644c876c912f226444b482f913220ba3e6c8990f992176458885c905b22c44164891917e22f242fc8bf10bd1fee45f87fa90ff232443f477191921dc242dc8c910b520f6464883c8ff323243fc47f591921fd2443c8911145219e448886690cb22a443248499152212241ac8a910691f9645487e48eff22a43bf48479172211a3f1c8b90fc51ece45b87b28ebb22dc3ae484f916e213a392c8cd0e49221646887249107232c3924881919e1c9243fc8c70e4917a644385e88af722042bd487d90fe15ea3d9c87d0af51ec6442857a8f5f220c2bd420b8f62082a3d6c7af04151ea63d9820a8ee71eb410547718f52082a031c77100c51db63b98062801f1db400747698ed2003a3b2c765001d1d8e3b1800e8ebb1d7400742578486167c12b44fb8a8613ea271c54509c513862a284e089cb1514272444d8a8e1132215c3db085510be1ed842e88530f6c214449d87ba12722acc5410ab1155e2a08556a3a3152c8e851cb8472472a8e0c3c3238102762a5809ca35b092c8d651af849a46ba8d3c3c3234d456e2e5915aa2eb08dc8ba513b8ea644ea8c6c5e72319455e1f19156a2c319dc8b0514787c6451a87ec3d721f9444e2d19112a2970f8c8a5440587b210120fcc3df03f145162a59144a1c30f1c87051ef809a4312177c3c705dd0bd61e382f488cf153c233450f8a96143a21fc3e3087d10e61f18438886f0f8c21b44618a9e118222fc54f08bd11962a7846486c30f141b04365878a0d921b3c3c506cd0e8e1e183a2873b0f0c1ce439b87860e6a140c24b0501)) (q (ReplayFast.packedGroup 6 0x32ec20c80e119b206fc0b453db99fa323c6a88cd50b4e00d40c9897b0f7a1e4c3bc8085020a043465b80e1037e22dc0b18da702824dc46b753d5a53a0f141e385c10506433c14282a527aa33f42d38c8f006a25ec3dd88870f7a1de46a8801b00a600449ed93df010a04149f180e0a7bf169c9ef53e383d24f861e48d90a7bf12ec6d3865f27bb0ddc34153db8b4e323c01a897b0f7a1e0c6a88cb7021a032c9ecc0a5014e35049ce8d9ea7ab0f141e385c10506006c0298011219e0a1415290dd0b4a4f4c01b93d507de4f3c40e81050f7e4f644bd8cf1021a32aa9ecc0e103d225ec9ebccfb079233c29eac0370b4a106469b8d00a7a7169463d93d1808634de69b897aa79f00dc1f7915f010d4f3616b82cd0be20b0a65dc089010a10646aa810d19754a761e283c7219e0a8c6bd83c5078e433c15182a5191633e4021828521ba35fc20c85a925394f2e32885d0a7931d3446453c789e213d29e2c5870c2d4f0e1de8616a783229c3df8252a77f05243ae53bd80864a729ddc3c3078a4ee60a78320a76f04a497052e5a1ce06623eec2fd25ca1f748cf53b58bde452a9d9c8190cc24ec64438682a75f016404453a5a74a10ea9d6c81b11614eae16182cea75302d416153a783da0b3a9d2c44108054e8e05280caa743157c249539f877a1c4294ed29d12f54e761e183c7273717ec06082c2a73316bc26883c5078e1704141801121894e5e2f3842ca72b2be49c9c36d17d14e4652382fb14f54e3e2c3843aa71b13e45a6538b8286197c24d53898bba452a9c3c54701e2082a9c2c36f14254406220810522014e0e42b87bca7031da43de537f898a15aa86ec3c5078e34962e58075050533ae2f79146999b168c887912321b913466758d2509a21334666537d812a4dee00d80e099d74ddc67553798f7e443a9bbc5a900864da68878d379a661ef2697c7b50f7a1ee440f8783111a10b406584750c0534ae05393769a47113c3044d2189fe451a68fc4e7195f01ac20a4c7f815e179c21744d19a5631fc3da81390f76221c675803f0f7a1e4c0b3816509a232bc9bc8d369a3b0eb43034caf84564da43428683075a1d1c1bb8d2307a2348440483230fee347c987830c89a333ac6578d2f0b52169c69284d11a6d31fe675803f221e16742d48d25269631fa657cceb04864de469b887926f234dc9b48ceb1a5600fc3de87bb0f26221c0b388cf195d31fe63f8ceb1a3a4ce29bccceb007e132c69285a926f21ef4887537999d616a401f8d3390360fc2657ccaf1a654dde3de8783019d4dd60269360995f072c0e68d23059632ba9b4c66126d2347a695c143028234ac9b88d1ea6e71d04464537187860f149b7c15b0cee0c829b6c5ef0c2d4dae2d7934aa6d30f0c1e286590cbe0c840ad8d2aa6cf2234300536584a24d8e3bf80caa6c316ac862535f8006001415a90c3061d4d762448136a6b70dbc1b6816523aa1a0a9acc5e523251dfe3bf87b8a6af00fc0b290f112f54d5627393538b7e10529a8c6650292126a9a7d10f0d064d3644387baa697012486253498cc21a0a68ec2951a394b9630e92e4a2bb12248ae53478d8a21fa9a2c7f510094d0e3a88235060a48fa9a0c589082612c299fc24d04960bba258c4b109e14a2633a9288a67b1b14377466b86360574335833aa67700b48e692c2a67300fc12845b58b6a47ba99bc759047e122c2b5533585e20bcc15d82730b354cce30e847b05fa191a998c69d02f61392894d12912f54cbe02b80370112457c1f5532d83761b64289518b8e8a462a995c0f301ea00b2906d20d07a94ca60d086c507114c9e3578366a64b1d4c991529f846e11cc94f5323846e11e42ae53218d4e06041a7531f8a42075a98ec17b0d3a138a739cf711ce60a54800531b86124c6633d833ca62f1484462c3ab118919064398875115e225c32086bca4d3148493488010ab1190638f8640a62b42f4016831306c54c4e18b839ea62312e42785139816a093489c530f86e205e434f834ea61b1b1430d887ea617062c27853098a362ab2983c23303354c1634e86b882ab05640aa8222a607128427a530195f6148455152ff82e607ba97ec17902f62f8297dc013003602628f2c23323c94be60d783b103dd4bde39386d30dae42e42cd529580fe4a5297ac63302061192967c181259d4bce1c592f18ff6201a904c239241148ce3639232a33729f423c8c1ca2f714e411e919a8bb708d48bd875122a620141ea45d98bb215f42ed52efa182046a8b1c74f046e458a949c0ff04f20bca084d2930235041e0d0822902120744083810d0ee61e6c0ca41098f461e7c3cd877102120652969c63325a54bb617692eb843a0d9a974c07f03354b9e36186eea5cb0bf432252e3989614845a952e1808e025296fc18306bd05b60d5816d03e1462e2ac918b0dd94b7607480e7177d4b6e25984d8a32f1d148cb52d9a39a0bca96bc3e507c6144296ac61904054b4e08182f2a5a306bc0f952cf8d4e0d323ccc79903a1496e92d883e90871ea442152cd836a088a965c7270e564b2628a92c7842e1f223d3c7a703ad23160d086c5118a075a962c79b0ee54b0e15c82f0a5831fe43b8838902ee0c241b152bf842e145295ec26f05de0bb439a821d06c94aee15b91f3820647ca95cc3f11e854ade31482f1256b0b2489352a5a54a0aa2959c7330e21) (q (ReplayFast.packedGroup 6 0x207440b8795111a34740b344638156134465593711a1a33f464c93bb1992118c67782c521ba33ec68a8cb527322292231c0ab26e2343432f84d1195633f464c93bb19920f0c1e28321002a04ec011801d0af61a14020846327a2345467584f7093a21643ca816705960eb467d53d181564dc4686865f09a232ac67e8c99277633241e183c5064204ec00e857b0d06010465a8cfb064633e49ad879106ee0592231cd0d0cbe15ec34287330432145c9ad86dd0082058c39d83c70f2221540b3849b093a06fc28f84db01c2344429e855f08c633c4684841105b6340420b8ba8a6b7206487e457b8cbe0f5c0b18245113e221c3e8884f0936127426d84f70af6451c68293d10fd115ee0b182450bba161c2bd84150b72340264cd3711a1a197c2c793d519de4d6c68a8c9927be1a1444f884f093a13dc8a38d05015e179c9ed53df8b1e4f54677816307860f1c67882cb05b633ec3738d1127be02bc6828ceb07520eb42988b20a7bf058c16d83c907520eb467c82af064a1f6466487930082059a9eec3c3078e0ea45cd4c9999323324192832927af4f5c67c53db8fa24f5467793db02c54d6e2c793d519de4dc4686865f02c617949ad800d193233241948cfb0dca1a1444f87d127b74f44159535b8b1e4f5467785e526e2343432f935b19920ca467d88a18dca1a14450888d22e14d6e9b88d0d0cbe4e6445286850b1e4f54677831b0b2a4dc4686824f02c609641e386e519f60c8c67c8cf1051a0b6c9ed935b008a31ec1548193155d4f6e9ea8cef0bca027c15993990fb14d6e0b193d519de0b6c14680410cbe00b402993990f8e4d6c13353d185b633c22b9c7c104d5134605584d10b4a33f2268c0ab26e20f0c1e28cfd1a3219b4190832d0276343466480410b4215c42b98163048a0f0c1e2866d064200741958cfb1956345486e8cef09a21e34427849b093a136c27b8ceb1a0a02bc3ae806126a63402268c167039a131c68840ab82c602ac2d485a71b660c9c195832d1af6364466a8289007e134499c87bd0f26059c0e684c71b554f2e1dd833ea6fb01149be4dd5802a008c0704d3787e2441c3014c8b851625ea055c0ab1916058c0218d3689a304ec6ea40ab9916134405593d0a733206c87e51058a8a126a6ccc2a7078a0df26c3c5ab279535e620e93ce8157058c1438cd102c60a1c0558d69064e3532055c163050e010c9b8910f1abe31ac0554c8b89a24dc40b18c6d1b4e335401f8c8b1af202ac4bd8d81850e3542055c65f02860f740b182450f6a1ef43dd884f0f26221c24d849d21f2059434186850d3a05ec361851f0346089c3a086bd21da22cc02b880304161d7405584fc9af3197c01f814302c60a244bd87bd0f761e4c44393dd02c9322e6d983270656322a69fc3c91af532d632f910489a30c9419484d1191735ec9f08d5089a30c940b1804309a2229c3df897b050e0a246a644d186524eec32c832d09a2331465a86850dce132465f44d186520c949dd858f0cb2053c1968309049e322c9cc93d509a21a146bc8d3f0dce13246a24d7982c60f141e38d811af2353c16d836f06ee2afa6c0c6590d0a012c02185950b0216240b1824510da1b9c3da87d11b320b6c1e487e91b0e36042eb81eb016e42d40704d998992358a268c4d11b320f246b453d587860f1c9d453998086058c9cc8d37851234da645c3250086322c69b5399864a4eec32c83090d061342645c16305120a2c645535f9a820b6c6a850dd87860f1c2f893a89b7f13e42174db78b120a0a6cac2531b1b448c3014d6d87024d7a639cc73006e00c465b4c73991e00f46394d5580d24b823bec77d103e10b2419c8330859336617e86029977195c2e84c77828643e4342851f093913466c6832d1ad905a620c841d1b6d058e26883c5078e4e6486782a5253a05a40b193d518ee010c01b8c7a98ef31dc6788d19066a0f2467d4c778b520f141e390cf050a0a9486e897b0f7a206c63b8d55190610644544c8d86da0ddc5ef4c778b520f141e390cf050a25ec3de881b0ef20f141e385c10506006c0298011219e0a1486e8c77191a32ec66c808903d210646ca4c8d878a0f1c86782a5191931de1e283c7219e0a9463b8c8d994a0cd41e283c7219e0a941e48c8c98ef43749ed8c771b7d4f6e86e93db08320cd46cac3c91b294f6e1e283c70b820a0c02990cf050a021c1e283c706da0be41bb8b98a7ab058c0b4929d1aa236cc19a93e08eef163c161416382d24a741e283c70b820a0c00e801b00a60044867828505460a9486e87771b3633f46478d5119aa36cc01a819302c6168c6d793d501121dd63ba87b704a14f562d6841b2796368a0b1ccfd19aa064c01a897b0f7a1e4c3bc8085020a043465b80e1037e0eec0b183371bab050c6ea4777878a0f1c86782850eee4f4e02185a91a6d37561e183c526e20c843368dd499b332ec042810501c11dde1e283c7219e0a9414290dd1a0231ec6648419006e064c9d787770f22059464cc141028633d49b88d0c82d34a741e283c70b820a0c00d80530022433c14282a521ba4f549ed85a502d2340463d8cc9083200dc0c993af22be0fba0b4c5a5008625ec3de881b02d24f4c0c98cd918ef10641f741698b4a010c4bd87bd0ef21e4c0b48105010a31dc0b281410286321c9b88c9882d31694021897b0f7a1de43c993d30112) (ReplayFast.packedGroup 6 0x1d0434d88830ff60e221c1c049009e0e0c3518149028637e2351c5a7002200bc024865f0bde17ec88787bb110e1a0c34287410f72223412185dd07ba1ed43d9884f0b0e127424d854309b61b0c20a876311961a8c2628e348d471a8c12180a522de1d7430f817f01da098c1fe876d0e491d8e71b8e85014a0ff43ae4383802200bc02780490bf617bc2ee865f18fa37cc7108e0d1c22050c2cf8247014a3a1c1c18e3905661d8c446887d91961e3e2628e1e8ec7050c32f83dd10a61e3c43e8763093643e40bf80ed04c60ff40e293fc9c73161c2ee83dd0fb21f5442b876910fa126c26d83fd1c713a1e18790c326b138e620a8e189c5f0124017804f1c12050c7118e2f1d2e4ffc9fd4e2f80923a1c7468e230486013c70481430b5e00bc00b801307be0f742f7843d09ee501c427849d0ae219649f6859b1cea0b1c71c80a51c5e1d72a03c049009e38240a1802f0f1a4ffc0b34e878092013c704802f1d0e50160538143039613e40b3878d103e213c21794038af21272a00c6510c2e161c6c353ff83963a1e2628e949c5f17042df8e2f00c23a1a697c0a70bc634ba3c0c1670f221e029fec76d0f594fee8799112a7f3197c0a181cb09f243e424e93f7909e1e326ffc4151bfd4fd63e393f390ae1fc29f8c1c921f14fbe366850ea7db0724879910ea7d717bc21d53e98b0e09fa9f3c5fb08794f961e082d6a7c7043c0998a6ca7c3157c2465101821e0342301c5e3085a4f5c8808602a7bf0b4416b93db875e0b0a9ebc0a701954f461ee814701461d729ddc10d019532d63718522885b029c2f1842c914b32d40e488a50f2643e29ccc35105011dbe3b787b0a6bf0c8c16b52a3848621648bdc7bf10f145ae42c90dd8f2a05926c0c72f0e5234ce348870c9a3f1ac49854d1d8afe15f422784131a1b006c21d4d01877245ea67dc03b006a37a2677c2bd036e0e6a3e1c149061e1f0c8874cc9807e0e040a082b50fae1f443f787b5061e15c488747c584d60c1c3f287c4995746e41f84c99850e25ea634c887061e21841d586848fe7001c9bb87f2956321fc450c8ab0d791fce00380ab02c635bc65b8cd511420d0c6bd8c6919320b2c6d78ab1007e02ac6b78141196e0b146a0910f0f7a1e4c0b38165044e1eec44387b502720e940b186610d0a233c3f94c998b4e2ac2634cd6f02c633544508141007e3644634910f0ade15c42d18daf21ba35041c09339061e096c3f687d5056131a66c88d6f19aa050401f87bd0f26059c0e68dab098e0cf2450c1631b02050401f8adf1b6622846c8825102821ed43de81390f260c340b38665039a369c25f8daa914300fc0a08163114209a256fc5a70cc225ec18687c382721ed2134cadf0f6a25ec2b8856d061a1f0c1344adf8f8204e49dd4ab1866236ca450c2c526bd227e3b88804910308ac95147f3861a0c3c1a1838303ae4a848bb47c782921f1a3edc5a90086443a3e3c665093909869c3888084bf058c12283c3078e098412f87b10eba177404f82c289a318dc2e84463801a0c3a007c80f1169001e0558cfd1956001c0078cfb19f233d42688cc9066634642d2866108c633bc86e93d51a2a1774450457b910e223a231ccf9066634642d28cfb08c60e04330830f0fe21fb409c88570faa227c34286e50dce3454688918d1a0a33ac27b84ff093a3432268ccf5042608640af833d09a2131c0f944d58e9a0f52268c14119f6058c1e183c709a233bc1c084d50cca343467882db0af62c823cfc5ff059d135667d814109a233bc1c08041061e1fc43f9879309aa059c686857b839a12fc68844d1a1ba4f5468a85dd0b42134226accfb103a216424e84d50af622c468a457b89ee1c0c6758d1109f2341226ac16307860f1c4588d1521ba33bc678838105b62e9c1d68b20801f02ac67e800719f233d419783311992346433085a500820e941eb8cab18d2058c16582c51a2a33bc67885e505b615ec467800f103a0fc2007c14102c61e543ed87f3001e059c0b282b1061a0684113817909a915ee0208d33114913563b8879f03ad003e12280a900b6003a261cb31074e2f4a003ccf502c60d0c65587330432001c2b885a10b4a345468c857b06ee1f1c66484c31a1a13540a48d110a260c3467587f11a0a215c27c849c8f8f0504020816522d60c322bdd0dd19de15ec1c082cb19f515ee1e183c517ad001e67a857b1992001c231c14909763432003ccc91956001c3e3816306861984231400782c60d0c00084cf1a32001c3f590c719e20a3413382db079233bc1628cfa8f8f133c68c457b99ea32ac9cc8cab1a3a3434020814102c60d0c678828d156201142bd8d090f8e3264029806b1a02105c2dc83ef04da1dbc40e47c795be105c68085bf1a3d15ee655816306862ac40228d1d1a1a01040a0857b193205943c68139061a198425c8d188af72ac4022816319e20a340208053003601ac68085b904da1f1c3c9857a9563058c678828d06d209641e28c7b05522ac29ccccf502c60d0c1b48259078a4e640948cf118f60aa41468ab183262ac29ddc2690aee0c329ccccf11a1233d40b183430e761cb41e293991a2a195c31f8be6a733057c1b482cb066d3476020814102c60d0c3328463861a34cc3f840ab8156118c68c832706564f5a64cc193012a31ea2bdc16702ca06fc0c980e1025231ea268c04107e2)))) (q (q (ReplayFast.packedGroup 6 0x167c4525101806244023eec61d0fb9458e23a9162a63f08b498f5295845e4a52921c2352485496623c9258a80b16eca0252ef845a4bba8fcc23723f1508e01d897aa84300fc4bd53f180724fc2a0ac03d07e1176e18285daa4d70ed49355271846a49c2744c5a91d114fb61529414a653061c9f653098d624c2267dc04319f512c635484b0a4ef0eac994526f845649da8c7c22d24dd45761eb918e8fd3091c3f44879848621e2850c753214126c607c915c92b3083410b8134926f24dc4d883a712b124de1d483ad126d507e0898de0a83b250c235893aa837005c00c91bca83302942f282b2a82f01ac8d154158b5a46faa09c5bb0b7a1cf2a06c53128190d3634f834ca82314b4958540f816a02c4178540d8942502e0d88512a8131cd439886792379501e2c585830ba14d0600e8185268150162f585ab0b35500e153809aa7ff170c20953fd80de088a9fdd3fb14f211bc61753fb88f211ac53953f9a7f211e423b8a7aa7f329e423d8c48a7db09d41b25379847603d41115359864a0c8c0f95129a25202129a6c16305160a1c641454f8a9e03e4111530b84620662984c4b926154bbe28e8558a59b08ac11a8231141949fe4328852a4f3186c3d852218c56166a90bc56b041a084428a87310f9147e617e80e708fa4bbc8ba513f8ea644fa8eac72b0e621c2a2a5c54b2599464e11f848b02694626367831107660e7c10a835ea2fb067410b921683ab08b40ea517b845649e28b7c36f06da2c328b6c74b26094586330830ca1e700fc879897aa26f216c455461f89f2500c30f50f1848621e48b687e8904f209c3de50dda1e23a3285dd34d12f53a3601f81649d13010c1f74e8785b61f12742c05721753a0e06182d09d0305241874e538886100a71cc81f085938d611c875323120f52421c84308951d961ed8e0302921d92717c069013138368fc86449c0713e43e3440380c216e42014c698cbe31a487c476590aa1d92700c2330e9615646ffd1bb0d7911260df84489bf321743b94df78cc21a126fac37921d936fe2a4854d09e920d62f1885310aa20d440c842f000622c269bc7671031137e2c784b289bb437440e44498dba14f2223c4df09ba112422391649a5f11c457b4889860a2222634d1d50d092c261b18365062a2a9613b859a9197146c57d40ed81da232c58285211611232e28e851f161d1da63b484d8918747bc09748c187821c42444c7510c3608d423a887d87aa1ec68be880a8f1f0b6c135476d8cc205041f78813103a206409c879518d11da61f291608ec717bc21b472580d61042378c7450de11b1e34e874d06ee1a8e1ea8663901213f645786bc87fb1b640dd83a087f7178c0e2c5a11a6d051e33186c5061d04c603a922081df0ecc8d340ed954a4c245534063841a04c2027ce2f00c603bc024804f1be6050c32f802f002603b470d843d09ee127442c8795028d03b6024804f1be600bc0764147a1f2072c3c740ef80c638bc0a380ef038a169c32f8049005e004c88993fb0f6a1ef43dc81cb103e213c3c1888d093a13dc21e84c51d12180c6978e8e838b00bc0a38e2f0b4e03bc9f682430cbe0f7443c88b70f6a1ef43dd884f0f26221c24e849b21f21a14341854302f607140e081cb0e821b0c34e86ef1182230c42e880309ca13f4053876900ba082a1fcc06104d503be0a38e2f0b4e018c32f8049009e00bc009910f0f6a213c24e84f7087a380427c80ee87074de442c42638b824e620a3c0631c5e197c2d3802f009e01240a1910f0f76221c34286dd0f7a1e0c00685af098a38143718e070c2e19446fb8e030222032a031ce2f0092013c01785dd028e018c0a18df31c0221b43da881f0c3e03be2628e0480c738bc0a3865f0092013c017801100c637cc70082430b4e029c93f85870bba0f7442787b30eba126c26d83fd1bfd018e7178147009200bc0778e2f0b4e018c124865f005e21e445b87b50f7a1eec09c884f0f26221c186849b21f21a143418371038a05fe3a090ec80c701240318263070645ec1c185a70092018c13181470b0e177432f802f00220f7442c87b10936136c20a817f07fa0fec1fc88790b0e1ed43ae8c13014e18ac22f8d871d1505fe008858709b610540a38049005e3a04a02817e870701240a385dd0cbe386c1c18853106a1e3c30fc0a71b7d0e0e024849d09f21e3a131c243048e38842f88e0c80c7051c024802f00c6090c07740638b3e177432f83dd04c6018c3d94263805e051c02487b510f203be70d80eda80a1e3a031c063005e167c45281470b0e197c024801107ba213c24e849b09b6105407680ef0eba0ff474093f902ff131474140ef814e394c7378e331d020e341fc8bfa81db150c40f91370d8e06a43ff880301da1d740538e1b09fa072c9fd40ed82fe0ff470c8e8127f610b40e280ef0415018e017859f114a177432f83dd048e03b403187b281db091c2ee87b510f203b2031c0a5048e1f448c980630565051e2ee865f0092013c017801107ba17bc2fd83830612051c6f98e211c1a050c2cf8247014a229471c9193056603b403187b281db0124444887c80c70f74427875d093a126c0bf80ed04c60ff489b87fb00c5051e1c18309005e013c02485fb0bde177432f83dd0486169c351910f0286051c3da87bb18f2381c6fa87d10f66221c466916f23261a14341861f0d8a) (ReplayFast.packedGroup 6 0x188c312859b2a6e0c6c924541d849e166c18e9248a3ab189c39a9481262255548ea824d04960b3c15483a506d2274ca259445283a1484a6e5555aa4613d2a7fc20f29fd548e39a84f12a460f948de53abaaa6173c313862301aa18941f093ff081e01d400f859b0552538c18c83232755554e3268132aaa30934168554f98360bec5d4554d8bea0b42aa5c5ab29d52cae59582fb16b9552639d87310e721caca0994eb0afe18d2603c1a30342301a2c8c46b1369162e2c58590aa7b1cec39887390e5654f2aa3c5f30875551663082fb1791550e29e84d8aa831cc439591b3098e1c429a0c735268154fe05980b1044552b6037841289cb1a741fb94ad09c954f68d58282a55b083495640ef862203bca9dc21506c543c687884f4aa730c64a715311a62213d29a0c4f107ca4d02a76c4a309e94d06313873b0e721cd48de90bf268253b2a9bc4c7096a5022a9ac377297954ce29b9336aa6314d499b54fb841e53eaa97c3772a0d22ee45d933caa5b05dc1b3552ba68e21ba972d2e50d7954a645089ccaa4f151c9a35525845a0684a5888010709548e25184f0aa4302640228134a8cf18a4a33551f876250de18c9436aa3b0c6433c551b86e246eaa8cc6930e1937fea65869d1bfd545e28c84d8a5db0934125824f25d95456125824f06cd19de39a93292206062c9ff867709e1544e3988735062a19e425d833aaa2321044064e2d9c5a0a5479b54618b865182a87d1bd003e104a869d0d301a1543612582a8895b12b433c550b8b12163c31a55098e9a2282a83c69d0462198e3a683ad0cc645daa82c20f0ad5540e2a38179020d4a9e18c92a6aa030d8c1b0818704fd522ea458772a9ff087409b54fd850e3bc2a7dc21d026946ee11994cb237653d2a7cc74b04661504a65944b23ce21bc0e18770a9ef0c24a7154f58e960342a79c283055116462c88634a9e30c441cf54ef8496093c1b054eda656088aa75c5bb0ba148863179220a99f08bca6754e986320e7a92dc46f24b5230629c88c0a9cf439c98554b3835e03ba450c8a12965539645784e30cf64c12a71c7310e6a128c3468678a9c3129c2874677849e0f9433b859aa59f0c541b146a7808a0262271c6a703021cc439a885d0fee138a450c69d0e2f216c45046bf849a092ca1a44e389c64b3c24a83090cf11aee35f87170d75537e34e86bca9bb307c2358c34a4b7060492d4df98d3a0982622cc3317d230f45a98c450a8e03c40bc86a7289a089c0d18df8a9b72bac2358aeea9b31b141c3545386ee514a92dc3f70d4e496aa68d4d109e947963a291e4a9af0eb4a3c54d5828643caa69c4b709e153462508d1ea3d748b48f554cf80fe4482a66d2e50d71532e3a5855ca9930c4488154c783160d9aa62c4b50a2d530e0d0820aa9830c8419d54bf86220cf292dd25b0899526e0bc949aa8a306cca28839e97eb0ddc1b68bf4a24305eca599121033552f629083ad288952ee1bd833ea9730dbc06854b382f652caa5bc21506cd52d60bc834ca4071d4c90190a0a9670fdc34e84e4915b224445654b18e9e15723ccc2270f320662a57c55f0e1d52b6102844ca95711aca2554a980860fc2a53c69f06e21af2a52d2c50331528e3a991e4a943055c111549d81f25272a4fc69f02f243aaa4ec0b3016e153ca348460a9371d4c92950f1897613c274bc5b9080d381e74b90f11c0d52660cd90e70d71525e0c58364a92b1d244645493808625ea2b9c5730f69524600e8094a6cf4d9c3dc548f846e1574860811687f316e41fc5065a0b6398420c9064a91b08ac1d69176a8cb04bca32813290bf217c40352e780761dfc9d150ff8076000c3bfc77f12f51e9e0d187a725cd10be87f842e9a671cc43958d32832b05e40ca548b8fee0d32a44c41301fe0bb2a43d47300ea18cc9ff548595d60ddc60e548389b613d2a40c4f5096a13c2a3fc157067551f60d990b4a8f70e3419d54798e9a494aa3bc0710501382e14c828d1c15494e1189252a8eb019c278547380ea09faa38d15f011943a634f90e9252951be02b93cea89f03eca2753458e9a08c49a2546d846251527bece1d1efa3dd2a35d445161551a603984ef0829519e319848ca8cb08fc2465443846211aca21546380d2019c1b3545b8e9608cc2ae47d39eb2516c709426b8fa609aaa30c45500ea104aa2fc241044550c6279840ea4eb004ca18483fa4ea20fa7bec4191ef951761949102a68b4c3c9a283d0a8b710647ad482f905e15726bcc1131af151660198e16a8af22ac45a87f5101e0d3c0fd83d089fb1d2c27e54558cc60f42a29c231288551460a98222a89f02d417651e7a3ce1572a26c3f709c9512e11c9442a8931f443f45447843a04baa22d1cb227a4282a21c75324224282a20c179261550fe0aa84b289fb37fc2ae40cd819a1572068c69f0d790336439869f09f9000e0688003019950f603591a0a877457c4545439a3761572a1bc1af073d2ac634f8ab0a86b03dc1765433814e1d92a18c01b012950be1068217025d50b611d81eea85711448a5542980d6104aa13c66102820c3a067c167001a033aa12c14122c14e662c0857d06a24e6400e83208e2b092c38a527988f649e23b2c2490ec936562d18d948f8719943e1533ba67e4cea99ad19526694bde39892f6a4fb0bf493e523f846a48fa871c59521c5437e2d090de914b)) (q (ReplayFast.packedGroup 6 0xdbc48a499f8b32267c57a4a05875e4a9a4cfc0cd0b322be4313874b0472536c2ae8873115e267a4f8c3bd05ad267e0688ad68b330334398873b0e721cd487d85989317262c4a7895125dd262e313898b2a464bbc0bb94d7140d262e50283ad131516664f88377070e03344f89341011e189c9ff80790b9e4e4c27a85992a4605dc3a6823128f2066c1d2879d2a8222cca5c8935075a267a9c9c5cf0c4e048409380d5011e4ffc048807928a20e949c984f513664bba9c9c62709ea4bbc4c5d47902f2264ca21898a93e30e1c4f880cc93370db44cd49f1a72627c29edc36d133127c64f89341aaa2023c31393ff0c9a173c988d4fb2aa927c6047862727fe024406a81270242173c4ef9451074a307431384f525de27c4a218a02a5df42fca9140cdaa960332952c0610f8933be1d7831119dd49a62d88616a48f1a2c18a83388b171cec39c8153294103362c591c501992306398872b118147161dd82d6966f1cec39c9567032e4712583c1b728f92c0e11f80f9090e04d2066c0cd047e162c16882d7075e559c079955b02692afe3a883d0905f0d8c1508366832f02f4ab340cd8b160e1c047873105a20b5c15583a5077a0ebcab3939b01e602f40cb80cd105e55243178abf08c210543a6924706ee4a945548ae5160e2c4c0d086c5071620049774abfaaea1cec39c861908d204b4111818b160520be1c3858b05ae0ef41d280cd032e0b441d79567017a03cc03c873528d620bc09a822528f20814100820702f22cdc1bd8abf1812318cac586c516574b044024abf98a252f45a8482f80f21cec39c812d044605dca3c40cd8b160b44066819705ae0ebcab380f327362afc09a8225041e0da41c38735054a20bc1b2957f25492afe0668387032e162c16882d7075e559c05e80f30e761ce4096822326820f34abf40cd8b160b4416b83af2ace03cc0668135041e08941d283870e6a2afc15283652a852afe1538386819b065c2c582d105ae0ebcab380bd01e60e941c380790e761ce4234812d044605dc06683cd831613d2066c74928f24a9455f82390199065e2c582d7075e0ef41d282d10556551459582392ad6065c6068c65079a49a20cbd5450b160b4415582d7074a0ef41d7956b06d208e45959567017a03cc9cd8197026a083c417c74f06d20e1c03c8735054a55241b2846126220fd423b882f0845065e1c395450e9e4f6c03c873b0e7211a4096855d044621cc0bb879b032e057cab1833b06125494601556baa8a2cacab5956ca8ff093c0ab90b4a8a30b3ca28824d2169162e1c381290b16048409380d50e761cc439c872b282653ac15395492ac6561c2bf85850ad642d486d958928fd562e3a683d0ab1351a42308529228d162e1f0858aab0f0e1c090812701aa1cec39c94eb054e501cab18585216a436cac3947fa8fe088aac3c18509e9514639d87310e720b3ca289566ab0b0ea459d52e3a5c6314a1c3c3870e761cc439c873521f6552c1c3434982f20d22ac1c2fb176d2fde2548516966f2fdc59b94bd17dd550e17d8bb728aa1a7caa1458b87c6162cac0c0f908c155fe1b895428e2f1a7438b931ca8ab1d34a2a557d85f608c41158a9caaf703d403b55798e620b141cf9566aaef00d4896557597ea4f6c56ec36f15b951b63a6946ca25700d48958250aae701c4a9e557198a214845a8556988ee55a2ab7c731059e4c4cab3556daa8a2caca5e8c64aad70beca5e8bd0aab34d145f7546ba54a4c04a354b0387962c0a988d31106da5562a95d32926292c0e1e68377254a2c0c5898ae50a82157434e952aaad30bec5d955678bea0b0aab2c3bd1a6653aaab1c5ad29d555862d794eaaabf08ec06e812eaabb170c2075447841e511a9edd3db162127d600f801b002209d485e8076870f27d439d8387047e5574a7f92ad0a9e5522aaec38713ea556e2439548aab30bec5c74abf85f62afaaa1c2fb17214f6e17d8acea6230bec56144eb845608c455482fb15390e1e39a84f5070e0354988862b01f24f6c27594ff08c213c4250843c89d74f6c988838701aa036c06e84f513ea1cec095954309d612e425284a10976153c0de83af059e0e4c19e55438e6a13c4a7594070b0a42fa9edd3110c560e1c06a80db01ba13d44fa873107c2116422a840b09ce4ab428b94eb23da16b42c2802d27b60ef40b79542a7b71cc439582cf0e1a0b0c29e839f029e1362988c9f52a9143c603a93fe870f27d43988735026650bc23482d105ae0aac2fa83a52a9203e422a8451025e0894107823b26225204878851527b60af41c3836906760c24aac954506ee4a92aacc3cd0aba21bc3fc93ab06ee2cac6038385181a2e9617d8ba4a7572bdc9a0c2fb15890e1ea2595450e9a0f444048805115e1fe406886bd0e362f941bd833b06120e1c5ff52a596160bec5654bdb82f605e45ed51d5877a1a2c8d950e3a652438a4fad5530c4e188c06a80db01ba19342e793ab29fe475411f8137042e27d4154824b254a4d04a98892113be0ddc4f589b4aa530ddc4ef49f5aaa6193406e85cf275653fc8ea823f026e03d499b862706d20dec2799531131e555c126891d059e08c41d2898d13b5263e49089df0462263caac89eb8e9a54a44a289eb2a0e27d24c6c74d07a2202445780d10d7a1a744c65559927a0eb44e2498f8e9a0f4440488af01a21af434e898eaaaf) (q (ReplayFast.packedGroup 6 0x2706118945526160e940af833e9373018474b496d8d1a544a47bc4eb11ee25b44c584f492db03344b689c306ee26da4bec045012925b647b84eb0186033427a898b138626dc4cf897d12d9262e2dd85cf0c46189c33b496d89d60334ab089c527f2124c9c948f789d603344b689c3136e0ddc066899f136e270c06188f712fb2b3c1c3496d89ea16ec2e7862712da0aa493a804528520254010801f25dd25b6313824b21e255ccaaa48f7819a270c4db899f138a4fe48dd88db968e296a38bc71706ee4e1238bca2306da2972275c8db0e2e13ac311864d0b9e19241b485bb018603343988a6f11ea0be42ca83e1122225b44bc48f58a6e4ac246dc4eb0c461c5c2e786490b76033439888f114dd1c5e46d84f30e2d23ae17c897e8e2f236c275864d0b9e192406180cd11ea0b3c47583a50c4e0da4066861906f60c8c198893d11ee1c5c00c802701c11c5e3959537281215ac24a82250e2e0be453594548e2f1cac2b582250e9a0be4a2a87170d3e2e4a47bc2f925ba2e645d68bbf24b62f12475c62706d223b447591bd074a189c1b487310e560dec19183bd066254dca04856b094e089447b8923144523de1bd836911ee248e3a6958b001e26e247bca311532293c5418a8d0a3e2812475c8d511ee23aa47ac0b5144e19342e7892291db23e447a890511da542446b49238c464ea405a824d0e5646f418c9579123354dc106856a91b713ac31385cf06d216ec06180cd09ea236c1d2837b06460ef45e194e312320f84a87491989ea24644918929124e46f2491ca212836248c8de8027131625ba491c025131626ea48cc62712da24645e391bc9233248ca55891892db25b4aaa91bd02ee25bc56789c092db25f456782f912d925f617c897c97870e94313836906460ef4a718bcd178646f447a88ed2886235a5e6c8fb11fa46f25e1c907297a236246dc4eb09ea173c32483690186033439a9541059e02d45e183e507c2006468f84f111b605dc4e0896f13162f1e17c891093172b3c03f898a92df0be44b749c193d628844e0919b00fe528a5e1c623275209342e795392379236e31193a9016a093431385cf06d255540bb82152af20c648de88fd11ea238448288ed11b6235c078846b29f12cde17d88fe89d70a8c15385bb2a92501c2e8954b0b0a2cdc2754bab85f22e5a5a3c2fb14812cde06b80df0c561cc41dd82cf275206bc1cf956f005a2cdc27a823d0a6e4d6259bc101217e198e205807689d7552c27580cd06d20dec4db82f90cc52b3e3a5807f08f24964102948e94df0eec53782ce959311f4543c2f91769294652882fb152d29be12693a9286e166a535c69d1591289e00c80e0940b0da41bd91d514ba2a640bc83ad22ee20343d2938722f6068c5358a0515190e1e18283868cc703344e19565060a2eac5cb8b29179e1d3403f817928a113ae06689c306d20decab28a2705f6296c5178a9709d6198a513ca4d144e2904528957d0cc71a7c33149c5938a29ba4f4ca8f150e29224cfc9e9133d2a3e17c8a8e93d30c144f44a8f860a2f0a4cfc99f151d2a1e17d8a86952b0be45654a2185f22f224f5c2f9159d27a617c8bc6938b0bec52249c39386429417c8bcc9387429454a49b7936e0c1417d8a1093731af4068869d14ad26de51082f91599267e17d8a4a931f1a7ca2a498d816a038249ec017004a0382481c5e521bd23de48188f72a1223ca49dc3150cf11666008937a870f0be45d5431d8cc23a02066c31d019a0e1c49d80dd0b32023c31393ff127a173ca7d9522927b037432591c4927754cc27a4599849a0eec1664591877605ac0f744e393aa16444e4431d863a24741c380cd0b320c7449093370122173c11f808f2a6e46f4a3589e92a6d0c7606685990b9e4cdc1c3873509c624ec1b494ef127a464c079831c927b1cd42718387019a166449d836929de4cdc2e780d5063b54a418e493b8c4e1894311808f0b9e267ca98933700f226344c7893d127654dc18e941d01e6464a49dc9b702f624ea49ec9b902f624f24c7c98d0c4e188c99b86250916173c4cf95310e6a263c8c994fb01e627ac4e1498f8c4e189431185cf133e01e406a89eb131e0c724c6d3370916173c39a898d232653ec07989df1387545418ed537237a0c7485a498d8c464cdc312808f0b9e131c25a89df283a276ca0444e38b3213cc271493b9276535c4e1493d938a535c49e44e389c60ddc0668599070e138c398873b0e721cd42459337047e54c487d898c937f029c9b1498f937e08c489089ca931b173c313808f131e4d041d2898d2a6e27a4a7d82d1071a2cda4f4c1210b1649224c6c231131926fe4f489432a0e27ca271c59909e603342cc85cf266e189c1c38091011e14a426393db188a27044df8bdf175a2d1c6108bdb184a30a48de82270a8e03c427181a30ee54f6e99b84c9098e173c1b493db13360cecaab91bd28d70c6c9959192988b03342cc93370a52189c6228bb6a8a30eb49295393a0b64ddc7ae5311a9b62bd2173c0f105cd166606685990c4e188c31285cf09ea267e1bd86768b3303344cf8387011e173c32687310e761ce439a90fb0b32189c9ff8af9122a4d041d283bd075e2b4c54f81a126220dbc56d53118c4e1d2c11c94db2602156c43887a103ae030caa89310953f0dbc54f4ad386de2b4a9a0c2d701aa049c0909450922b) (ReplayFast.packedGroup 6 0x286615b83b7059d285659c836d1555284e2c5832093830adc1d782ce9003463c4009266933745bc5f8498b95ce0db45eb492d836a2fda487c5b9254924064cd892c91db23b41d483ad168123b65b083a7182123ae476833e91d32c5446bc36d17f11ce65358a7c8cef0f048a444eb9cd2043476641978e9650e48b641078e761ce42fa82c3032e02e411140cd819a041c27583bb14a1033627580cd020e189630989f08897003c35d40cd8896033417c8ac4819b03342258a0d144a0eb49668a23020e23a43138a190a8e1d0450888d511ae189431186190e6a173c1bd88eb0b364b3c33b8a1502ee286c0d086c51bf123a606681070c4e28642a38a230e82235446b861914261c5c34f958b100a21fc9a386c3142a287431286230e62173c1d78a2c8897112c47482f9164523a6066844b14552396765810d1cc1112e22589c11202041c27588e1044e0ddc17c83ad22ee2024402897312e21fe4457885d0e82173c30c88e5075e23a42a3890f268e1a7448cc4f3175d243e31286230b3622bc42e84f3173e2f14a728315171923a63a08627173a13cc93b8bbb06122f12472c2d7059a192c155891924ce2e6a470c2f91771237e12682cc8897033408389c1089611a42e7890f075a089c48086250c4613ac39a837722ee2014533854711ca0ebc46f88e911c2166c510837b062a262a510c22706ee45dc40287f90e82033430c8a2114ae294a510c22717bd239606684eb1382243c1d6822706ee45dc40287f9059a0aac9338a6109d60b341268107019a270422584690b9e243c1d682271202288448c8bdf11c9246631286230e621cac2cd831912320e7a487c0cd14fd112e4e08107019a29fc1d68a6706ee041c2e780cd020e0a14275822714a20ebc46f85470e82189431186370c321cd48bb8809101a201442e88af10821fe422588e111d2166c4878a4906f60c549679103178a05dca618a6494931fe43a082270c3229246148a57a68e49dc34e830929c6295a524cbdf14a5243e1838a430fc2512493348e98c925542470c22711c223a40d086c51852243c47248df8a8e1d04113861901e2238446f8a4306ee45dc8de86c5100a21fc3fc869d24ee53dc5244a678c4e29ca526c06104d924360c78770920324044868a951202243452681070c4e27042758ac90e6a08bc5e1837705f22c9c5d08bbd075a0684362854722ee2034402820b02f22e54487c37b2581243627581071382240456486270c6e1d2c11c8a67179e0be454e890d121e2b045638521248a11cc2ad4a67938213ac08389011592189c1bb82f9150252f45908b250752299a540cb2d174e2f041d38a6788e6514a526c2f9179528b6953859a920327040838627019a186439a8acf1202287c5258a93145a299c54092cd06ee28a45e381a10d8a151c078917706f62caa480cacf1382041c31380cd0e6a1d2c11c8a4d141a284450a8a25143228a407886c5034214842a089012979293653f837714992b3e08384eb15930ebc528c64905ad2936a5e8a2a94430dec47549c194d62702480c55906d21c5c960886e820f13ac0668107138626dc5108a4d078224044cf823d1a0214e40fa8197059924061178ac9299621cc457874b078224048e282cd049a2944a5388da949b29340834a5186f6491ca024a4d89d647142d58b92945f05cc0fb42dd8b022e4a083cbdb09d603344808a2f019a26dc16e8bdb019a270c2758305020e2e624f4c7412229041e1bd88eb045e240439a837705f22ca45d183ad22ee20143fc9277188a0c240af910306c627a40bb8545020d0b76066890117b613ac16e8a2f8e6a0dec1de82d729de2b3ca0242dd819a26dc5ed8a51019a08c44e1874d06f623ac5148d33145e2934534837722ee4bc40d086c50c321cd493b926706120b74881836313d205dc2a2869d22c934ce0668baa988b1cd41bd94ef24ee499c18482ab06c20cec16882770d2a1a342f5859a98531fd43fc930f05b6499a45dc8bb24cd2f6e0668bdb074a30964db823113862f7c46d4c218a6a1c3a5efc69f06e251525edc4eb2a960b5a541c68b0679236e54188da979f0be45684bcd952a287a5e3c74d15022a4c52c8a670462151c34f83a9268e2014ac54bc5a63a4c1424a867b28112f0e07480e717792efe02280e0975b0be45d94a2987520eb45144bab85f6291a567c315159d2e6617c8bce972717ac30b4b47875e0e82567c68d06712a3e30a859a95070c145d54a6f8b1600b24f5c9eb144529ae17c8bb6944f1cc48ea8613140a46f24c6c74b1bfd262e39a94ef0e560d8ca9b950492eb14ac385496f9cd21064831496da95a13c2488d3fb14d923de4c682ce91db0ebca6048eb8e621cd41d783112a760e7a275c4eb0e6a23dc2e7862711da289ca77898b12da46f44b788eb05f224444ba897714b70ddca674a2791ee188c2e7864909d616ec0668a26931f1a7c1b7945491db23dc31185cf0c9213ac2dd80cd0e62270447688d711aa29bc8de8a0d259a475451283ad12da1c5c4c78a1291db23dc4e086270b9e192427585bb019a1cd452d94ef131625b48de837711d9296e3118a278e62296c5378a2694b70084858897d0551289e2cc937d29e527060668a7c91ef23dc27580cd138626dcab18a2106ee1d344e084f3151d2886066939093831a740bd86bd21ce2702502c3bd1a65))))) (q (q (q (ReplayFast.packedGroup 6 0x205c2404c719ad625ac66381111a36011c02185a90a8e150420b8dc1282e01aca1e8285054a025458180f912f643543de884b2ad2120a4b5cd6b008e31c429f8469277a105c6e0941707c201aca1e85bf28d232bc15282a7012a03e49a08d3921aa363c093949d2272436c1118d49216a51fc16d896b068635da9decd1b0b52151c2a08e8929f22054423848106064ef2a7cc5470a8253e2a91c1131ad50ad620e81a5899a36d2056c7d1015a0ad40d2875c861b19941864c998b523262a45c031010d44b601a80e1020a44b2901c74f0ab5244611c9202827b04fc09e8141291511ce4888c1908e6304a925c60d249537d6117807d1be94f9e06093e6aa3f122407b90e12a2701d4a8955158eb2189c2b5821108c942a68548282aa27172c209550f8b0e15fc2eb534f8b4e4d3aa82c6092a0a10ea337c6730cde1cf2a84c6a90e7a19cc2785507a7d61824a82c0fb05e153e6744881708fd53de8d085bf295a01d487054f38b820a02a72c2270452285aa71caeb14da01f45bc48179092205a333c6690cce1cf2a51c2a3237d4fce330814922c24fcc24d522385fe08d42379222951705ac0b891cc94cb2a2c1d48a64a3bf03c48ef52b5a40e1d6424592b52945536e335871f0d79535e2d585d0959f1d4411c8477159d534e1ea820510121e6c97454cb846a0db49559294951f183c54746458c3611d4322411d846a0472906c21d08c943be9eb90ef08590476906811ca9870c145ad52e9845e4ba28fed1fd16b553063a794c08d6f1d2423e94c110e621d445788970d6e1c7c32354c1846e11f42ae54b586ee44ea046c0250879022e0f880c30fe5000604680010115528e07b91928b8f171c39e547da8261742834d47d0bb127162e082a8870f0e1c4e2496f92de41a2a50c4192021525e7f88ff30dc63fd2a47c13105e618ccaae5487a67e00b48e6806905e549e600b801f012d226e11a9018912b08d41e94841846a1d4493c83d28cd71d2432344e58c361d24323889511362174272411ba41a046a2cac5950cd5139642084e48cd7165c335802ca8fb0aa4a3ac5c10ba151ce2c494aca8e30cfc19b866d064151ae23a9342a85b105403787c88b23084410b80dd285a16440b8932aa8a30c0430d846d0c8d512629d871295b71d2423b8ada85a7030c1695443877a1c4aa1cc74d286f08e4567542b8e621c9c32b541d8b9a173c365541b8b5250060a193568eeb04343ba8084a7ff16fc2ea53db84860a2c02b9381a70209429cbc2a30bb14e4e14a9362a083050c0a09040962f0ea458b53858b66185a8eac0c127364c4c0164b5f87522d7a452c03911492d1e15e8b46978b1d5c5e24b998bfe2e62364c6c923a94dee324954aa6cb0dc4a5a524f8c42493a9b1c5a328454d66369951ea6831ac4a4b53058b9651ca258c5f3285506160c284b0888f151c22348438a8e210a977c5ab2801474e23d91d2a5bb01aca3a45c58b8a521a967c7090e060cfa952c30105f62da272ace5506ea4a92953c23f0ad54a961b98af8a4b7005400e8098a4b316ec2d785d4a4af04a416b5213853e1f2c40450ada15a2c628ddcc01074e2d42856c3a716e911ae8dd90ad08d630c250eca1d2329484603593fea3ff3d247209008a37742b4624519b8b664d2a6fcc0691bf145be291916d90ca205a5cbcb9716852d1e0db8b468c97192c0995149877a46ca445c84711161812897c0f7025d44861d38bfea22b171413e4bd5856e2d1a54aca9516b52df659a83a717a92a963a78aa4956b2df41bb8ab49d973b2c5ad50f186224702858c17500a13f362f185e51f994296193836689c305ec2704a95913a2a5280ccecb241d3b36041819a9c23384470f46c784621b1a564cac918353b2e44e8b249d2f02bc9cb4e23a4ae1f6a708ce231c2e37846f988a31c213a0614a912a9cc300dc1fd4e55956e0ddc5c34e25852e3892720c7db24ae3a22706c33f06a20cf26ffc5a7206537e62e2827e9a6744bc2d385a92021281630a8a049a03197c3308e54988b221c614c65f0d092e8e5d19009185238fa5d1cba31852105c7204ba397463912614c41b083a4012605c5ab0ba92fe61be8d1f09e92ed65c282f717692fdea7f92ad026e153ca564b95874e2e525edc9b317af274c23b89d6979f0dcc5754bcb86fa0c8ca634bc7970a11b45bf4bc58a6a15aa5e1c8a9006e51c2537c24f14dd2f060209132977b02949b24bbb807e37f25d3c5a312f51c1e19b870706752e662d08f7895cf2e6457383bd2a812e8e20c901297433f9c7f484191c752e7e80790190832392a5cec37715e92e6657395648f631d443d89214972f2d442368b48972b06844404a9fa9a613d250aca9f1429112e3a6844b07a92a7e1bb8a9e95b745fca58499ba2de266c48ac37715b5240648a890096c30db45cb4b5b8ea20f5259ec5a927792ce61b7837715ad24561bb891496571a7c1a54b2782822b7a592c7510c892c26151833895cf184caa54acfa42244ea564c47118252b1e3a791fe954b38342ab491386ee0dbc4894a9d84721d4c9094a958ea2190a549c7510c862a0644e920e94d71c6c1c54a6786f653bc5844a5786f653bc0c59497259e2a92529c2b901aa0b42528c239046208ac5534a4994920ea41d68b3c9493302c1d38b5a945b129427a4a21856e06bc1da83a0943b0ef415b83192381) (ReplayFast.packedGroup 6 0x11a465d92cb242d32ee2798cc698cf117c3e484e70812085c28b86d18da21b542cd4a578c4e1f22000cd2109e6000215ad583189d0006049854108d200049b591ed056a306457a807f026629e2000c09307c634842a089d30a8e30bc2a18c410866329c0008d4709b22bd46258c1902be32ec63383711706295c5f24d478a82150c62084a11a4134e62d386e7185134862a08545187211a466384598a8a095461e8af106ee116403c807f246e29d2663c5470a8a30b265dc72103fe081c38c92e498cf020c6334c7181f21192633c37908b1308e2d28d8e800300042a18545137614a461b49bb8a8a150461c48a98b7e103a40bc62728f9158605f843c88b31c840ff82070e3243aa215c73508b213c2000c0010a861504454400189e6308c00080930ac214141f185470a7e150423484c90a62205c4248851108e26ec31b842b18ce274c2418ca7197510ae2158001102e2124637c85526b526ee049854108d2331c2e894eb194e31ba40bc5310992308c000842b0b4a141427f856107c6024c2348ce1008226ec40b85d129d631be2df8c70902f0f8c4dd8c6f0a7e11a440b8cbb820a32ea4ddc54109da329c6dc8417137532ee3138cbb18e1205e31b85470a820fc440b84829a3703e48cc4cc797ae26ea215c4f30a8210ac60c4cbb89de116ca2f442b800213fc28184f3098a36a44248851108e21643df8c6d0a5e14c42b083e3012614fc2a089d3085636c430b90fb194f16f4354859a8857150457a8c6d0126151c65386370906041403f8c9126fa10ac65c4ca78a7e1d6ca3e4c71a41a52022b0c5610866308e2a3854109e630ba454c4f3188115862a18541188217cc2f78587012611a42b08cba9117150c2a08c4088e74fec239484580d625f22c1c5430a8a308a240d383109111fe01e815110620fba1f6c5470a8602bc2f38430856b43148f7934b18ea013c15a40938b5e024a1f4c3eb1a921dea15ac4b7193506963df9112812716ac1f48093000206942a385411b620fb42408845056a11fa240c57f103e213c1f58da11a4221246d443ed812632e40498db1000206942a3854107da120442687bf0857444c67f43ed8126329a1f4c093000206942d58db11b5a1b8c6a985470a8218fc445847e84ab151460a41518a8e150c66340938002069404985ab07d2207412a87bf02a2328c63e8043010e326c260887918f1054640a88471026207c2bf859d0a8e150401b8d8f02a20fac240810f1c4632b46878d211a0d0fa62ce88a9194631f402183ec84ab2064433825519461dec64f42559032219c2ce81510ef6346c0898d6482a334e463881131acd024e00081a5012616742a3854504aa014c03583e9102620643af884f10ce1004424877b1b7236ec260815084ab364c97081518126151c2a08151199643f440a884708fe18fc6794151812653e431f8e89103a1efc43c8cd28127364c2ce8d390086363c7448813103a207c3df875f0b56374c6da809310f23392049c5850b06151c2a1804702a200b404f842b1b8e02dc0608cc31a8e095414280929b6b151c2a2805300d610046de4d93820a167468d4d8f87de46e44244d398b56345a68dc5470a82120440b83e899d34fdc87c4cb5808a451c22d80b70a0a088c09380e09093197c2a18545092d06962d581a51b62167442487bd0f72212c4468ce9197232d423d910d0c0a350c37282c51b2532d62a38541196933a62a38541194e32d615a8482994f04446a948498b5636c467f887919ae13246d68823106b12ec6d448238a86151432f877b24fe125a3bdc5430a8232d2268c0b7005910a605a802c856b18fc6a941a5883a105c0d285430a820ad463e8043010e326c25d8c7921fa206443384b5196a327a043c5430a8a021a15ac2b526ee340a043c65f010e22c215ac57d287a32bc27382b51a1e010c2be8caf09ce01ac458881d102a1efc4238429197a4d8c43c828523463382214c045012a151c2a08105090618fc6b042b580d616142c1859d0a8614fc2a2865f092e215441a881907e243f48ae802f0086332c65680071a0e02dc22d8095005a049c86d41a58b5616742be85430a8a36f468b8ca3195e010c2738dd30cbe0fc4043d1b9092d000615a8db500024dac653400189a2151c2a08d1b010e363c0d28ce903261344426877b1ad6044c14c800087ff02c405b87c887d7151c2a185e30851021e0d28ce907d6329c01984d10a8e15041ff8285054635ac69c811300ae1204043877b10990ffe1f58ca709a2151c2a083ff1046212468dd52309010ffe15a8db50b5e13442a294a30bae34e42df84051b810fae15a936b1b690ad60d28ce9008213442a3854107d616741f78815108e11fc2d582b51bb90fae0d28ce909a201042a3854107d6204c40a875f108e11fc31b83ff1b8217562df85d087ff151c2a283ff080210142db80591a7217541528ca6998f029c21544d1834a33a42688db50082107420b8ca71b8216fc65784e71bae35dc42a881907e216a468d44d1834a33a49b58ca7083637042d785bf218a00440268415198e139c0878dd71aee16bc2a3854110a2211c2688482a1ab072c6bb927f0a4935de2a18545028612626a4c81f10c525ae0a8802c856b18fc6b541a5834a346c4b58ca7056a548c638c5470a8235224b5cd1b0a8e15046b5896b198e04446388d499d12)) (q (ReplayFast.packedGroup 6 0x2ed2218c58d0b0a1742210d5510797164c2c28616855f161c2bf85d084d70f1c3ac86290e7909a62d791da84cf1d340bd94e729bd017e24292b080b735440b18269191e0a3c133805b00be1fcc167832f055d09a613482af054e09aa157c05b1b5e33f42d1805f059e099c3f980ab1ade35042f28d51171e058c6bd834304a61ed419a87d1027236cc159800d22c109ae02d805f059e099c3f980ab1ade35445c78163078a0f1c5b18343065e35ea133c05f00b63a0a064c44f2879017e67e8d5100be32dc064810d191e09a413383c707864e6c6cf805b1b5e058c9b187b50f82207c1fc842d1b361104a1e40c9819209a66a88163050e33f2133cd5105ee0f1c1e1939b1b3e016c6d7805f196e178c6a880c905fa33f412fc5a31b1a4d8a064c05f196e0f1c1e1939b1b3e016c6d78cfd26c600ec4df405f80b636bc1e383c32736367c2f18cfd00be35440b1828700b636bc17d8d9480bf35440b18cfd050e0b146c8805b1b5e168c12987b9111a0f1c1e1939b1b3e178c9ee860680b7016c6a883c3078e017c5c785f105920b0c65b826719fa00ec5c78163050e09443da87bd0f7e1e4c3c182691ade09ac06481cf1b5604e41e383c32736367c1ed8333098236cc6d385a70cc2052412f830c819333f401d83c707862e3c9cd8d9f014e0324082810d24ea323a135c3c707862e3c9cd8d9f014e33540e482f9019109a61e183c526de0c946d393f119a9099e1e183c71aa2017c5c785f10586008c1648cb700b60e941e294711aa2058c67e8287007609443de878307860f1c5c7939b1b3e029c0658d5107860f1c5c785f10586006c082810d25c2323a02fcd5119fa016c1e183c700be35049cd85f10592367c1618cb707b6029c13482671a7d09a601d8163050e0e941e18213078e33548da81c904a22c841d482af165a0c143098b2884cf32dc01d8d5102c60a1c1928d6f04d6094413487b500161f04133426b996e35440b1828704d6058c143803b04a20c2c9ed8c8f055e041493a42af8f7a1e0c1d380c884d732dc6a883c30442084c1e38b65054e323c097810d1485017e6a8816319fa0a1c1d283c3078a0f1c15582cd018602ac3f98d6f07022e341a18d7b066636cc2d3866104a61ed43e8813908c60aba02dcd5102c636441638d41171e016c6478057051e0b2c65b8c73137633f202dcd511b220b1c5c78d4102c60b2c65b8cfd00b600ec1438d9f0fd21f443da825080b74e740618cfd00764f640b1822104260f1c6a88b8f050e017c0308d9b287a016c2278d7b1b4604d415381111465017e6a08163171e0a1c135405ba73a2e3c1e283c7287a113c6d1805b0792364402f811114820db4508405f859632da02dd43d0442084c02d844f00be0a9c67e8d51026a35ec1e48acd1b220b2c6d7405fa87a113c03582210426548202dd43d0e7608843e4848900b64ffc2d58c6680b73484110943d0e761f240948cb727b2354424484691b3e041422083f518da058c1e283c700f20a141538cfd1af600ec5b083cb158636bc2108c5d105635042f387e913761f6402d805f0f061dac3b880c9034610c2690c221287a1cec3e48d5109122e3c62e8c679b5e2d8467e4c5d8b564ffc16382a71a7e3642566cacd16c30414220873b04421f246cf8129196e00ec8774acd8bfe354439683c5078e113c9ce8da321ca2e3c31f8b6115992e3e0b182db1a812b0e5c7836d158530de1188235143d2c0640488af06ee1d2ca6f4a8986d6096c7ca4a85848e02943ae4a6585b626ea50dc5a7217630a24ddc0a504d5222e0da815c84d7222c2b7856d04d60aca445c97b0ae61ed42ba87d1056515ce2b9897a8e434c1408195128cd31484116918a8a7f06c411e852d03e50426073810889a30f1c318873c88bb08ec06e81f488b316448cc4001800213cc69041b9837243a2103c04509a100062a38541185e150422c84690002081c39487270e5611742c185451872274c4ea84b90856095421984090a7d116623484f308b1160e44585430a8a13cc61b44e98b1216042e8445d8d1a0002215c45f1c461f2212acd4908c9081e00084c70a8209541038d9284ab0954234842b18ce139c6a3442b84aa081c215821708ba43ac39784e90a2510ae2198255040e00042a084690c5e10ac33489d307c6000429fc6950b3510ae12a853f08d212842898215043210ac39e84ed08c909564dd82078002131c2798469254e000433d87210a8607fc10387190a8a09545428b010b0601fc5328c5c84ab11a42b5820d254e000433d872103fe081c38c854514360954578807f187a29961bb9498943700043908545143612e4544809d265a0ddc532946ca42f06ec36c839ea41b16fc65750eb8442087429f84690e7a43ac1f08409000215044e985ad0da143ae278850908bd18be317840908c943a60da802c9c47085c22d85169bbb08ec8b34dd786e243a26e0d25f07a136d695083d0811b02342cd4cbba69604ca000c541000232ec6c9c5431881363e22f84610e6a352610e84f08127085c28b40018002024a6a3c45f08c21cc495f4c678a1e144439892c6902f06ec92640938a8e150465d8c2e800311a404980011976351c2a0881708be0f844e98c66902f024c29f872b0e621cec40b4d478a8a150461c8cbb89e632ec2948cc78a86151461b4cbb89e6150c2a28c370002) (q (ReplayFast.packedGroup 6 0x18841304117828e19ec26387e7088e00ac0108027003224840af855107c20f8c08b84690dda085c0cb46ed88d20eec2a883e107c607cc108819788c2138a08bc7450466156443d880f10ea1e1c438889110e622bc0af83bb03ee030c8db87e7022e07cc0cb821113fa24143769271075225fc93589ae832f08cc1dd81f7018646dc66a874507c20f940f9821106ee562c0cb86b907521a5c27889a511f249ac9388976822f1d14119855910ea1e1c437815f03ee030c8db8541033a23c44b9890d022d051e263814702e61f9c78c84478a3627420a3c67b0aa20f942678447074a0cac1988eeb12b63c9c781814912161b0c9fa8146921719a48c5823312153bae3a283e107c60f9496b850f042a1cbc36084f106c619a44a489351216255c0bd869d06e208cca6644478e8a15441f083e307ca3bac7868f0b1e1e3c44290894d12164b5c2878233033a085410b872f0d821cc427884671292111c4a24eeb8aa20f7c963895b1dd53c661ef8eeb9e324ddc77552c787c60f9440b83a9075a24e295fcf3f167a3f9a955c0f908cd38ae1438e2aa49f0fdc92746478ea20bec3234e2593da38944bc497381d2039c4b952a580560084013801912411bb636187470dd9431e97892768437086c39e50c3808616a46558e028fd716a4a49430d86860c343f590c714990e060a48381061e430c8c64c45906210b2447cc45111d4a860d7839aa503090c01d80a7250149fe01a85a31b1a25ea8edcae724152cb6188836106be1cbc59651b98b4a4f3a4b9c9731c4a2722044d43b0111466627c8c7e949b16e4526445d8e5e1c321dcc3b9035e11728bec6930e2545d61f083e30c4e121422f4a018a3223124adc94d1402256a1acc3590501319e0618c66940f43048ba4a019402281a8b0c9351a3e2522500c51d140137d63a48df4a14f0f8c1f293ee9dbb186c563494d929a147c29089f8929b254428d894c9d2b3b7474a810d20613dee0b984d89eef0c4419c4f07856e0b32772c3ab2679389631983e107c6040c2334cd5842a083c0f94bb58c4e117a3f3c1b125ad1f8e08190a68fc3476c5c147cda16e4b4a3dbc3a90d8a45f214ed47b067d01265da85d921d24cfc1f092a10e42172c85b91f500923354712409985fe29fa024c5d9176a1edc0248bb50bb24a8439090e92a261f2404c809a828b0bfc53c4099a1d249fc908872723ea0aec97d806b0d4e256421e84e70a2501260248bb50bb24a8439091f5055642dc93f90e925f60d04a89923904b201ac03c809b2a3e4ad46a4919924224a6c04c86a704d246fc39f802f008e0b5c1d28d2f0b3a294428c84db09ee13fc3f083690f9a0a7488787b5027251141e88805100e1fe444887e3028a31323f1d44517fd051636294d907161bb40a291608f9b1f3440583d08fc316742d687e11caa3d7c7558f631eb23d9477281430cbe45748dc849c8fc30a4c88787b526ee213c783905d2716418a3dbd51f013501265da85d9254249fc31b82d900d6026c04c8105008e012418387e10fce1f8c427881b0f6e00bc8df85ad04a2167426d84e707e23b9c7bd938b1eed4a865da85d92392026a946d26725e2523293fc13125a61c92712c2c71c1a1a347124e2f9c5e2e1292fc6ff0dee1cf2926c33105ad38962d88e24a46f141c0de4d0587f63412918c2f916cd25764ae8a38a423195c2df91c2a3b72c64a5e8b88a3ab0c441b351b589ce136241fc83f249d465e1d4933ca2ff03e42448134976b01ac2df950f23862ed287bc521045a465a1c8c5f907220b0a280c5010db52ed604c86a7176a0ebc16b50eb8a121362874c627242142ee2f585ed0e793b2e0bc8371260d257617c8b6891bb237417c895c9d0715f49e24e2f860a28e2712d1950b3617c41784c0f877607da5afc32f05992cfe5af8b3f075a303a5afc3a716bd36be96995471b5d36ce18082ff14f536be30482ee9b574e6c1d791d49b4f08fc09a4da3a5a61822543ca8714f5367e01e83ee8853093403583e1008a10a2496c92d0a79366e01e8d9382224e8a69fc58f1a7d291e17f82f7148d364607c80f3087535ee31480cc83870b5c05a82ce827f070c09f81669adf184c1674d5181ee0bca6a4c0f90c4e12243e4442388ee52c4439882d08ee108a6a0c6b1298d34fe15d90ca9a5f10f468e93e89a43113ca894d1da7ce47cc21c4cfd8502433c03682f099ab011c7174cb79a3a113c862801100264e3c2094c8f889e104a639c26f05e531b61b682fb1d95319e0d083ab03ad1e9e28f87a698bb189c2058464976b004c0229230971f16ac328861684cb04e4122866102821ecc3ae826522c115362a6928c8b0316242c085d696e7030c98f4a1da5120c82502c5810c2d1a965028a1c8d431fe429086c50342499c1d59347267a43dc98f86a10d4a2dca588c1b5095214421c7c38f064125ae152937b05e507f65fa8b10823f011c4b54119823207f408f4b8d8e92202440588af112e536a567c301159d2d960bc87a896c72bd46978aee96c3058c63d828f19e12cb610a839e96531d1c0d1851f11012c86074946a959b0e9c90a81a125e52b0e36994e895130a241458e3a948738947ca4a4185fa18743a794c108fa45fa490c921123a00b2519c231255528461dd845c861b052418649bb8bde10f2415c2f715111f6617d8be68ed71cbc1cf4463a54a) (ReplayFast.packedGroup 6 0x38f47fe943d1ff2110c4e3409792c602344b882f70de2007c12580171f2e3d0414580971c79017e046811703aa092c12682d300be24dc1e7897711be0b3c3cf92790ca250443e188bf1e8e0a2c721405f85a6152401285930b1a093402f823f11be0b3c6a78ffb01ba10ec1e589b1129a0dac99b405f85a6093446f82cf1ff64ed4675893d079614b402f41d5811a0754378c9e30752268a1e7c969075225820eac9e3022e0b4c4b8824b0e8e0754406878912c6237c061893f01ba0f3c47d80e7046a04547cb828b1e810f3e4b88029003e009400b823911de039c08a807d12410b4e4b882d905ee237446f80dd126107561e992090462249a08bc08d12e206fc49b89e3079e07540d08961134e148408b41d5811a278c1e781d5101a25c41268747045649bc17b88df059e25844b380c30bfe4c5a0eac08d037e24dc4f183cf0f4a093c12687a724de201c44882d3134e148498f81d50186057c16a85ff26321bc2169c7a505a61e9e4b882f711be2dcc4b342d385a614844e943cf93c602341e7879f849a256a1e7c1bf126e268c4b882d9049a1d1c11583cf05ee237446f82cf266e030c2ff8a00879f06fc1698519266e2432169d26f100e22443a381a1049a465c169888086d751a465a408d93c6093c126839b035e26d41bf897104960dac1e7879f04b60bdc46f808d10563cbc7c58f93231a179c0578cc90fae1f4477787ef0f6a0ccc4108fa0811b00644b882f7124a096c2cb85850b26092c2c688bf011a0dfc127824b049a3edc79a8f911f461ba437285a30bca3ed47dc87a7097e3eca45fcceb1f352086410886c8f8700642cb85850b26163404647a78cca35b43e1479f875a24ca1e7c3ad12610dae4b883cf06d6096c3cf43cf849e09341cd81af073a1b044da892512e226444af893305ee08ac28f83ce86d70dac3cfc24f049a0e6c0d7892512ca24c43a3822b0f4d0f3e59482d324c10dae1bf8925049e09341cd81af04963e340ce89710f3e252c17b874706d60f3c404880d100a1fdc40191532642477c4a3894f117e487a4a7c51b09e6253a3cfc24d049e0e7436089710f3e26f417b822b24c126f6492851f139d1e7e126879e936b093c125824d073a0e6c39794b685a717fc169497f818625fa4d7c0e9023926a611c8471154920f6074883c934b0ea444a497192e21afe35f933f04960934885873525da00a400f8025002e23bc4eb898513b624841dc89b2932b186c2388b24931311e4a1c47a7849a0b3c16685ff01861e9a4bfc5ff2aa125e6366870e876b093c12683b5254125de06e88de92e709346b7495b87960b3a492c1bb1249216e127824d0766470241ec74d023920be00c80f9078a062c358882f0a9e51fc05981348d730f048db46a580321a92226c3f7107a216c226871f2899138e271932488b3006422c41998d3e05e43cd87f7115e06649b286b902be4c6a4abc5c1054a46b24a8c4e70261253607c935c9293537c89b9330928b07ac4a0c0b7248124e602c85b9051e3a1a49acc2b168a147c61349299a02395c3328e92924b093c12686d90745243649e88de9217062c3589480920b36cc717487d8ea221f2480c5ab0c2d23f611891fd261523c62d283ee918f08dc23e927c916748e410b88c68feb1d4ca1b4771a02a106480546ed9512290a297c7310e1d138e8608810811300dc04444478d9e0edc8d943e58e5e1c3a1f1cae70cad0f861de833e87731d246eb434d95ce354200cc9df069a00641f083e50772347c1f18469254a546c4c44445909e4d421f1c3e107720f8c1f28d8f1a3e0d3400c874b09c64a94a2d8873115e111a1efc23323cd0ee627a834d87be1bb200cc3df00320f841f289f71a3e2654494834d280e08c41f18d4913da0dc40bc852f13f2150c22287f5261e09648e4897901e21dc40d181a912a226a429d83b8888b201422289a9116624044a848b3874e562a222c6cf0d2645221a6c92907c20f9468f899506e205e429789f911fa08bc1a68797252a26f21a6c8fd088a150c3fa877111660d340d48309296626a21efc3df254922ce4a888fd034611143b843df87be1e74459869d0e9a0ddc35e43df80321a4c0bd84db07be0f941bb930b02be23c426c452f8a5e429a480c53b07be0f943498f7a91f308ec06e912e91e314d427a47e782f64c2a1d8c73508cd0c0e155830929b109861d78311066d045e17b91b080570dd4a5e40278606474a00cc11713aa098400c940680430ec49684019803223c4a998940803300ac0108027003224848ba89c9136a1bb452d89de8ddb13cc4e6426193ce045c13089d48ab30ddca46444581d2039c712426189e600ac01080270032277c490952f1399065e3ac848b0cad045e95289e7022e54a4a5e41178056008401380191242277c11989e70e8a045c2a8854107be0f841f183e504c21e5c3cd885b10e6516c2ac84690a3213640b98197129a205c96b850f1a8e24e410a872f128a4d1c278844526622522130c9e7022e0f841f286ed1a3e0982376c90104661d141ef83e50fce136428c855910e622bc37647e782be05cc0cc817912691bb63a28447a94e2622130c55109e9045e4f3867b022e131c130894107c60f941d694bd0a42242c1bb86c10d86143c492426187c60f944ab83ad0a42242c36086c30a1e27f20cbc3e107ca1a7434f9160828f)))) (q (q (ReplayFast.packedGroup 6 0x6844b880f10a8e017c1d2824f049608ac1e9880d100a4e1c8a9934702ee0b9434b834706ce238a169c97101ce0bf430e805f074a0b4a43fc05f014a0e944b882fd01ce1874169c89b12fe4d0a0a3c3af00bd029637580a513de258c2138a0912a625a44fd892513561b140d088ff12a608a44b886210a8e017c1d2824f04961d1c0a3880d100a4e1c43f81770d2e0b4c1b3899692d323fc4a9822900be0e94361851f12ce25fc9304963877a017a052c6eb004a005c052861301c25542052c8ef014a0be44b840a58dd6258c375801f004a164c00b843b127a554404a828500be093c2c9824b049a0aa45c7832f1d7e3e747e18fdd1e92391480e90a31df6015c05283db0282090a4b1c93d00be0e944b8955105f225a40a3880d0f12271c4d9895f12c525a62c9824b24f225a45c7914c9333187443e408b8432084c045407380e64ff24aac1bb0db20ebca78494d93aa07c2495cceb087a17dc3884915820200b2437c3b3151e0afc6c0859a90bf0e8c11182e923d11e8e06f80d713591e2e0d184fb10be523224ec5ef0b6616fc86280110026105421e8b450da243ec2e843df821a00d44df939285cf050c24e41d38b1a17042df8077005906560e980c302be02cc0a681d9032a4ab432686550ca208344a685cd0b9e0a8c02581d9029a02cc10b8215065e017c167802d00ee103c17384ed04350b9e36883990379074e02580c302be02cc0a681d9032a4ab432a8651091611a4106894d033a543401682a904b209d4138878b074a0b3c15581d305ce2a9c5ac93c916690b9e50a875324c621cc43788af22a60b9ca7a8aab02f20f7a173cb1f05ce2cca0e9ca51074a0eb43d1875324c6074c439886f0a3a22bc8a9891518660b9c5db491596721bc435d8beb17c619ec484c6cd0e191e8e1d287a312122df45f986cf2a3124263a686f1119222ac5658afd22a60b9a3d1cbf117923164586836d01e2151c48a478b94a224240e887a110e2201c93187a30a8e1e2c5f88bc9161a0db4078891582f252923c5c78b122a562a484ca1528962d643c58b3485cf188417347a397da263c62c478b8e9a1bc41b7869f28ad065610a819d00f20a9c4d382a51486017c1af83a5032a2424499895502f21f0a0cac11700be0e9411581d10f461e843cd88072b1626640ca892a8487090c9c0466b845e01fc3c5866a8b8f0f040fb45c38b86171a255c4ab0cda057200cc0191b552a3e00c8a8e96e7006496c4b61803234fa08fc019023d081e00c82068da300643684b458032329a0dcc01903712cde00c94869653006494b459180321642592c01928392a2e00c8a8a960f00649284abb8032492a537c01914dd299e00c8a66944f00645134a8980322c1a0d6c019035927d600c89f494b70064a954a43803251fa505c0192441280600c953693ff0064a0449fd803250124fcc019267527de00c932a93e7006499a49ed80324c524f4c0192271279e00c919493bf006497b49d580324aba4e8c0192491273e00c8aba939b00648de49c98032432a38ac0190e2926f600c91548d97006436549b5803242f24d6c019217d269e00c90b4805b0064016459b8032166a4d2c6e30c092646888860521161b8c8444981807e20fe330934e87ef0fdc41f421b8432086a2c2c5850b1a175a420c305108125de3a389a48c8f18743234973876e49ea4b3c3ad165125961438a8892c3010c64c495f81d2488a3ebc0b52af1165e2cb87d692b74d345b0494f820231724a5c62918e50e3e0ab838e928f1694a0a4943847230da2a4c235298509ae2a4826a926f1214a8a4931876643c2497c00119bd245e0008d5c922700046d2490d8002325a47dc0011b99237e0008d2891bb00046c248d58002342a463c0011b9d22fe0008dc8912b006416c8971239922061bb9558904300ec5de47ef86ee51b23ebc6ab21c51f0e1bb94788f4f089c4f4479f86e24a523a7c36d26891bc63a694b885231bb47978f3f0522383a375c3bb00bd109e4b882f9166e25c21e7c0f90f910f2e242922880bf017c4b98430876b1d3c463439da8b60dc40cc8872822f244c08b899886d7350427a42d3900a454c40680e7046a467c0eac3470415051e3a3889524de236208bc36d06de24aa046c03527b5017e02f808d049e025e19b84cf067102361b4824d059e237c4b8824f06f602341698747075a045c04b8937121225544998925073a0e6c0bc869f19d6252c360819d0a86051c0ea8942812f237c12682cf05a60eb408b83a90e8e25c41da80dd122e26044d6809711cd0b4e4b8899d125e282c11881790e9a1a7c16980dd120e025e17c809707a90b4e4b8824f049a24dc492839d073633ac4ff86c1033a150c0a389f303ab24f46a483ca811b02344ce892f141608c43a6958b012f0664404408d849a0b3c2ff88df0e8e023408b91771012201c0ea8891012e1baa0eac24f049a1b04362839d122e26040cc89ac812f237c0468097022f08d411888d501ba242204bc24f0cf60cf4046809702e624ca04bd17710121e6c127867b067a057c0b99441121102363a3824d059e17fc46f80c3049e08aca46880d100e1e94448808d0dd619ec19e815f03a206740d0839b13450236127824d0d821b141ce89a280bf017c213808d12e2164c125824d12c60bdc04b88df059e03741e589371a923e5c7a0828b171e) (ReplayFast.packedGroup 6 0x436658682a8a19b166c91d89f6a19746fc99350c18e921af285fc12113a6269a7c4c5a50b522e647c446d787461b4c36b4b0d8b822c3285ec193283542ee17582a8a16b0c8c197815ca153047c3f981549f1b1ac452d4a599f1a399a4f7c3c30e7a27bc52c50a782de00b2852d0d9119d422e8308e670832419a844d36f09b142065449073935a088a837c213044204ba82bc89b176541567fd8b1f0379405611d81f09ff704ac09182229ff33ea439e4fb980da0a02356c01b0d593ede1b2832306cd205e29e84b5102d3c66a258b7a952317b452cc6d30b351ab60088f188a9b1534356859a943f287c54886eb14b13ed633784d89f67226ca2246d78dae166a256c6d109593eae337815c9f531abc355859a95b31a7c56c4fa38bee1cf27cdca2d02b93e5e0aa84d89e071be4380873c9cdb3c0c7cb8e6d082e39aa7cbc41b083a41ca7c9d10309e93e4659287109f1b418420e906e9cb33964829841920a93e2e82b8e59083a414a7bdc213044204da7b6d34109e9079e0f3823d1ed346d427a4f53862e0572767ca2d278d39c67388ece9e7702fc9f54e718222043473845c9868250921acc5c906b13cde12c816314860d745be859a9e6b14f436894c49e4f09640b18223136a2c3278cc01d166d3c4610b821103e5077e0f381df04453c3e39895630e1d3c363338a43067906360c682229e170c7c2cd4f03a10239c420c90769ddf1bec3334e039e763dbc7b48f531eda46648668e029dd713bc2084ecb8ca204ca749d50b13f93a1e3248e2f80be17342d5864f1452166a712c14f005937de37186e92005373e1e18317163e00b26e6d0dd267137265fa83649b7f3d1c7a68f4b0c3e3aa26dac1cb019e1ef26d9c1b90a2536ae109822102693696368850e99b3007c4da8365012a2fd639487350cad033e01c87930f06033a56ec5e319b102566d28067012907f65fa8add03f936961b285bd0ba1292e17b8a4a9b1f175c1be85bd2149361639985149b03176499b84f49af33d6c7d482871fd135be27887290e5e1cd439b865716651dfe2d394208efb168c87f456f8efe15bc3be4d6d8b46169c7964d5d8dc6286a6a7d32d27351dfe088803b0efe351a3bec111014e1df46a3c03b27ad10be2f1842e9a7f3d747f682871f55291614682931e6d1e0652282f7146d000e01c8781000534a63688514911f167c371888f13490e661cc82c29a17178c1ed859f0cbe44648884d018bae543c53883c30585187e0a181cb0072187c3c68166836f06dc0d9802c99bf107465dc295167932d61b6837717d1329e8f6936b026532669ba85b31975325e5fb8ba298e712248724c5d8306057262cc47724c530de23c87f498571a5c27e4bf18b9e166a36ad45b227a52d2049c4330daa024c2334bed8b5e175a542c5a9295122ee038806d04451bbe01f85a712f6506c50d87b50e82213c4a4938a80bb105c2d2803d0cc20f640a090fd12d221844098819044e44cc0e08139110e5094187868502f21b143a086ef11762244542805d0f552f8e2d291e090c321848c288f08e971d2ca5390e71d952f7e05e822297931b141d5866894b70dec52d4439887610e42fb8512977b0bacab3485f9b7e217a039cdbf00e5170e6df85c2929b36fc4a6449d9b7e12725becdbf21752dae6df925e943b36fc50e44d19b7e13425accdbf19692cd66df9508966736fca3e4b1f9b7e54fa337cdbf0cdd199e6df8666961b36fc8544afd9b7e47ea565cdbf26f129c66df9412948736fc94449e99b7e27a20aacdbf02a927566df89d4945336fc9454a159b7e461a504cdbf23551c566df871493f736fc87d49ef9b7e44d24e9cdbf21b51cf66df873c844736fc11149cb84560e9c6da91c6937f36fc337943e882736fc0398412935718fc26f4997801a0014065497f80d20a949154971a2464442301c81f0f06223430149698b4a475a4b1cac30b35254e5148a7084c70a8c131461f903e213c30f493d806a0a5c50d4907a1fa204c09c81410cc250942d290fd09ba20641b893b091ff0a3c6bc44df852a49fa21fc4df087d23ce2d38df691df179488b48e78cc20232471c2530f761ee4443888d0d0a15e48b844dda1fa010426e48d994fe146c53b48cb91962bca469c89b189a310428f8b4e9137226c5aa851b1699226e28e8521188d21fe1df81f28a07140c87546eb84622f7a22cc5cf139a195c2e68aba884f1d549544421875a0ea4550430b93ce2dca156c3a9288907563aa81d484530eec22c41d58c26289c32b414784621d34a4f40f185f20bfc5b540a58286126a046c5a50dc634dc45840258c3a2a4a00fc01f00be0ef44f1401f803e25c417c88ee803f23bc0a380a500be0e9400f80250b1a005c04683bb075e038449f89a32aa208a436285ff24c2146429089d323e224da046c97101ce017c1d2824f0496234c4eb83bb075e18743a1893f134608a490a86c503422b34156880d100a203c3c491530ff2467c93b80f10a8a000446a89cb102202346a0830b130903c6362824f04964d1c10581d501e1051e0a3805f004a005c1dd80e10ca255420a3c6dd0dd6051a1a3c235131d07560ea888485a7147c3c540a5814a23bc4e3846f136503c634b952d1309029605282d301e1051e49e842081e303c437588d881e325c405286370c3a051c43f88f311ce258c4838743084e)) (q (ReplayFast.packedGroup 6 0x23246158be49af3433c5bb81330ca211a40d68e2705ae0e946644d3f95ea2b8c57d880115452fde15d920696ef2ddc16b88b917ed264e166899327992fde328936b0c9e19244ab91c9035a48444158a4500f245525bbcb7712ae47245fb4cc9a8962e0a5fbd50f25f64f7a58bcfa702c529165228b17082e35e25bbc8b90ca2193c32483a512ae47240d69211244e2c744158b8329562dfa58ec957148a35e4729882a962f34fc7f34993872a0cda4b1cc4b234a512a1f1c4f50a9a1cbc87143a38a42307a1c0c99307010c7e45c87e0835b06b44b1837c8453184c1f141ad835a036c114848b266e08fc95a8759162e0f0c1be85cf24c2173495694ff026e2c140cb942b0c460e8c12687d708b20c7c4fb4b1784524cdc28c8759047e122c0d680dd01860df465392610b9a4ab47bd94ff026e2fdc58281971af62e8c60e8bfb22e22d0a582c0db0596192402f845913ee290c33784c902b9264e1d683a716ed0e0658b8b1c845306b41be8b0513260e0406e85cf0b9a0b3c02f84f504520afc5a2859b0da61a34251951c961f035406d84f5135a03744e88f9b041a085c9254b05835a0b2c1c080dd0c1a19441be82a7255a19247178228951306cc4e841ad835a122c9284817a3f6205c9424a0384562c120d6c99300be0df416b82cd035a0af476584f501222a244d389ad145a05bc7a941ad870206b4114ca49193906b64c9837d00be06b41144993874a0e0464e4927924e264c3758a02960b1d1c6e04aa7951248523c5d253161e2a9c58280ed0f1532765f28af50dd6312a646c2cb1d952cbe17b8bb295871fcc786438186fa0e044b1c613077a017c59290cc8bcf559c00d953c8aaf0afc785839e8703179c1be925f07020a9c06d80d5247a017c1428551059e13d44d689630aae0afc1c98195067a1a3434a85cd0b35155e1be828524be0e0415385e7247a0b3c02f80d501b6154427a89ad12c6086424486090256048c23480dd04720da415191ed0caa19340ca91c9158617e410d91e109da155cabd8873249622bc33d86bb11da51124b1c4890c1203742a886371ff61b6439993d523f617746ec8c9d24fe34422f3c37d24be0e0415380dd247a017c142855106d218dc95685cf0b9a0a8c8e482cf191a352479a86d90bce0afc4b145e7a7522cbc2ee909d1f0649fc74743818ca248f4930860d06fa4ab4743926129fe4ab491e925f01ba0b24308805f06fa15441b4937522ea4ed436c8f35165e42648428fd707023e0c79185e7015e4224664832720910e0625d83250c9e116432c909b07024122597c2390aa253749888753288a472ca5e82ad11da21cc0cc8b2ea113422419e4f358b9a3cd28bac4f50c2235244d8840b22ea33ac27689d115761b440b7831b0956488a930c2a706f9497e91e82d70ca2494236cc5510a321b6444d525186fa0a9c09945919f064f4c84641ad80be16440d6955e9587173c2e6805f2752166c56181951e193236646939aa49319bc6d2523d86fa48f416582a701ba0e941b4832f0662173c8f6924908d2512a925c1b9005a14f47cb5237a342139c20984ed003a136491b821aa493154427a94ff249235bc9818fb2a493139c26c8519288948f61be82a7026611a41d2923b86d2512a911d4ed0cf1488609483e2a42b02f416151fda7320cf28f0c51911364784287854b064212e419e4fab9b5625647d551fba98a14f28f4c2d7074a51128f3d55f077616428f2c62327bd478628c94e11135477e592873ca3af09bc8e451d3aa2616fc9a0840ea39b0c2493b51c7882e2cf28e0d1a1287a48f28dac97f26824832487c2db121d44e60968125044515362a6873c87670ecc36790cd8d2644e2713c6ed1e7e384c1478f3092cb1d5438843a3a19a093c1d146ed8dda259414a82931c4d3e9e6a6828719f1394e9b591b5082e34fe7ac82871f4d291669f8a451ca53176a6886da81b312d42648c5c81a7034c06c802ca37b3d049bb8ff69cb340249bb8f4892df3964372896ea36b4daca1e91b39fce105c7f451ad875a512a3cbc22b07a911360b581710059066e0bd819b089a1e5a8d5ce151c8239aa7b9c41b1ee546a683093771ec53cce7998e5aa3334d9c8874a0982c628228cbcd41260a347a283c507230546567d491d49b0b08646c246d9a60614421cbc39702ae0c8228ac6d90a2946361e289b5005a088c0ab8366a31706e42b0518786420cda8bbc745235145d620489b0a2e31d345ca512980823a6228ad4c50a293f660bd87c29bf318a46fc4f9d9fce3fac7f88fd91fde430c79f482b97522de44158bd89ca73d247ce82891fd92ae64688e3e92cf2a6c55e89671571242e01a91289147242c27a405d91460172419c9ad136a44f2221c5e7015e110c4198e52a2c317e439e515596de2e0c55b874b170d2dee3fa8b7a9dd701cc7758222a293062c35891d4a27b16f43594aad88422ab289cc7550e1944de707841d1e85323656191ae95db383c7a284191e852b566468aed06de2b526dfcdbf1dc544d633a8338835b04b4094805f035a4bfa49ac89b12690f8e3aa83e2a2672be462591e518a5448e0208ee2a22f0d8c87387290e6a42e26ffc5a31bfd43ee3fa8c18a1e32ce49ca50eb824e42fa873cfa906c53eae5218faa86af08741ab82f2a1c7460c98184f0a1bb4bac87050db9f520d9a7dac6671f69) (q (ReplayFast.packedGroup 6 0x31321f1c20529f603b45fa8363022e0d9c16b832f06620da41a081050c6e11044d881310092136c1f184e70a2e120c7ee902727e6408228bc4e72a2e47a21f1c84d108e1efc40a910f25710d4e168838d05850bde2bd860084f30e4c1674205840a045c4d880ed07c612245fa8d4904f20bdc98291f3057201d41278353040a045c4d880ed07c612245fa8d4904f209a409980491caa0d421a9c0db13d90d467f393771e7d0bde2df83652682061c20a427986a20d4c9698fb723aa4e6c1674205849e03b41e2820501ba036c06a89b50a2e0c4c1888279025641548e994d084f3093c10280ed0626274406d80d5136a0f8c28b82c101ba045c5fa81d506ca09e403a91ed0c96395445194d116e224d482b82f717410b0606a824f01b626d41e281290582372228bc20507c6045c076835123920c4419182cf2a1e4ea2102c3e3022e03b41e28517040a19348e986552a1e16041888f6d06ba1cf44f88c5c8c9739543f0438d85a20e3416b45fda9a206f22cbc60905a1081628b83e3022e03b4a7d813317ea0d9403c8df9287a25fc213865723ee48bc39f82d7074a294472a88dd09ea534468f84951f661e2c1e88c4117fe31341028201100a1b0c9604517a6be0f8e28b80ed01aa093c06d89b50c22183430983c5062a0c4455d89cd0c9e16fc1f142c1849e049c09080690582088a28bc0ed0a2e1844127860d1f520f14324864f0ca2290ca7d8abb0b820d922cac27b21c1164e7ae8b3d20b5145e076835123920d4c308824f0c1a3ea408b865102664bec277c32323aa4f3208bc0ed06f6045a18fd13328961f0c57a427789ea28b468f411781da045c3068611063e036c06a82cb0b2e017c55d8fa904ee2c1a18fc11701da06e68eb81b90c2218344bf865129f60d7c1b2824f1f5106e6308860d2a1a04cca23864b1f52194c873836504ee3cda08bc0ed022e036c06a81b902520a945fa94ef160d06e608b80ed2a1a036c06a85970b9e27342e6859b136a0f1452d82a90e521cbc1ae8bf504ea31cc09581231ff627444e981b9066e455c16285fc8583055c4e84117822e03b48eb84f512fe4d020cac517097a34a208bd447026603b41e284f50d62554c2e7865505a2458453340ed863e03b4160811701aa036c0d6950d0c261b240ea83bd0b9a173c095812305520b3c2cd89f3057e0a0c793801d032a461a160c0ed0c26488408bc62501db43c418f84f50582035406d81ad022e54344d6893323da173c2e682a9253a03b424486550c9a048c7fd9513166a06542cd89f30506007427782c5057e287419b44ef88d20b3c1d28b1681db0c7c0d681170552096427a82c101aa036ca8689ad126647b406e85cf0b9a2fd4a1584ef2a2613c4a4093030972128c5b8915708b227342cd92e3126a226c076873f0bfa296446482c512de2fca277c117255a0c7c0d682a909ea0b0406a80db2a1a26b42e780f91a9226c44a78d2513e634748a284c90b29045e18f82c109ea24cc4ac805f022e0e94493859318e61cb4277459380be0e944ce44ef8b26048409391ed01ba35244d8914709de139c492822316b2065426c867b1346278c5e4893e92b30c7c15291c9058204840938129011e13d449980dd035a47b406d80d50b9e18dc4d689a7145a35bc874943d0cae352439690810446152c9cd918b059e17741d290f10a7a0a1464e91a91b2a226c7b04933a3da036c06a80c30b9e17340d6860d05920b2c903805f157626b45a284a309e23494154808f024e04844d3943d1a9233ac8c591450a961b6626487f285830c7c27a82c102661954328848908d2511c837942f2aa606b4a8685cf0b9a0aa416b82d12a260e941558609166a166c5fb85f9057e0a0c39e8acb0d2e43c464e8d3f12c61b6470042c1863e173c2e689332aa20b4427a895928520b044e3846905ae0e948788b17a89632724e3d4fb1add0b0627a8a2d0946269c160859a92b313d416882d72aa20a948e485cf0b9a35244d88489235e4e6c06084ef09da139ca158959071a269c33c84cf1f3524ce18f865129f636ac499864f0ca219242e6942909ea2cd422c805f022e0e94493899d938e52ac4d949338ca236ac18f864f0c9217fc04780790b9e17340d689b122fe346c20a822509da1cf43608b1700be045c1d2892717164c04850880d10ee526c4ce911f12652e2e02f83a522ee278a58bcabb0da21a345218339074a43c47d98c9c95c30ddc487c36f15c124267d68fcf20ce243c7f9431f91720c7a47cc3bd059d0c7e615950f0b0a0c7c5c58909219e036c06a80dd0c2606b452888f908d2048c5229201088e389c9d482cf074a512c58b490981ba184c3aa83c7240e4a6c8fb91c9058a04aca7985c128ee46fc00e85ad12124152615c31f1716184c9104b8b8c4a0c7a47cc229063f23e418f91c929e600742e09207058a47dc0d685810bae0c842d6833896e3417c7b08ff120da337c732431f91720c7a2abc05f0aae0e82522c5bd0b7e13d44d684f1094a074a18fc8f9148a0c7a58bcb71131e2e2a522d0cf11f2036c0d68e27162e049c094812126d61614a87882b148a50f42df8caf09de01ac6a4918b04452dde0ab8222863f037418f48f9835a2ddc09988b90b02122423494471af2481c8fb91c929ee23e41558259237e53cc5288d3f0b5a0074190833b12c613d425d874d09e2) (ReplayFast.packedGroup 6 0x17cc7d1446b88d6268a564c23b25f12a5630e8a94956b118422f92f5042208740834a47942e2bdc23e8af4938f34cc4e34a2da5a64f7a509c7e327bd28266d793de9393010c4e44a05a9a20df2500c44f271e50a204ed303013927ce1e28ff893db36bc4d449e38fb6272412847cd8f9a4bd2473c03d11cd0e4e1c987778eee0c824edc32f05ad273601e9128939300ec01f8e9c938f065c9bb83f11ea24ecc79e49b188ce26a69f392172735033e0e480ce93472b2460c499d8eb60fca4c9c4a71b4926165b48b85156e138c5b7496f8be249a24aeca0b08c925664f382f2927f3d0459e8ff6926b1b3c9e64933979e2ad2493c4bb25b9249694989f8924317c4480490989e630ea47fcb51189252f46284815902a17621cfc311073e1cbc8ea48dd9e8239047fb48a38afa161c9e141b98372390480290071f3240242218fc091373fb47f38f951fd23efc36c8fea90c33fbc75c8feb1fe2187c77b484d96a20eb462848478b1e281240ac0ab01351e2e3f490c918fd07be10781ee8f0300d4645477580ae23fa271c23109c5122e14a848a8db3105c22146a78c923a4a352c04110c1190642d86a48c034cfc5b945fd8afe2d82133c37704cd16163a8945089cb11b4272457b8d7e27ca2abc6bf1391145e116911e812718ac04943978cea0e5a283c25914110f6e1ed928089df1d2432044e38c3a31b2056c2470159122e01a8774891302aca3243e38c3626a21cdd4ef13d90e3e7f38e411e7d0c6e0a08f3c85a70bfc3fa4279948e257213bc1b30aad08160b99240803317ec8c5801883733d147a38f2f1e92110c79c41ad88f2138a0cbd0111fb63d0c4c08ef8828f46cc7f6411785fe1e02076c01322b102ae076848b045203b499b848b047e1d6408b80ab026e3dec09992ad29fe2c1408b80ed091602ac09982c9191a4ab47bd8611266e1d642eb8a71028e0e6c2949182828f03b4245813301b608fc09b805f13ee4cdc2948317230502ae08b80ed091632643249337028e1734153808f032e030c36c8147022e192407685cd054e023c0cb80d50596017c2458c99015608fc85f8336832f03b42459255232606e407981970052017c1d28921130a1bac4ed419781da464c24594fb266e1d6455d89f709923eaa055c0ed09161d641278abb148602ac0618daa828f03b495a897f022e184411f85850bae16f40cb814701b60354165812104ee06b4076933709920cda0a3c6110bae03b495a897f091653ec99380ed035a122c3ac92270c92484403c92b511722c7455b8b6f028e2e1a0cbc1170c22175c2de858101da4ad44bf848b19324cdc11f81970186036c06a8121015627ec1028397142a1a9a102c5d70b7a16148c689b523aa141c50a4197822e18442eb85bd01da122c95a897f232636aca7d806501e627ec8d18197035a160492d8321075e264a0cbc4ef06c9045e07692b5266e122c11f81970e7616ec08b8ca7040a09e42e780cd192e26cc500427981da122c08b8205032e554c95a823f026e03d4a7f85bb17ea47ac900858506ce27440d6816f06750816076823f0916045c09b80f5032e554c3ac824f13a2081418d8458840b03b40cb81172aa608fc24581370c46364407a824f13a253fc3ac8c732382036c65385bb256a041431b91eb062606b445c8e27049e373c08389091f9a20ac6ca87d2822f03b40cb848b047e1d6463991c117ea4ad49b58117040a036c06a8279050a0a9c066857b21e20b067f48fe71e7e471c7f6427981da122c11f92b512fe065c2dd8117040a048406a80db17ea48042c2827701da06b499b84c9067509dea31918c840b03b40cb919301e64ad48f2411781da065c39d823f022e036c06a812114de023c50a8581040a284c1c78278840b03b40cb823f022e035409080db14de019c95a82c106220c8c08382ce822f03b40cb8623256a464c079835281db09dc06a80db040a045c07682d30c1a184416482cb240e017c4da8fa906ce4c144d883e285a703b428b82d3091208141f1459d8c9a195410d43e389ea3504a898d1f261212ec70642d381da09dc06d80d50a2e017c4da83e3040a045c956942b17ea0e7ca8782d306ce16b419e82cf27522ef4949816f13f115ee1b194ef1369145e13b80d501b6081408b80ed0b0a26d4169857d0b5a145c244864d0caa3e4c1de83af065e04ac06d80d5136a47b406e83c5161e13d400e923729a2415228bc0ed022e081413b80db01aa16144da91ed2a1e0b1490383a507c603745fa911706ce0da498281d50a2e53447d9451798322e8c597864a87c703b413b857b00be081408b85170c1a18447d483e28a2f03b413b8129040a045c28b457b84ee04a4102811701da0b2c28bcbf507c7518c35342d3a196175a13bc2d3026603b432882d1040a045c13b95530caa0b5c27a83c50d62350439e922b00360e4213bc11705a604cc8e491bf0b5e547c0769553252609dc85889f885a7081407682d312fe0daa169c2d30ca2471408b82d301da4bec92d91f7091250f42fe80ed078a0f3489c42d385a6045ca7d820501da0f8c4bf932723850f8e16981170c2246fc8e442d3822e496c10294fb01da2fd408b83670b8237e49169207057248bc9b58b37005e175c2ce83e3287a0b5c1d280ed040a045ca7d8bf506ce37e4213836306d213d4a688d1f092a3ecc6208b4f05a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa3c1438e1c8def4e6c55a4387855e24020dac5d9070e06d437b81b3876e16ac16480d501b6467410a82170366074c2e846f7836a0edc1c38133059a123407c86f726f6535c2df846727ce4c0c99641b585460e1c37b86ff0596017ca6b81b50b7e16f4a7f957b1d9e274271ec5ab12a71bcc37d8b32836b12341c3812301b603549bd94d70b7e119c675809d042a06d40e946ff85460e1c8378133091a4deca6b85bf0b7a3c0c05c46f7870e16ac37b86ff12a6030c14285ab1666386602d8b3d000d254e8378b32870f254c2ec8e0b09260a14151937b1c320b2417783869c330f041518e0b06d24dec29d90ab05e62dec87d40b9a5a60b349e68da30171267e4cf89c3136e06b446d4de79e6238624a9c5d9050a254c36783b7078616ac2498e0b166649b41c3c3871c79254e2ec837b1c16124c1de89531bcd368e6d1939a89173a3c76a90231f763e0c02b848a817302e42334f319d023dd48dc8f86912b22541764f1985d627e2785c271005938167028efc9dbb422490c86729d973cbc7208f989d47408c76a810d1d1d2f0e0878bc2980b301471f4e059c0a04347514ebba59a562a75bc23f225d3a4e9698d510921190632089729d0f47cc9f387e28bb729b460d85db175139e616687570abe159c387852f0d9e4f349cd80b908ce04bc2484df3806e01046f94b0784b2058c12682e904e20ae45834c5daaee3172283c6f30df61a2c283471584b2058c38a4e718256492c7fd4e6197660bec6244e5d821a3ada729cf51167a40422abd1f32a26155ca3982ec9c7b3d2459e90089c6b14ec2e34e2f912a0bc2713cf4d167a403270cce1d1c8239e26fdc4f50976102c278491581fa24524a9cdfb12a5382e9fc90af1835380623280fd137514be395852e8ed3054c50e46738ed20cf21f2c72907c9141e2838a8e8a031bdc33985009bf70e9c5fd4df980be1854365870e9bcf3dac720907692a72d0c5a98aa316a228ac1dc8b3080fb10841c0808300fa254a662d0d1149915862f7856095570dd455545f7a2422d3a28ac5f722950ff62f18d1c83770ff430481bb0a29329e23c8b82985735a4662810d194928a65148ca7185537960e192409bb340347248419202d37267cc8a4d2009370602080371bf5104e0398223082603f40164daf9ce204440898de69b2b1d54aa086569b1b3aec7fe810f1c7934fe10b846497bf02e45ef4c2b945230aa686cd0d1ee6385a686c417083a3862207c40f0822161c68641178552395408b4b059152105400d810113761f2208bcb050ca2045c32480ab1a7e109c47288f509e629d453f8a7d142e54bc5154d3f960a194408b87590c92484405582c9221609e471d8ba129c5288e1e288b8941f288c5074c978156007c7c84c7f964a4492582cb0505523952582cb05022e121414882a9015628e45c38ab716f22dfc27994cf17012dee53682f917512c161548117052213cc3ac80ab224e09e45c38ab70d8e2e0252cc39518fd28fe80190010dc63ffa331c1890cc528f60558278946b44d464e4a0d8bca347208bc2a9022e3db445c49ed967a3aa21cec0ab147106b6119839c822f045c32881ad11ca02ac71382a9147106b608b80ab1c4e0b24154910b035a2de24a1c0c113d91dd60f59240822f045c4a184f526820e940558e2705521dd46f288e51e32123c96981ac9287045c05582c51c4e0aa488581ad1a7d1dd64a18a3d131e28d208bc2a9022d198e0808662822f1dd40558117091e4b4c055848f015618dc13c8ba1089e3f9c71d8ff31cc23faa08bc77508d202ac24792d3022e389c5bd4775855250ac05590cd09ea4d0451f8a0d14b23e2c05582790eea4b4ca7b9064941b02ac5064a3f9fce38ec64b8fec8eeb1dd472d85a1082e39742df92011cd2389c5828e128eeb02ac089841d0eea3ccc2638a3f0dca418a3bac11301561dd4799905320be1ba451f477599be16843ba8f30973b17940e240bb817610f2506d4e317b23074575874b18311a3e05d822289532e7462542378952502a116c237045a2832344c6890d1e166a6bcc53522f92da658f80e0822f045c5b44d4995d62f643a78c1c9a7f2da495f4d1d8b4636348874a2386e60dd4511437991da0de42104cfd8c522492653c2bf0b35327619c93b9067d2da69188a368e2b05ac38a41ad970628e45b48ab700fe06b264bc41d29c53236a1688a899170d7419d4aada6ce25ea210c421155a0e9c57441bd803a06f263fc5f90db531ce0988b2c98db02ac2474517a48a145a62ece411c7d1bb6232810124550a461488e270dda382a472cde511ca3fb2626ca710b3518ce7d4836485eb18cc08182f4941f283c1bb8a3c98574a0c2cd4c05967a383a5ffc5c119f92fde2d591be8d671cf42e186b2837b006c0de88ba97e73ea41b04bcfaa02433a343c15306411a0634385710d012f261188b5a977b01648dc4b8b82ea429a563c61d158d2dde505845e85bb287416e832096e7307c1d68b4296e313249534b61980a0e9c5aa4b599c6a3062501c3ad14052cde60083a918a12cbe1d794be963b1d7c201447188e23b7258bc6fb0de627ca4e3d3e721ad07be10a81ee83cb02ac2ec4197832e271c9bb912283bb07940ee8222961f0f140a992de960f00b40a9c15316ed2c1637288e295971a4c19f45f3836214c480a44378be610da4d1c43d0be7) (ReplayFast.packedGroup 6 0x169469b443f88d2459c235415982b202fc285843e9d47088c0a983929c4b18743d84dcf857e0b3a56cc69d15b108b6a72822d169d2ae682090f291a32ae44688e17050e38a20e2c1c51e9d36de13792d293db27b475e443988721442259c4b309b12c9e8088ef91fb62c9c7a14a87950e4e425d6cbad14f1187e75f901d1df6187c811482182222082543c305150d111626d844498ab15042a2854718a9363e2908a7e84ef008c13b82c29b1b2bdc1828a1697630be45d84d0d9b6e327246cc8d914f125e675189791b19238e37288e2984334347be40af8b3202ba283c24b0a0d0e4e05e839292b31d5c61045ed8d7e2562280c5ed0a0108de29882369593037456445fd8d7e17f24ebc24f1c491d1600f80ab13ad1a863a286a080bb00a48544001800201720ccc37103312db62d68d8e90bf0f0c42f41958da206524e3c24f1b9d24ae1258f2691c7167c471466b88f619aa437c0b71255216e42d886e83eb2ca40fa44b383e606ac0d884b292f3044c0888dec85eb271c17a422d846608b2347c7570a5625e22b0c5610d1e26ea492c26f26810c56189831512492abe557837716d9279e7ab8e4120a5249630a89e712493c3e7d48a669e170ae47854e9f94fa0c1462744f989f229da73cca7f1456147c53b4e358b6607e471a4e7584421cec3e44d858b1236149244e3d94fe0c14628461f8c3e4082299d01b083639320dac5d9013a4dac522801f0b660a141519375218a0abc2e890a3002624042c485bf0b7a1b7471e84c5096e39d41de81b50eae382c29990271e92286c81045338a661d5c0da4e75a6f616cc1ab8f33153d38f61578901013a16cc862801326f64dd415184931d2614d43ab83bd0369110e7e38fa12036110c80f4e198cbe19847ef4e039c0600e401f8eae9c073ba401d8e9e9b1b39240878ec0992b09c478c4c9384e227e262ec9f905052d6e7228f492026408c7ee901d1d7e408401a805928652916266809c941714bc5c9409d813a24d615388148eb715943ad4107820e119a3b2c01529211c3e536830518351c0683d93d31edd1a2e3e887c10fd23f4c1fc8f8e89c7245423244619e9a4f4c80641c7a0124f4c7a4401980321b3c9cd41b5926a1c3a0d9c68b141502c648a820708c102be00f8dd5040d02761c380b10e0208fc0da85ab02d202743ab85db174602bc2af8f0f1aa21d9406e80d501b606cc09185ab02d210c42e885bd0bb238641b48dd9174611a42ff84e3237a46948dd81c7171a2d6a3b4d01b294239323b2d06f1c7a39e2380c387013a06d438082cb0bb629145d147018b5602c40999447015e123407c85db0ba24dec27a85bd08ce13c416680c1260626ea04ec0b1013a04cc2d581690596017c7bd94ff055e17449bd89010b7e16f45b5957b13a23b3c37cc757254d027604e92ef015f02c42d582cb20de1be43808b32813b0e1c05885ab02d202745228757018602bc39987f3066652ba057c5d906f602c42d58169013a291424393b50eae048c09581b301ba0b249bd8d510ba216f402f84690bfe38f45b58769067a12ec4e989d100a602bc2718c591c0502be271937718b23f4483a907b1cd640ec83c80af006a1d9262cd1bb074e0bec5cd4a458162048c05880db01aa16ac2e8805f148902769bd8d510b5617442df906f1c7a39e42d585d10b7a4dec8378b6b059a50bc2df848d01f2119c04e93e689c72cc45518b5109c62c8a5d5c9d11387198c27a49b7806a02124cfc5571a49176e2df94d6816316ac15793c3016113be77193771df10ee62a3930c82d30a8c2e940b1870e06d405885d909de1d5c2ec82a30b56007c2e8937b0b1216fc2de8e6d17463ccc4e1816916661b3c914837b136e236c8dd83b9175505a602d8169082e107464944ef89de06d49fc80b10b5617442df8ba30a67270c3a6837b133d05a602d8169192913be15181b501620da41e393f90b5617fc2e8937b0b7e16f44b982ef05e62dac73682c9215646ec8d285f709de3162058c5d901620abc5c740b9a0fe420c20c8e748163124424982a30b5617449bd85bf016216ac2e885bf26f60a8c71e833307861fcc06180b88163157c1bd84910eae007c299870f1e621b346ea859919d6473c233833d01622e2a2abd1f30aad15f6a4780ff020610422abc5572a2615f4a4441b5870e06d42d587570bb60f0429c9229272e3c3c2e885bf18ba3cc429980dd0921317671e8333011514ce1e0805f047a48a429c87570a663cc467580df08ce4a4448a45db8bb61762444cf511f420a2c72645db8bb6030c4448e3d06661fca444c5db111206d43ab937b0b5617442de8285059636349538123054608fc164870f0e6631740a989d306793176a1a810500be2744029954f1a6631747a193cf1c1d36362af8f7b16d522262ed82cb050a06d43ab85ab06d217449bd85890b7e363459986cd19d6222471e8f369113117c5368c131112306a79bcdd50eae12442af870f0d9a33ac23380b124823cd627992da8bb706d43ab85ab0bb608fc8378eb7025e03cc79a86f916653cd62d593cd0d9e2cca2edc3bd06d20b341558f351c7a0f1c2ed4f35859a0aac00f82a3036a16ac1b485d126f616242df85bd1e62176c799c757078e25645b582110ad53cc67498e789c3327d48c64daf822604446f441b5836a0e1a6c6c0c31c312ad66d78d8c8dff)) (q (ReplayFast.packedGroup 6 0x44c41fb8733227205dc1d2848708d202ac15a84f30f8601721fbc0ab0ba216f42748029024a205415285ed29d6051c03c84f3074a02ac243846904ee1cf43ab875a84ef0f14055805d056a4bf43e1405d95e22bac56283f715dd00a6014827701560abc05582d1059a16ac30b87090df100a606a8815015600a421889a680531a9c11f8815054e0a940908b0f0052030c13b9435011e024405580dd059e4dac1d2805d10c223e42b587270e5636cc1579147079e13cca1e90f11d16226a47cc0c326d623e43968b710fe523e6090823f102a0a9c4e98153098e0cea430c6a704ee23e2353c15501560e1a13bc2770d4e02ac15793d48d4f205413b8121047e093443082c5054e274c7404277902a0934430892d1b5608fc8bc8b030046093405585ab058e1a9c9e682770b7a258c74142778be20b1c1268a9104ed258e5b586f8925b02ac157823f22f23d846d34861812227dc4d380b51b4d051e09480ab0bb20a9c9b58285054a24b40a39257015617641428963125a121c21882af27c213cc23089ad0dc6081c26784b90b5a0cac5f990f110c126b605589f11869258e80793d31e9d081e80893d31ea1051e05585d908620abc0a38129090e165a0a3cd91011e02448c582a7047e0a946d380b7040e2c3c87881471a9a41cc906492da90a4afa476c5bf191d213602c93ce8ac3117c232821d0ac1205e327865100be11623ccc55f18da4f82386cc1b14da11d460947018ca24bbc34981b48cc7184c04e460797220be42b1ca550abb285c3758a7c8a9f2c8c17c8a2a88433a440278dec86b301fc51c421591760d620c4c0ab08c5055611f8bc4817302e403b80ab148902e603b89db0172326405c82a300ee0c940aa8189255a0b3c05582af084247b406e80d500be08545c544219c5a469c6a893a8842b0b3c4a192ad050a02ac25d84c909ea144433188d308d6387c84e9085213e3e0c84d80350dca286a0c4c0d500be08fc09b80f5171502e605c807702aa0a8c091812b13a6017c4e140b980ee048c09589d306f6055402f836913a2388415191ed0372037406a805302be0a14082855f097613cc38988a92af605dc10a843901722dcc79b8e25279e46aa05cc1b911521c4c06e80c3050a02ac05c8421194a21340c482fb075a2c8a210c0ab13822cfc47684210e92129626194e7294d02e638980b90e0212943718f7127a641f2252cc4716aa2bec0d1879883132ee44264155865e01de0c480770266511c0aa80ab1c4202746c385bd062f16fc54f418980ee055416b407782aa02ac8f6809d059e12940c482af00be0a8c1bd833d0a9e01dc96993a9062e2eaa03bd4ff255a0cf416780dd14a2036c06a80ab055e13a48f6805f050a11ac8a5856327520c5c1ca89d113ee01dc1fa88170dba1c3439f855d201240748138efb0c0e40922aec053015604146f38e610aba21cc416841f26ee3e147748f871efe181e2f186068ac727046a883210e622b9c496454f867a02ac02f8123025612340a98baa894b47b40c480ab013a055416780db037208fc05582af00be0dec19e84a529fe04dc8a780f5138e4ea2252c0db01aa08fc05584e90246158c0a9832113820e54751954910661cf20c4c155015647b404e82cf055e0a8c0c494ff094a036c02f837b067a422418b89d113ee3da403b44a5a55a036c02f823f22d24a9c09b93a90e4e4c4c4fb418982aa02ac8f6809d0546062406e871301b603544d6418981560abc0dc914b0256048c0aa91ed013a0b3c274805f06f60cf40a989d10642270475181891db905561de8154837308fc07c8487026d05561bd82a306d20554099846901560abc48083a5075e0eec0dc848725a6294425290fb11fe258c6248adb09fb1c7c27e44a58266121c25241b9826602ac24684891d6e3d820aac15506460e941dd82c503720a8c8f680ab086250d4a7f92ad06f60a141b480ab09ea3e6c4e8866308d6071c252c0ab094a23fa0dcc2c50776055492a94ff255a02ac15791ed08620dec1d282a3047e04dc2a789f71b2247040dc90b4894b0bec5c841b9894a3dac5d181b89ed750d4745415586f60e9415183bb01b603541628155135b02ac24691ed086213d409189ac82ab02ac157848702460bb406a80db025624048f68f3708620a14082855f09e61364454815513a2014c7458f6b194b329461acc3518a2314c2728c3e9d1702ac5c882fb15ee314461d8c4f2a5e2d425c8cbb717221bac5624e3796a211dc5a747d98fb22e4264cc0ab193202725dcc2fb1771388611f80ab013a4dd49b0912f059a004c2f882c3270a256636789589c0f38847458e071c6d3dae60293cf225a3d0a738c0ab2a9d26769cd93e7076e26724d6c9ad0cc639c24e1c9d10156270c2464df78dce37dc8194f67a05e1b948184a599486296439e4e2d8e561cc438646ff8dfe38b27b0c0f327bd3d5e2d1921b26c53c9e36787570e19211e4238c9c8b87170c20a4e1f9cf64ddc70f439988ce02fc793821a817b02f410d85f907313d4e5a882fb16451ace37986fb0d653cde7c48f789e6745ac87a4f31849601d40164f278a1a10f278ccb4509e13a060a983369c4b39ac7fb8e811ecd34de39692b28c0f167c303910721f932965cf8dd90dc61da2042c03707e2457c0424c49969e31247128bb2990f321c652883f18f510fe055843e8a17) (q (ReplayFast.packedGroup 6 0x3d5403a8fa502d2410c4b087b50f821f44001828705923f2c16d83f90fd24114064904682d34dd4001cf551d8e01d47d2828709ae000c82185a912c24b9c3de8fcb0f0605a420a400389ae13342628f05209e12dc0e5904d0286000a26bcf5500ea3e940868e572336410c241c28727a505a6163894280eb0f2472b80751d8e3f8c7aa803b052a05a43de825082d3135c82185af1fc601d476383c91cae04347aa82950ef205a48228059136e133478281930b8505a6425878309ae410c7f180751d8e0f2472b810d1eaa0a541258d752a2611040b4904b0ade411c24e90512726440431f89ab0f72120c2f0888d0c0a0eb4334416989ae410c7f180751d8e0f2472b810d1eaa32dc0b444d79fc601d476383c91cae04347aa82950b521fac3de87790f06206c20a84d72096171469090448b8b016420c948a89af10746cf44159d8e3d540b4cd47208d01d63318fe300ea3d5414a91ed167a410a03ac16909ae411403a82a3260a1c842e282c505e101d626b904500ea170420a816922060b144cf44d78832135a0b4c33d02d2198e72b83c9854a20520b4c3c920a213348218663209619442d581690671198e7aa8cdf1fc5135e8f6904287932c242ff903d1fc6176405583c909ae40e2319c41b2aed171e3c1911c8b87528c81c453b85b62d9a29cd36b2085135e38a832f1bc913462a685c287571b141d590f683df017c3d181ee891f017c8f343c1878207ac349944888ab00b413a8320861727c40f5c1eb0782017c05e86150c1e115438186fb0de6123c2498e0b0616198ca6b937b166616f42688b170436084c0b18d8303e60cb46ad8d730686236a247c0dd003242acaaf44558616123c06f874b08aa123c1e08047054e0cfa247c3c11072198c0b9833e88bb1ca422e445583d61762206c6fd0dea199c626430ba6ea38d208ac235022907ae05580bd03d6123c30983c11b2907ae0f5853b0c4e184c3aa86770782017c38987110b8e16b4365886f0b7e3c4423341eb8c261d5405583c103d6103426b8d37192e0b5c06f81e103b22bf418541eb8c260f0438981eb05ad10360f5861327c90c2e2d691bf04cf0ccc08b41b3815646fc04d8116817b48a413381b302e6159c3ab8539078223040f9928f017a0b3a133c2670156007c91481b302e6159c3ab85390782171c06f81f30e26325c2d692010b0217040d5830a8797168c55643bf8b5e46fa133c1730a72171c9148267090e007c0d981730ace1d5c29c83bf0cee0f0446080df03e61c4443782171652119c20686910d950efe0d9889c84cf48a4248853902e61ae20d9c3bf036507de13383f0836748a429c8173036646dc3098490836721fc0b992290ace1d5c29c83cb090e007c1df81f719aa07cc9ba821704321854331860f01be2ca444d801f08aa06cc233445580ea115420586330cce1aca44dc6151416226a43fc1732452159c29c85ef216621fa47cd16d07e1227629c9142913737e4206846690c341bc05c414b82963fea419c03b1a56508a3e1c03b006a378a3adcb01296905c60b88a5b19391d2e0b880508c171d542d686f30c1619247778c4c8e13234437c841d082e30847158ba28dff121487246f98dfe4532353c30508f60472246cc6d091919ae1828b8d0a9108ce119898c85a70dcc169461786020dcc1ea454b82f64ba2211c0e70c3a0bf4335431f82f63b3208ec22f00fe1d341bb94d30239023e04788148583205409b4277901244ea133c9c9139907ee863926e83eb0bec5408646828f0bec323889d241104b611c823115e9049602f8a91146902462d385a920c500a602d93d3000d00660558431055e00a440a82a5011e0244153828526d607d4094848d25a6051c09285ab29ae4dec30b85bd0b7e4aac00c82c71e06058c02d8d4d1a7a32cc6bf8cf900c2010c5324125828e205415280ab005207d424692d3025a0494094936b086213a40478091054e495c16881fb04ce114406093e7273a00b42a588331339099e22081052556033413341fb902a0a94055802903ea1234969812924ae0e940a3844108d24dac1538079020a0fd406491b504ce0b0413b83c103f60c7a133cff31fce3cfc75c8feb008643ba00cc019059907d69b58029102a0a9c14280ab028e07d4235905b27a63d720fac14726d600a440a82a5054e0a1403c92d301f2346c0fa826707ea0fdc160ca5104ef02ac73082b52a9e108c57b874b17cd099e1428465019a0b020fac815054a0a9c7b641478052205415282a700bb3db4878402981560abc0a385ab0052185c3ab94d70b7a2054092896b26f610c4243936b025211a4153823f054a023c048828500f24f84133827716663c0c36781f500ba0fde7f393d31e7d0176878934100ba0ddc8d291bc84ef0f148788d4c84cf4dac40a82a7050a099c1e2805b21e24f4c67c426789e600a4055848727c20abc0a385ab0c2e1d5ca6b85bd102a04944b5937b08624dac0948469047e023c048807916663c0c37986cd0d9e0b340fa89bf242a136489c815f02ee02ac15a805d0f86099c62c8b4a828f02ac21882af0052121c9b58125025211a440a823f00f20b440a39257074a0fdc2d693e10d4e2a9c15a84f304ee017489c81770f851a9e0478091078e294c01689d31f2d0fde014881502520b4492b8147015613a409282a5011e024403c85d10bda) (ReplayFast.packedGroup 6 0x17fc2669375099612dc7918e031daa25e42458f83213e426c99c87c5127206440c785a70cbe050c3da82df05c20f6c3d993d10bd21eb2129c6490156408c2c885ab29463eec14694031d1e372c327801f08b219bc3338a431f06426c84f90490b4e094c01a81490f7a1eec56f8793110e0d1434884cd26ea3c8c76a848b062a4fc43f746918156408c2c885ab29463eec14686490c9e372c00f84590cce427c7c185a704a61ef440d86908b23372c324864f0156007c351828508b2199c521833b099a1642351c0ab20da16ac40a81b3141e4dd44bc4691950a4232146c28d051e41b4a018e8e8d0f16248a28f3b13251a0e10e83631f7119de7b1906120d641c486190368cd309249df4663947e37dc7b3435f830e0d7a323c377163518ce01b808c8c2f016c307c60527a5182e00c937c8053030c26680290c0b0a1440a895a8c07058c12c83c5102a13341be81168bef006415445e18082059c8c283f08b6316c43058952858303dc160457d8afa4bd2261cb3d1c263d6c5de8f6486b7054c343845506b62c7a252c5e5223244321d3d29911790c5632f8682835b003c1d3819915c506a63a6837505fe1a8a0ccc00f035206b41bd91a509861d341d38bfb033202ac6eb8a60833306a41b4800f044e06b48d2874d06f6130c1d283a717f6066440483d50bc22d848dd8c590d4e52545308259069906b600783a7035242b41b48bfb035a17dc56791bb0156298417f8c36835b003c1d381a9234a089c1b490ad17f61d3404190ed09e62ff20d4c5e116c206a430991bb234a1d3400783a500be0ddc3498603215a06b419f833902be05d447e84a5062a3162301c5e116c206a430991bb234a0ddc3028602835b17845b0860f0c2a0e9402f817702f23c3c26141a98bc22d8434985e116c20e9422e8e2d035a06a40f24605a34a003c1d3830117f608cc363825926822ff2301d1a50e92003c11384c30c2e2024295c8af294d06a602f833f03520ce416b814f059e070c3bb89d104e235420d6c3a50bc22d8419f8de513e106a602f833f26520ce416b814f13a1003e5a9800f145602ac8dd8751154617845b081ad06ee2d3c0d484f3169506a65518155090e2d0c4508b48801f003c5a985e116c21d54309852b074a180c38881a913e1180e3a6852b08d217845b083a500be2c948568b4305fe0dd40409439135e180c5a7452b8bc22d841d2800f0c263652007c52b237646940078305046a1812295c52b2375181643e858586ee2a8a295c47b168508ce04182310ea2484c30b400f8e3e1d4411990ad06ea1af4007854884671874591861b16924b4c1378b3106de152440488af0de106b611986d5035a0c04856423388ee2d0a0d6c3770ea60e940d686d50466130c17d8b4b06f6249459142d38c2617620d4c4690a32161451582d306d206a458c82ff227e18120d4c369046a2cec2f08b6108d20e941bd8aa3234a2cc43a68179035a2d3c2958b4d0a8606a40cc88090ee615240748b510c0712145a445858bc22d8423483a500be146405580db024604ac57391bb154608c42c290ad0abe17dc9018875112e191c59183c723b635447858b0713a62a0c19e86910af5161655182310ea211a418083730c2e44fc4058b4f112e121c5a1858516910b4e16986030c650b4e5158b1908d2157c2fb82d3154518ce3198b230552513c5df463396a611a40618a2b24e21e1c43a82350a321d342ad86058abe2d3a301c55f04b228ac11a85e116c211a41d2805f0a32030c2fb87530ab621cc43a887b0fee1e1c4079271164609bc5988b53145637542cc869f06de15241a58b510612289c383804b13f117861d695848b8b2c1470087628aeb193c2d58a710bad15be597837c8abb0a249c545399d564f4c764449f8b820a4224ec2972179120e2d685d08513197c0a18791110e30a40b286830e82064c4a4426d8bb246fc08b40758b4e00d414b897a800701d47d282891cae015c7aa828b0006412c13690430b52107424193ce84db1334136448382263f8a144c53904da006403a8fa51eaa0a24744881d0f7e25847f14289808e000c8258417250e4112136cfe300ea3e947aa828704da4f4c821426d85123c149b5826d208e16bc03a8fa51eaa0a1c001904b23de431476380110ade11048d0426d80ea3e9472b80570006412c08985af1eaa0a1c6ba91ef1d8e04cc00f849d20a2168c31f936304be1ed487f85750f8207242ae826c85133d54001904b00ea3e9482280611fc60a1c8e3904326d6395c089841b225505a60898632801b0a24a1040039fc601d47d28f55050e000c82885a3001a1ed44b0942120861334782400d8906411c0b48f55000641442d180751f4a0a1c3e887c1109e0fe48228cb71a46113c8218fcb00861794a0c82b31d8e002400691570ae613dc207857709b6127c273904c890717147638f5523da410c03a84831f49171600190511eaa168c03a8fa5050e00ec9b187b50f7a180c3dc41699eaa000c82885a300ea3e9414381691d8e4d8c3de87b90f0622342e2904715ba351a2e2c0751f4a0b6c7e589430b870ebc6d144d7858a250a20ac5a312e225820b4cf5500ea3e948f6904312c21ef440d8043000622c4828400380ea3e94001816905b60b247e5416980ea3e9420a8e5700ae19442d58f5502d2410c02185a9050e15cc2db85d0882b)))) (q (q (ReplayFast.packedGroup 6 0x4dac78d943d1e3a105c00c8b3d0526077a064d36b1e363c041528ef112c21ed43e0828501923cb400080ed1d4e0b2477982db07f2176c78e40ed81923cb4152936b1e363c0477889610f7a1e0c15380611e4a366c08840c9854a4dac78d8f011de225843de881b008622c2030c06126d63c6a030c019102a0a1415282a71dda3c047788f0912c21ed43e0876524ea032478e80610b720fe4526878f05b20d041a18ef300060a743bb40c9902a3bb478082a51de225843da881f01da006403580c9287a16fc4be8f2108823a9c21694d71e59044677982c7067d03b600c80ed054a026a076c6511e5a4dac78d8f010c6e3bc40768f21082a3bb2076c6550c9a3c043288f2d26d63c6c0888f1d1de204942d08eed003203b42dc80611e020a1c021857305b20b6c77985fb058607240efd4031e1107261b4829c824b16e4030863719ce0a1415385cd0b9e3bb478487eb082a1ed479087c1149a1e3c1a18ef30006290c8d741118ca23cb478086370092032477682a51e42105477840fd889e4ed2067cad105f2289205fc97d26fa019403381de804729f450b86c714e9000632786490002030c01184c5015613241658651003e2b0c22c400180461324000408b8a5213d2000c0010116008c26285190c92194432785ff050a02ac112866f0cce290c07e80bf019e3dd40888f42819f199c52180bf050a17fc28c866f01fa278c4e487b50f7a1eec09c8887024a0444067908e824b199c1428207019f290c3378659269e169c34280cf1e2e3be408880be819f1e0c3c985190bfe41040678e8d024a40fc81d8fdb058e364c7e441258e82509ca12933d115a529a07ecec51d3a3ab47698ed10292260401f82510b4e286c87987b50e82539409c88c50639000604586490ca2193c14280ab0002089452180bf0cce0cec9e994031d52507c75740018116008c26286490ca2193c055801f0002131c22c8a43050a071c05f833b021a500c9bb8e1c8003022c01184c50b9a192432785ff050a02ac112866f0cce290c00080bf9486199c786833b074a0dec2b140018222043c69981f726ee00044098f4b1e7a383c2228cae8117008c262865100b60f1c14280ab0116500c05f8d0919e231ec20e8b7a817f4f4c02d408b878a43c402d937719f100069e98ea91e8a3b8c7a88f3d082e1a940e480008047022c0118013024a17343248651050a02ac00f8427045a11cc1ff80fd09c61f240608435059a02fc16683bb11a632fc6a28d111042358a05fc0bf28d2008c00980ab003e104c1dd8240845b194404580130b564314142822d00b64f4c684422d8ca2094c055801f0c9e19242e681250116004c22c84270b5643143338a431f6a02ac00f84f50d5212b40b988d2811716ac32486510c9e02ac00f8459045a0a3400890c502e6022a146c44d01164dd4607422d8ca2193c055801f08b2192421381250b9a16ac142822d26ea49041a2422d8ca2193c055801f08b218343248427024a17342d58285045a0d1414688d3087a0f6c1298c8d08e6253c170428d851a2d1427a422d8c1a16ac32486510c9e02ac00f84b7218a0044116872f0e6e13441ed86871a7e144a1edc60d0ca2192421380ab11a610f4129845f08e508b62d5934b0c1a194432484270c9e17fc055801f13de0a34469843d04a625e42398bb51cea435c646854d279a1b041d28a7914fe08b48bb43459f6a1cdc02d828d27a6234c68842e18156007c5c5408b81163ed2112c6510c9e02ac00f8458824b0494112868d102d0896055801f0ca2193c2b58213024a13cc108820d256217342d5864908b228a48a28a431e1a0ce458284cd2806528c870848a824b0e94092869709e61944327856b0426084410682250b9a16ac32480ab003e183422c82cb058e3ea432c866f0cce451452191f50b8a2c14170871707b50b861d2834506d251541704345867613348788b9105f20d42170c3a52806528c19782e1068a2d6a170d0a30885049627986510c9e15ac1098211041e08942e685ab0c9202ac00f8b7d0e7a166c36886750cb219bc33382e1024a3ed49ba853b074a0b1c787934b0b8a2c148fa90a306760da4a5183db0aea110e5db82f91b7e4d3c29984428aeb263ca2a869d17c114ee32786510ad6084c32486750cce0cf2092c5ab0156007c2e6864f0ca215ac1098b7d0b36133417080ab003e193c328856b0b56163c10782851e1e04941d2832f0596158c878853902220d42092c58f0b561944327856b041e02ac00f8f0f099a084c324873d0b9a27bc10691450cce13cc10892b1024a500ca5190e1160a122e0d68e6d16f646f2170c0ab003e193c328856b0c9216ac2e689ef04220b84a0194a321c2122c19784cd0c921944327856b041a451427992b101562c1472c8b7b035a39b2245c6510c9e0b842b5820f0c92084c52185ab29460d9c10890e101560da42e6820d228a19bc27982251f6a3c349ba83a50b8a187c1a283db924629f21a2c2f917210b8632786510ad6084c3248a430cce0cec26680ab003e1924328864f0ad6084c521858f041e445c333833902de05d41d282c71c5e181c72c428d8da2086c8a242538156408c2c885ab29463eec14694031d1e372c324864f0c6e094c2ba85d724221b042db909705c2423420c8a3712f20b247eb82ef0a750b861ec8fbb048a3a3c02b902311f6) (ReplayFast.packedGroup 6 0xcd41948617000e346467a88e71a2911c60008602805300a411283c7150d117e30b84c91a21116601487f288a717045e744478ea21e5a209c28529c602040418a1684cb157c25a8bf8849316943b640558cc200cc20a8be317821b8436f80551025070602083d70cc20504209915d09ba178437086df1026206411381c10272221ca129427269205e4933869f0ffa1ffc3fd87f70416220c1a780a10bbe0992054c0590b720a3c3c740558d4a25a41138139284e0684a128141049201041eb84470716110c02a80a90eb9111e29587fc888b050c799444396ca22d4a53443b85fe2982217c27921c2241220ac50b11e1104e2cf868523b24572206c03127750bde2cf82f70d090b9630e82e48807030c03c846927c50ffe44388cc8707168c1c143e5880e15dc46740bf825202fa1edc29726ad05369ab800b1215052e0a6814b1ba90eae0b9937c873b4a8c87a4393805243aa160c2c123d50d161ee8668842b1cdc10a43438d5624ea18ec02913d10a763ab829c861f1d6437f430b85d6179a0abc157072503ce05580f285b7006466c42d38a821a820f3c1e103cd025600c80948163011405842bf83ee484215eccc508050a763668974851b0eec14642618156098416b428d815603748e2826181e60b32129ce7116f50946290918f0756200443885ff05561e8463382d0849b173c30983c3076e111c64b8dcf081908b61bd826083ef000432b41eb809607a45b441d3815611ca07ad0d326c903ce07a823f01e60b240a7c019225d03d6079814f03a603d430a9474829f053c07940f58be24e1404e80f303d60b1c15b884701ea0b2400c80f3225e226413d8c0a83a74b4c246414f859200648a040f581e60ae416381eb049a0cfc19c814f134e0aa42d582730ba103ce49082c903d617c430a801901e6218404e84cd218a004c2b782c281e70b2400c944703d60b1c1268339067e053c07982bd06322a3c5c5801101ea074a079c2c703d60b2400c81f70c2a17c49cd82c3003603cc0998469288e14bc1f285ff0912119c11682a906ca0a444c2422da60a299c6864225803241ba0fbc4c9098a027496741eb8d2625ba012c6130c2a07dc112802503d6174c0d6822d231220aa0fbc61303ee0272112c61318360894180802516f108961de8fe512660a140fb893e83bf47cc1558acc804b184c2ff81eb168608ac1298251004a08941b481de84a7184c60d86152a9e0c1453680f70af61624a6b402583d62d0c1158613183617fc12880251751077e0f5828513660e940d686cf168e077c15485070b820ce418c8a8e83bf07ac00c8bbf03bd09460f58b430456184c60d85ff045a2a4c30d94d718261704969422d8c8206b2112cc1b1752553c54a41f78c2618541de937503f2466c349833f036a218416941df96f2184c30a83bd03be07dc0fc8aca83ef184c1e08c1b14da0c141de8225127e184c60d8a6d060a2de40ef81ad0c8207dc95f42258c26306c536830513d907de60d8ba90c3a29b418287510bfe07dc12c919f22a6224c32141f783ee030c0ef8225017a06b48c48ad4844b0e9460f83a917f60b3415f890083ef077c60d8a6d060a08d42ff8c191c16124c0fb8ac7175107de1828fed183208d42ff81f725a611c460941f784de2b520efcc1b0ea217fc5368305046a0da41ea880b112e191460988090fee2bac1bd8bd9183a4c3c12c92d3152a2ea20e7c4cb013907262df80012385063660f851b182d04962f58634822303dc2bd40ed8ea21d1c62840a7a5a6172c97a4077889e1e62030c2850bb1012601a897b1d0a1ed423a8b1c800703b403080a7009247b40018ce71e0201dc792813327f101de249848d25a6118c03b82a881db16bc0019474814f01247048eed01da16bc00180a700b2175478e40ed809238242d78003050a0a2c2e98ef0814f012470491ed1d4e029c8958eec814f000c082810f09263c92030c5af218a004c0088eed23da3a9c0248e090006029c0768f2d1ada044414293630f6a1d7c26284f31e564d4c2e882af00c23c742db8f2100b24e92088c0030bb103b62d790c5002647b4753800319ce131425b8f2b1e521744a7585bd1d060c2c7818f130d1e073c4dd938d1e41029e2d790c5002247b40248e090006339c0538f2d01963c7420d8f250aca2ccc6c394eb0e5e3a0c18586cf1e0606b478940a78b5e431400880a71e3a032e2df91f0814f3bb42d185af218a0054009801123da3a9c0248e090006339c20d8f25098a13cc2b285671e562ccc2ec85d1055e0a142e0936300c23bc43da8f210f8210f4286843b149a114c1a0818c80df0a1440a4061814e4d8c21785e31066147c7ab400380923824780806f1d4e043401880611e5a18dc77682951ada4e4c3da87bd0f7204e43c187e5060e0b6426f92e7132e032c2bc85dd1de6027c161837f071a0c3c001406f9dda01bc8f68f1a80df01247048f01052a01846b6803512f61ee44468f2d015618dc6738cdf22223c9479080ed08323c742df88ed1a4651a4037859903ba0b3a076cf01009232ec70440619e02018414280491c120a3c5fb8ef080c303b475393751e3601843288f2481db00040248e091e0204341ce40c991c229fa030c0611dda337c78040619c1201267768f0101da03249b58f1b00c23c940248f1d25ea105c4bf94fd167903b678080611e4a)) (q (ReplayFast.packedGroup 6 0xea4156958b0a322364404940b281a217424a8a75263a285a0f5c0c902ba39540558a390eaa2e2439387e114422dd41d48cc9194e2de20aec0c902ba4b4c5fb830e82bb2054064822102ba18a40f582152a1e5414a7b88b90156086431b826521161f4c14a8e5b1cbe010c1fe426582ba0df210ac5af042907ae0ae82210c2207ac10ad34b218a0044a79837d052107ae05580c90c22088410c88150429057640a81eb015603240ae86110442086410ad4f70ca246fc38441eb81921afc314815d0c1a1d6430889f32a0e184c13c837f17da13cc2ca9183011612dc10b851082bb088406486bf2a1e05740f585af26d6175c8df8fa905ae127c19190dc83d7205406481eb057218a494986bf17160324314815d04ca16b40f5950f2a0a088472a821484cb543c35f91bf1f5209b49af90dc842b001c055841301921d643149127042a4d7c0288cfd0ace1e642798e11162213641439377137e0ba471442159cb64ddc709415d8442032405581eb057218a49498815058a08548f6950f2a0a53dc13c837f0d7e09940ae844d248105760648629252618dc35f8289035a08f40ae42899cd639cc7378dc107f9057606f8cfd136a2ca4189815d252212fc19e42658eb2032440a91271c2a06b411e80df1caa33f4709826525210856055841283d70324314950f2a0a088417791bf0b5a16bc40a821509ee001c05580c923ea084410e82cf05a207ac07d863705b20eec20980e11c0e00bc1448e3307f638c2144c78b141a386a10ac007015603248fa8211043a18a417791bf059e0b440f585ad042e1604a87827906fe0ef436d826b042a322a13cc2210156032431486bf08760adc91c82ef042e084410e8279015610ec0648629056e2ffc177427984f609e43698abb138109e613d826b06ba217a110cb7f16f202ac51c846f01d208d455b8e5500fe066c2798b8083132e1c0f282ff14f904865a98c0318a627744ec92728193032413c8a8704420ef4349812100be0984a5d837b01b603540b78393248e3ddc19c84550551049e06a8a5a8243001c17b82790512032415a874d150e08841de869304c2035409080b9055209644644121800e017c1c98121024e062217bc0c90fb109e613c80c91772314216fc82f03710a2606493aa84f31b740648a87056a09e4730828d05120bec57b837711fd0a265629535164509e60648a87051a3d4c06482b504f20bec562952f123109e657b952f1211032605586370e8a088400085cd0b9e0324122c3af05ae070c6e7859b0d1a0c649ac924106790326055828904f2032412283a917360be4530424581560a2439c822104f203242e785cd04620ddc3a682450dd60f4434b871b0d361a74404880d100a22bc40187f90d7619ec16f854f02e60eeca5d860685bf001c31b87450156088406694bd175a1d6439e86d105ee147c16f8a0285ef2ec453b42df834613ec90f93f31a1649dc4d04279844202ac31b8745019a08941e0869704f1093605586130eaa089436483bd13e21cbc4b281c3049a0f046ea8775177e0cdc154835d06410a2656282f9142d09e60d682458fde1ce2112c0070eaa477a110ca3d08c5086e00384b1089e087c24685151dd613b42b2821a843f113c2074107a736041a10cc2ff14d9084e31392f50dd9069e71c87b4832b16bc8f782608313269c0a9833c82c7006409941418032124a05fc007017d03d615b82f105da09c43988f0715120e82075c17b258a152a067c3b71e4d016e3948ece80af2f1c5bc402994664c2a003c0f501d6015c003816304b200a48cd8701055100a600383c3078e47b4168939b00ae001c8f685af01ea007c10c82d7074a05042e6819501ea001c0b1825900ae016c8f691c5259a0aa44f882d7074a05042e68637065e428c198935f0b5e007c1e3802904a61ccc1e28737096e19e42cd85dd0312033c0d3807f1856328449482f6834f297c4c78a98819f00a41e380ce831303d40c481a702c6096402b82a906d203d4075846900520f141e3944b28aa2f342798ad8834f00a41e389ea8313058c12c805705520da407a80eb08d20a141e3802904a60f0c1e28189190e01fc5188a4f14ba2a34603948d05be05e42a1889e8313001c1f38163048a1d044c783d10fde202434c869b105a22bc20f86bb07b2293433f876e828303d41e38029078a309207ac019000e088410985af118503ae07580070e5a084c9bf40eb8e76015c39681f7000e087c39b85af062e174202dd36b000d015e014805702c60964110842e80af0f1c0c48029805235a42658006805333c402d8cd10b4e00fc0148d4d02c618146cc877f19061ed43dd87c1109e221c02b8d4b26e2357c32f814314360c5424d93570e820a2407a8a4c80af33c402d8cd10c0a1dfc3dd88870f7a1e4c3da884f02721f040b180291a9a366464180570b4e00fc63581410cc250941128d5f14360d14173935121f20c549ab8741034e0a24113844301d60fe2112c4b7000d016e26680068053001c1b4816304b2288c9b582a8800f001c014805b044a0f1c13c82d680b7030c22c4007800e00a41e387f30186089402d8279950e058c12c8221000210ba02dc7f3018608941e38a87078e1fcc061822504f218dc1e383c30fe6030c168939b00b600f414293d31a0a3452003c0070053016c3078cf0800f00a4238805b08be) (q (ReplayFast.packedGroup 6 0xee2026c02f005605c406482a30bfa24044e08e3d06d2061402682d10556523440287f924ce0884530404d805e05c4064802b054617f448080c7066206146c6816125a63754162914b112a013479b80c902e200ac15182ef0c620bb496982a7050a0b643878491295a30844bd93d30f6a1f043458faf1faa39dc0549086818f00bc0158171019227040d682a325a60a9c0e182d701c216640268188818b00bc0b8837b005500be01580c90d7e18a41328279018a1464017826f042a252c2fe910b1b46085c10e80070b9a173c32a8d291f52296486d402f818a1464064802b0d7e031c3ac802f0c262c949cf402f800e00ac06385cf0eb2032406285190c521afc075802f0b9a0a8c2fe910b21c2166c15c80ff17163ed2017c00701d600ac06385cf04f212143ac80c921e2031428c82650c5218dc14286bf0002173401780fb05a214e415d86090b3619bc5218d850cee0cec73c810d02061ab4970410389d6223c73140fb800e0324a078dd52482040a017c00704f2031c24280c9005653dc2e6800101d6173c3ac90f104ca06b431486370d7e199c2cd857b0bba0aec2fe80fb05a2096415280e11a9200bc3e98d1d211503ae01580c70b9e1d6406482650c5203ac2658007218a07e400a8103943a0cea075c00704f2031c2428759019200ac87880c50a3209940d692cd0c521afc38085cd0b9e53dc8f682a306ae0b442fe90e11b46166c07182171a522cd473c8575198e2d4c57c8c1d180e03ac61e40c7818a146413c8265035a03240158287000e18a435f87550c262c9438585cf0cce040c24640c580560324062826f0bfa031a074c37b1249031e064802b1296087435f85cf1e1d03160cd82790242121413281ad259a43c40f78aa3142e246c48f8ad715c62bbc3a6958b0342151c07489cb101a082c09e87a502fa45ec06280c70eba1e340b241efa1e2066c13281ad259a18dcac58809100a201c45787f9112207bc3a694a70d761fbc5e98b31130e260c5f5867f0cfa1a6c77284a524cd07be064802b0c521afc112869728a9066e13c8121090a11a413292cd18062d4c53e8af9183a30cc0d0807f0a8e03a40f7819b187a09345f481790f56082c3d0880d22f65234061862518a5093601580c90d620ad20f7c02b01921afc1b48cb5257a497415d81ee824309e42348265035a18dc01580c9049a0484625821521e22442126c26504f206b401580c9049a2bd43758be51b6e1232126c27908d209940d680c90c5218dc01586bf055a512ca2983691236247c5718517049a2bea13cc265035a03243148637005607dc21387290eb20a2415a90f1050e09e215ac37b24b90ab6551837728890a264ec89dd1806314c5a98517189509e675d94450ac620243cd8278850f43c496692e32b16158c404880d0f3621dc13c9301264a1bac5ec427995ea2f943cf8c1884cb0324314802b0d7e0adc91c910b042e09cc13289df17a9099601580c91382194c30686110c521afc15b92392216085c139859b13de19c436b4239876e03d2110c305180108660f58a54842b09bc2fe86bf0c5208940f7c5cf1f5103d607b86bf01e9054e5f3874f189d04d600380c902e203dc015813503de274c0a98337058a006409741118d1a1a5408841ef85721afc4d3912f2176036c0a24135800e00ac0b880c901ee1afc90582ed23b618b4138821503de274c4e88135171e0b4210ac0c902e2558c90541ef800e1cac19f833b075e162c16e89d105a106ae07b86bf257a09bc58782b91aa2269c85d4199851a05c6064819900b60eec0b8862d05761ab40d54171819200ac0cc805b07760f0448089c1238a070c4be83bb0d7e1ab439a956309d205c49e541ab92fa0b320ccc0c90332270432083868333363401580c9033206ac0f7826f124a0aa453a80791fb229f20f7c1ab1b1a06642b141ab9b1a066418281ef03d60db40d541ef805603241378925055230ec03c8fd9189d07ae1828be6835706146c6822f01920c145f381ab101a523462886410332562c62741ab8f3a06ac38741e78dd6313a0d5d2951b19040e081857a830b2d441828a2a80b700ac064805b030a06ac13983bb27960cdc33685ad0af60ba4a6b82ce83570aa40154185805606141544189a3421c3c2488e6c830b016c064802b0d7e09c40c2844d15164b0a0c2c62d0782240406b405b80b600ac154800101af1c548e2405b80b614dc60780c900b614dc11e86290056037c0a283bb2521016e06486290056062406f814501ae47cc8fa8557091a087402d81f681af001c064802b23da045c31480df028a06ac13880d70d7e0ba416285cf09ea15ec0f789bd030a12ac0f34189805600048e2412194fa0484625415d88f611b453941459926180204cc3af074d00ae2ec821503d602ac0ae80c90c5200ac239848d217246fc04d86f8805702ac0f5821502ba0514064818923e6040c15b843b1caa086405580c901320bfc01583a9055a28aca258519077628bc23492b6843303248f982b70156051494d83c108d206b4a254215815605740c48a3917062de423c821528a62ada10ac215019218a410c8973078206b210cc3a501922e241d48b75062222ca10ac15d170606245bc80ab14721d349918873115e22e4a7a8b6e83d707ac0ae8189015605143aa8727019208e41ba82ff14fe00ac5158a210876) (ReplayFast.packedGroup 6 0xec0298db1099a339426280391bb6072c01d84cd19ca0bdc25b8dd319d22122029c2f70b4a00ec0298dbd043e374c0ac82931b8d0566273844f082231540ac856700e5087e17b884910aa20644a3405385ee00ec0298419194624d46c5834b1ba6212442c87bf1ace087c68b434b80760d2c25a8dda869700ec17b85430a82251c40c88670a4a072c25d8ce480a700ec01e82f70b4a151c2a185450a8211fc6118dc71ba60d2c6ed8947102620643af886705f210042928ca300a6072c00c92e119c90d2e2a185410abe13fc61343499a2612f468743458a86150427f855f18810c666a183ed1b410c5e0158d528627150c2a0916f128d0c1625b8cbc860712dc45f429382a220c4a0a403b805600ea10fc5a70526508a07ec4e7043d00ee07e82f7196233cc2d3803b0606359426293691aa50c0e9bb8d530b6607e466982c99b6a21e207ec2f7059200ac48b8d3b19e60c0c0948c85006a21b43da875f103e0fb46ac80fd1aae4dd417c8d52860700ac67982cb122e0b2469d830326ea124c6a987db0b561ed440f83ed1ab233ac347936c8607194417fc02b122d0be62a3854500b2106420042f7805635aa177c7e3050601b403883b11bf50bb61dd848e85d351d496942dd80e209d40f7416980b205a2169ce5b167a384a15dc01901564dd404e82a90b82535a15ac651003216ac9b684930eae49d4a6b89bb0d9a04d2156c81504d90a86595874121a5046e11a811a820f1f8c0834289a74e0b42143c09d05ad09e66bd81f684cb08d40d4424d80e64682119c3010465089601684af1b6503de055801901721762063c0f704de0dec6a880c705d9052e382805f0449001e003814a8473001c1ad4225800e16c2111c00717bd02e600380b88443001c2b04219800e296210ac00721b107be0038ea283d7001c5b441bd800e06f20f3c0071345077600381dc83a7001c21b41d1800e3c0a0d5c0071e19066e0038b0c8333001c7fd4189800e22ea039c00700e50616003894c82fb001c5be4179800e28720b8c007166905860038b3282a7001c58f413d800e199a09ac00714e104860038a428223001c4ea40ff800e285207dc00713f503d600389d281d7001c39e40e9800e088a064c30508fa2a72062c0070eaa1b3453840a9a7a63b8a04cc21d12d9016e0e9846a809b0a8c5fb402f95b611dc27e402b805603240268629005e026402d86ad015600044be91c48133001c064804d0c5200bc01586bf013217f487083bb151602a478685cd17e102a60268099019200bc87083bb0d7e2a2c788821d25a61d6439480c929ee520204cc2a300550136017802b03320a346c68e9f0e9a01341bd88c904310136064802b005e0664146837b043209642fe92d31d3e1d346c6823106d203444c788ab0782240471e89c101520c1459b402f81d60264062802f0156013407680c901d203d407d8227034203fc5f58be925fa2f8436285590a8a1a74406880504164d1c3fc92d481ff03ac01780ab009a031404c80e901ea03ec11380ed0056032413780ff0ff220141e88369113206aa081c3772b1503fe01780c9005609bc6a88735286a0aac07a80ab009a031404c80eb01d203ec0d0838506120dec1b040fb81da00ac0648b5116aa2cc45a98b4b046236dc1bb958b0a8a1a745a4930d100903d607480eb018a00bc01580c901ea09bca1a8d51056e300c5fe8fd900f20dec85d40f5813200bc01580c901e62f4a074c099005e00ac06480f501e600ac06480e917a503d607f80eb01ea0264062802f01560134076802b019203ec11883d1166220141378d410ff20c0ca1a40fb81fe03ac07a809901f600ba07fc099009a00ac06480e917d503ee01580c9291a203440288770ff2499c155943504de2fa43d384f317c903d601580c906d2249465a40eb813200bc055804d01da00ac0648aa315ee2b5c57d8db704de2bbca1a8af90a8e186c15582b715c61b1493387f90ff62014441948d0d3a0da44928af0813300bc04c8aa30456013457d80ab018a03b401580c901e62b8c57c80ab15ee0d0434f8b3901d6201455f40f3875e03d2075c7f90192499c15591f324162bbc30c9526818f006485d409981320316017802b01920e9407a81ac81330db4118802f0156013407680c907a2202440288af0ff20264a1a82ab056e1bc45a98c5324ce300a04cc36d005e05e4055804d01da08c41e888090fee201c448880d0f4a201412c874f06920d3c5a98c5306121c7c00389dd0682032407b80ab00560b6404c8c0305a6312c11f8111026a0a8405c404d805e00ac06486bf047206b402683bd23b60d3413082ab04b209c406189d1018a2a8c3a78b52818b0d0487880ab018e2bdc57c8ae304562afc34f81a11012203440280c50fee1e943fc817703020d2c0e8923515e20c240af8af3095e222a063c34121e202ac11381790e9e031c60181a10189031e55f8152818b202440287f70ff229ac1a7404d819200ac0178239035a0ef48ed834d04c203cc13780c321e22f4c5988be90456562c40687a522f614648be402f805600bc0b8837b04320134064802f0c8206b4015817106f603141828562818b079c6c6404d818a00bc0768e3d030a05c401580c905464b4c2fe8901138236340d6804d02e20da4a46880501520c140f58c312a063002054ca5514c229f453d8a730d3e))))) (q (q (q (ReplayFast.packedGroup 6 0x47c3af82b5102645746ed412985fe009c05a844f09e61c9207ecc9f1a2602fc67180af0b5203f40948d89052e508207ec0bf19c602d417f80af0f6a1d7c42782f91aee36ec07e8dd08253003405785ad294635944b08d30823f003417c8053193e4fb469841118ebe0be40298c7927da333a05ac111017e0214006811f097202d208fc085015e00342a1854502a220dc40f885510260a4c5428571092e12e468741118222009e013811f0a822d3c05f8085005635940e58cd2823f02fc0138c0e8223157c17f40bf899e003205ac5430a82371466e90d51b8502be00684cb062d024e2d68655026a175a043c6650292441201dc5ef02962e3a01cc4cb0019009e263800d804e00ec0068305004e00ec01c8ca905ee150c0d24085805632c201dd1ed001900e6266800d801a021c17b80850b4a00dc04980b500720fc4057881d0f7e01d201cc087010a003401b80b500760bdc6ed91730f6a39044278419007102be17b85a507e22064433803b0a8615040ff85231b161b9c1978d968127021c042800d006e0bdc05781110632213c01cc0bf109200ec17b803903fe00ac6b34039807200ec6ed8dd1012603f46e24111810e0214006803705ee1ed443c80b4817f00ec17b8dbb03fe36f205ac03b05ee344c0ff8d16815f00ec17b8ce303fe3392042c085010e009c01d82f70a86150465c8db11b5a1b8c1f48da1015e1ed44318527037e250405f8cd6815f009c65c82f7007636c40438dad07d2368437180850a86150405a8527037e250466b80af0412229a05ac2f7007636c4006886b0f7e0a62057c2f7109e21246d4875f007200ec6d880871b5a0fa46d0800d015e03f46ce40af8a8e151402c83e4801b021400f8087004e00ec17b85430a82003465c8db11b5a324437183e91b4202bc0df80b50a4e335c104886a816b150c2a081bf03b2078429380ff10c6207c42780b51092047c6d4400d8252021400f8087007600346ed8c9f029a338c68980430126371405b894103b207840b58110829b00ec0438ddb00720bdc02080931b8a02dc5008dbb079234c402988290f7e21e4689400d825200ec17b814d008207fc651803b05ee01040ff83c91a6a01142d289351b16086c6de805310521efc0068d1684370214943414d810a04a40a6803b05ee345c6658c7d0ef64b846aa886300d633b43af80531a05053601c803b05ee010c0ff8ce519464edc1e4806b1a6a36f43ed882700a504a604380270606010c6564085810a04a4013801918e904a60948038810b0214043803b029a36c46d68cd7043620d214cd17319fd086e41182f6829b053401b803905ee0c0c049812b024607fc6e2821b1b76106417c911b11e107fe2d282c8829b00ec672803b029a12ec6e9414d85ee00dc2d28cab10910216082808700760bdc2a181ff00660c4c0c9814d0b4a0c64222829d1ace0a6426e800b010905360ff83130326041417b803b1b62167c6a98299029a33fa189c1ff010e0c4c07b8d7c8633106417c911b17c50c4e01982f70b4a01e401d854307e2204c3af884f05f243d414e8dbd1ba6362c27380b91b010a7617b85a507e22064433803901261dec6e88dc502b236ea0ffc08700720a740208303025304a40ff430385ee1694013803b19863304164c8f90ef50a7601c8027197204a464840b5816e02d418c4087810e132466b82f70a8612d46d490f510b208263df80bf90f233fa043c4c9010e00e416480bf041201dc14e8c790832336a14ec2f70a8612d414e841919360e7463e429d807201dc17b8543053a0e746814209810e02fc17b85430606082466e84b51b860e7468342098412024a181c03b05ee150c67284b51ba643d442c87bf10f2345a05fc0bf00710b2601c855f0a82306214ec4b51b71082601b804118f107fe0158c84810f009c65c80871952009c17b8543096a32f40d2c39d1959024e1f588311161021e0138cad010e12ec65e40878086009c01d8cc306960bda01cc03905ee021c4898093117e212442c87bf09a624bc43c88d4812700e404384bd1225021e01c82f70076231c46a808700860d2a01cc2f70076231c47d803912261dec4338819150a235201cc2f7099a24bc2a188d5073a0c0a013c02705ee00ec463803911f6235404982c9125d024e3718313099a244a01cc02705ee00ec4638039010f12d445f40398072244c41184c511f500e601e8086804f0bdc01c8027007a021c10f802705ee00e42cf8293012606941a284c119b9069601e859f07e22064433877b103a1efc1498dc522260692049c2f70072009c01e859f07e220743df88791032219c3bd8093034b0d146894093807a167c1f8881910ce1dec14984b51b89009e18b84b7062e069401c82f7004e370c424885910a61efc432877b1b8a134c66e88791a0d009e18b803905ee15142a08cb70692160c0138c39091a024c0ff884910b2214c3df88650ef613142668d1310f2338a0ffcdb900a634b412585af0b822d1436885d1098a1674289402789e600ec14e803901860bdc2cb8545090a121c60a8a750e4607fc10487190a8a30fc61d86e30a52009c6e88d1309024d8a1a4c829104a1efc42a886710921dec1a48dd110f2134c670434b870621220d2c2f700720c5c2a3842d106e219c3bd84c51a26151c21681a51075087e0158d6080a7151c2a289b88073) (ReplayFast.packedGroup 6 0x394090810d134a40aa090c77f0f76221c76c811f8dc6233c2bc83ca81cb1dfc3de87930f6a213c50d90f50a3e43e203dd1ed099a02a485184cb098a12dc41c82850842048474a8e0502a207fc2d3877f07ba050c32f88b7143643cc9a787b5045e064c03d818f0e82213c121849b033e0394a6f88af023d048609084f300020c3c25b84c5099620e48f680a9084202ac00f8c7f099a082a10dc77f0f76221c3de87930f6a213c2d381430cbe286c24d90f92a5e0c52105c02b14fa29b453f8a73142e29d477e874103262282090c4b7098a132c41c91ed01521084266828502423a5470281510efe1ed442781ff0413050c32f9483093507fe814810d1dad0546759810d1e9904860b8848d0002131432686550156007c2658c7f0152173c2e68839002a47b400f82d102a204840bc81490b3617e40754151a3da0b4416b88390026132c26284b7099a47141d7833b05464b4c6d181510722143a0b8c4cd23da12dc26284cb1072004c0b8800128562fd4055801f0b9e078c3ac826b0cae188c1a989fe83c702ac0dec473037905c6000942b17ea02ac00f8c7f0152173c2e68627061e05c40ee8c0f03c507ae23c818c83c74b8c46992c90866166c33c81e326020ddc47282a325a60d4a0f1d32d14922ad41918343133623920eec8d92816076e5158d8f14f105c618780ab12f229e401590311dfa3b04814902f114a46c20a8c33d06760e941b4837b1f66287a054c00102e22fd400682a5054e173c05592750eca02a402282db03b613d40a884bb094623aa0edc0ab0152173c0009275054e0a940b8804505b61d6413c936b21e20d4204cc4f108ae02620e2c06503b905c605587650c9a195400682a5054e02a4422897d00ce07149a08171075623aa0e2c0ab12fa019c02284f50ace07ac1d593ca81530a9c9b582a500020a1405582d7034a02a487892e106520d7a0bcc38d02f10706090859a81534dac01580b503820a140e280a91df10716015936b054a000414280ab0c6e071475e900f1e86097c2ee85e3200e49d450441c580564dac1528001050a18dc9e98f4f001a0fec5ce82071e8e3ce44838da3071a3cf20e0d36b054e00ac1a841bd837a00ac00090251e92173c2e682850156007c31b91ed03f23afc77d825f26c615e42ee85e30bca1ed42cd901d1f86213c9f384f7094e0b9c81041bd80560a140e341ab87064d4202ec4cd0b9e528c142805d0349059e0158ba080bb059c26682a500020174187951309761324267802b15da2e7c6ec876926ee1b8c805893d1c7d01762e794a300021734055801f09ea12ec267805d00961c5412081ab02de06f44ff859918b906f60b7804b0652070c1678b8b192a01b603682dc8357012c13a818b2206054c4eb405d897613d4264801f05ae0b4402e824128ba05d40b783af192a0a0c9cd8da50379059ea4284cd0b9e528c142802b257d04660158f9c80bb076c0f1805d0312088c15c83cd050501760ed81e303121132006c167126a017426380010b9a0a1426784b927da132c03c80ab003e16b416b82cf0386030c5df8cd50eca10a40e084690caa19340d5800d048a0cdc2ee8321268202ac31b802b016a0fdca42802302321e14416842526ee07120e0d2b11ade13d202ec0ab00ba49d41dd8bbe82a34b744be405d82ce0a1449a84cb00560fdc0b38001050a4fb4015893503820544187805c82a3133c25c84c727da132ca1e832b02a24ddc6df41c182ce000416885cd0b5a1a348d741a580560fda0b3c5ad099624d40d94159a26e3d220a8cfdb20163e641869004829b16941f8414b852a0a3c770414986aa0d741544005800a2ac202ac00500a904f600281c0821300140844129800a459208fc0050ee50446002820a81fb00143d440bf800a221205ac0b522463d0a05ac043007e3be2057c06725c1014e1d18b42804f1a0c1788452801b16b409e859a800b003401380050b6a0c5a002c053000a16fc0069201010f0a149e94053805633ca002c0051a0600140068053097236e2029c005004e47b46ce800d150a204c4278d77010e336c1968d708077064ca00403982960e1a002c039000a087a01cc4b90019001601c8005001a00ec2678cd6807700140a18d7710a21d840298d27122600342d693ed0076528c6488db11afa064c67f85a307b502162d1910e800b0014409881d0ebe213c3df8d77015d001600685470a8615140428d77010e126424b8005001615c42bb83ef080e106441487bf016a31e41968c88816b02d4497803b1162339205ac00d102a0cb414287eb19ed021642c88510f7e1d8404280af80a6003405793ed099e333a057c05305f23204006890d0b5a00ec8df8ca318fa0a140218ba6810b21443b0805305f221643df800d010a243464085ad007646fc65182850b42508463e408590a21d84029800d010a4fb446f4085808221443b08053079200ec4588d34807700343288d8702963a0a013c2ff004e157c05a82ff010a02bc00685430a8203f408880bf039614944318867109e20646bb915d007602d417f8dbd02b2374a05fc02705fe02d405f8cdb089e13cc4544111810a02bc05a80bf05fe003408f803b19ca45740888812823f0214057803d0a8e150c2a2854103961494431886b10ce1d7c3ca8819282a15b4203800b02cd03f605a82ff015e021407e81291b76)) (q (ReplayFast.packedGroup 6 0x22e406b8815024a045c70685ad036505461ba83771579035e001881506d2049408b85c12386035a092c4cd098a47b4607411d84ea0d7a007caa316a6003c5a5802b0d8d003e5a9858516a62d0c0078b4f005650e461b8e37015628aa007cb530e9a049459886b103162d0c0158aa304620ddc1ea8809100a1e6c3e587f902a202ac3ac8a2b00fe0474974846f04022d2431380eb0d82059458c829f04b235048ea83091676003c1c4416582a21d640558a2b16862d4c551802b023a11bc5a4862708d207da0a8c02b16a62a8c1bb874d04620f545a1812516622d443538b8d145611a45cb823f05be1762092caa316862d4c1b8812516a200ac34f90c1116a203c5e4412596a61d340558a2b0056532a078ca2b01562d42066c02b0fe902ce0788a4b147502a631b806080bb3fb47228efb20121274810405180a202a400c80ab02421762028c00728ce001c0f28019015202e4142946101562b9c028846902a218ac4808f3701660cfc1d280cd00ba2a7425440b381662b9c05581510c56240422881e5003202a405c94610b761cd409282830036284a092c019288e0d8c19482d68167092c09580b3033206240cd818313a102ce0a8845103ca518412580070b761cd405980db14b60bbc39a824b03ca02cc05480190172036c52d946100a2001c234833f074a00ac00c8125153a266a0a8c007091904965d0838e80bb04147f48ba11c7621347f340518156558c003801923da511c05592590b5e1cac39a80b900a205f4533805c80a300648f685af0e6a02ac92c944700a20b442fa8a6680bb4d84154848d05d20044a9e4051803202ac92c80b923da06541d782a906160b42003c5bb00a20174003412181720aa202ec0ab0576302a003c0a901ee02ac2ec80a901560064218805101aa036c091848701ba08fc2dd82a9024209c402e8a6f000e0cea090c0ab2ab5014611f84870b760064055912f024a0142054c0ab2ac5017605589d1225e0146aa686348077166403381c48007000c01d80510002493201dc12102a202a401d805d1be601440018327054618dc1fd802b173a3d1c26b8f3882a300040158f4e800700ac054800300ba014401d85cf0002173431b80b50242383c7a78ee31e7e16840c983f107f62e7440e8f471e721e548d781650cda0c6a02ec051000602a402e8266829b056460f40518c6e0004054803b024201440158e0f1e9e3d4401b8129934a441c0a64051824201440158f4c8243021c01dc02b0075047e3dd85790ecd00ee0908051000602a400082850c6e40347a1900f1c7e168c08f84b90252402c01d8fe68253403409481cd06623fda08fcf430b46057c05a897b0f76221c08f901082533d0c25c832715710486090800300563d0a090c051000602a40008129061e048402e811706663cdc0a890931cfa42547d887810f76221c197907d1a7212ec84841519e6e045c142863702a233ec4bd87b9111a0b44304899082a30a1431b832f005638fc3318035199a0f2c9c490068243000c09041298056014400180a900020a148068ef9201e38fc02e85a3006a045c27a897b0666136c25d87b50f764044805884f110e4d4469c8fdb06523fda028c00309920544028812180563be2028c121007e01442af82850002000c25a84c702a23cdc4bd802b0f7a1e4c3da884f007e4044094900a82a3021c09041298cbe0b9c50d90f909ee1122090c0510abe000400184c7096a132401580b51e863d3c7718f511e9622c4409884f0411039601a8bba81bf010c2ae4051805600040018bf5096a02a40288ba301be0394313830f04aa13d2072cbf50156039423991fe81cb1d6429481d281bf2e8c14280ab176a071c06f80e50eb223d429484f303ee2bac60b8c1514da30745a18c1f0c32089c602869d02f6042c0d187410d8604a2072cbb5050a016c0e340df8a6a11ca028c0010b9a02ac07280510eaa43940de40518b9a000400180a90242189c07294692856131c25a84c9050a02ac0a18151037e3cdc055801f05124f9c52b8051122a04ec27790f30bc23d0a028c0df00a1054605584b5285651a407286270a7a050e298842b1c46090428280e88243173400081e301cb0c3ca18407b803e0752027c03f01c9000e26680a90b9e00042e682850156007c41c91ed096e131426590a318fe01ec02781430242000c0158a7f205a1b8c81540038156007c16881711b4a000c27c819f1f02039478f40038006072c0a8802b206505c6055801f0c124f9c18786d103b90546015877d1ea1048614280010152133441c91ed096e132c03d804f028605c432686550156007c2628c7f2146173c2e68637024205440ff8ede82a305440e08eb482433a8475881211db507fe00080ab003e31fc8f681ff038302ac0cfc6e314fd05460728150809f428c0278def1bd637c46ae8de0809f013c0158e46828701ec0b8864d0caa47b426680a92146132c2e780010b9a0a140a18003033e3b8c0868e98833f18dc2d3897b0f7222340a8810d134a3bfa0a8c5a712f61eec44380ab003e18dc75286e3079623cc2ee81c11d35050e03d8001099647b426680a9214612dc1428637028605440cf81ff80563b0a0cfc10d039637fca6a902c82a339747a84143850a050c0a8819f00563aa20cfc10d03963d3c371859f18d105467a5810d1d61050e3bf87b9111a) (q (ReplayFast.packedGroup 6 0x25dc1e08afa8047008c57a80030156285c0158af91caa26245754023800639540e080ab142e08d40158af909aa20343c488090f962adc3ac8aeb013603dc03c8581037e257c14f8ac515de0964073881104b6121408a8ad7018602ac50b823500562be40018e5509aa20343c48ab712be2bbc31380e7100a454c01181a9022e1a5c38f869d01d60b8c578914905562f2c36d861305a907060558a17046a00ac57c84d5101a1e2440488af0f96000c55b875915d603dc4af829f15de096431384852822003c0d486f10d2e1a7456b80eb07e62bc46a086cd15c60c240fd8afa837f20343c488090f962adc0558a1700562bac07b895f053e2bbc12c848505e906ae009817e817711a405d805a834f004c015817f804601320becb5d06ee2aa20bdc493009905e687883f682d301e49ef415da9920ebc639403d833213bc01e815b9e9e4ddc807403d807a4ddc43c9007034e3af201ecea91e8e3d0c622915c806300f467d8e1700623ab20aac02b1c7504ee386815d186211bc53d412f88d2382c5da847282270f04007410581ea0c744d3812e81bf11a401140a58056013203ac6e309ee148a037c00300bb16b4834404d9cb212dc0269027099e132c77d81950149013603780df1e9201342668efb0efe0a141df86f8809b037c810865f0cf6013402e8efa809b1324811806f1c8a3d2403a8fed201200d43f5808d0df2013481240df8f7a206c0378e451e9200d42d380df07e2402206fc5a700de391401a87bb110e1ef43c987b5109e408432f84cd098a3bec63b902280df4dac03740a580de2e8c02e85ad01490176810806f00ba037c2d59025020a2e8c8ff410586d2402403783f502260a140824113a04e3d2432f900900821bbc9a741059e92010437c915b02623f7426d81aa81bf01bc06f81c11745037e03780a5a0123d2459e8285237e1be202ec15f00ba3d22037c06f038d02462d581bc809f0554a6b4015802a20e400e895729e60a14089800302fa013c7b28f591eba02443e984c3020a4e840bc84d881233d64098935509b63d7c637938a809f170400e895729e60a1406f811302fa024402793d320c5013e00e94f3050a50843dd88870f6a213c4ab803f0b820a0c16c813b04b23734879822702f602940b48b3d0b2640d40ad905d0cbe013c50d83150936417c150898d0abe2f72052c13b21e6089c727815b1cc6197c50d80a502fe0c520bdc83f15be4dcc479416982763734a1087b90fca096403f83070ea2086c9e9905d02b640d441f88c915bd037e0be801d1e7e3fd471d877f0b4e1ed43dd884f02d24afc7f38ba10832037c9aa8fee82270074a79828512ae17040898e3b02d24afc20e8fe682d316bc0de4113803a53cc1428957002a20e40be803f022605a470993d31cb505a620d841d20c63d6482c93550122508482e87b50f76213c2ae411382fa044c09884db02d23d947ac8be31026213c9c593551ebd05a616983f502fa00fc0488b3d2842418c3da87bb109e4d542ae905c822705a408982d282d3130c72d8f5920b202440b4417982b60cea09acaf7142e2c845774125808637ca01fc041007e516207bd4e308260d6455b4017a30604d2009d1ed0b5e07e48628013002a005c07b81250996193432a800305ae0b440bd81a10e5e46fc179821d06ca05e419d41a1826a06f20bdc3911a0105564e285d8824b049407bc0170b5e431400991ed037a528c2dd81551d26132c07b849302f60b441c8856502c105ee26581a282ab005c8f6924d034616bc0de8655026a000c2de94a3002e431400991ed06460b441c890dd06f904962d7934b20d1005e3288017055e4e1200bc5af218a005c09289fd0ca200e400991ed151e17042de8e9303a209849e689590925049632884e880c711340f84023a3da1334262802b00c602ac05d805b09e6000c0aa802308de30cc616812516fd0556055809b00b64ac457594e3001e307460a8ddf1fb102ee03184c5096e0714313893708ca02ec10b85130e5e08740e28a9e824b1a7413240bb838a018c3138465176a02ec03cc5870afe06f2031c06300f2382a031c07923da12dc26281c500b6560463887350e561cc49b5883900c6004c28981e680f300ac26291ed038a13cc09281bf254e055439f872b18e22e5c0e98079034211b45778c332a5e30b203cd48515d630545b9817b24a601e409941bf838a077497a8441024a4b34279802b03a6078c5369485183a2bac60a8ba91bea13540738809100a21744579153037e4cc20f1c47b00450776015870d02ba074a0eaca75182a11e461c41d389e630ec0e5caf70d8e313a0e2c5af038316fc0de41bf85fa108c3a482e5294e0af20dec5d7000617420d1d1ed05ae16bc0df8003237e09a40de801f23da4dec32881d50c9e470c26284cd218a12dc09a85bd059a0cf4009839503464a1410c90e1042e10e20dfc1bd23da16bc2ec85d10b824dac15481b505ad06f62d780ab003217642e885c1024106ce0b2898a83474bd437b41a1834211b45898c650d8e317a0d0caff18b61b1c62b419f82620aa20cdd1d313e906667a89377202104460d081110ffe0e2a0cac5bf0307120c001920082fb00ac77b40938006024a0b8c217073100f601e803700863782087c04b01ea3cc2004c10f0b46508cabb87bd0012171a0b2c37715a5035e00183690776) (ReplayFast.packedGroup 6 0x24206ecbaf004a1b1c5db40d381da046a066c3af062208b4677811d009606dc3b5839a81931f8c3eb8466818b353c9f340bd82e6012c070832f0e02070a05dcbf506cd00b601682710c0102c670780afa6ee38fa054c0030425023e1b982328077023c01d40438086039204ac231020501ce05a8b268093106c0244069849e08e2031c14b22a1011e0238815000616ac45181bc808f133c02392e100d2205449a80030b56025493a80af00c60ce42d58815000601942f8896b037a0b0c0f785bd072a05842b4892709e9018e1d582cc80a70de41c0402f8152521403180ab0aa214640178053015201cc5a18c1b00562bac02d8469088e202442e8ae70d2631c41fa80b102be02ec24a84a109c2305205dc0bb09b102c6017855100b611a403180530a3201cc0548aeb01562d0c57383cf086a31c4349802b1836111c404879b01621f9c60a84a1081602ec5c584d8815300ac03180ab08ee2bdc029802f0a3202a45f3836d04ee018c05584770a3200bc02980a917ce154c45780ab15ee529c62740a988ee1b3405580b10aa2016c07c8469015230ec25086b10c5e062c28993ef09e2474405d820d0866102c112868909b2011c025843e815300ac05584770395014e03980630156014c23b957080a7014c039c063015602c42a8805b01f200bc28c8469036208ec062843500e631c439882370152023c09b40b18aa22f6a039c55100b611a428c802f00c603e4062823b036201cc21a80ab017a2f5c05840bd88d214642a8805b005e018c07c80c5136602f2062c7c90e62489205ec23b036201cc02d84350163113406e85f28153034c11d81851bb9018e017855100b614642348e0b00c61b3431392c9015210cc00f80c50d1102a63aa86130e15018e2a8805b1c16007c017851908d2018c23c8c1f0a42003c05481d5005600943ad8c1c80c700bc2a881db1c16016c28c846900c605cc0d3801f015229b401580bd0362189c00f846501620844788816d046e0b2ca1540bd8b7e02f2058c62708ca084408081f101622e8a05eccaf0262045a054c1b10c4e253c250940d0a221cbc21a8255089a102436885ad038a140a031c5550aa61544234805b1c16076c017802b06d20f54404879b14da018c0ea80a9000628e2054c369063e008a031c627094250343978727057e0952017c55100c600bc0f580ab11b1018e05e80ab015211dc0318c42817b02a423c806314ed02a660b80638a3a044a017c551031a11dc8c840258056009457d806315ea00bc0079301075a46c2017c0bd004a2bec064802f07522b8c15b8ac50152018c0968af500462bdc9019181051a285a064c0a900c62bd401580bd240902a60128afb01521ba40318af5119606c428c8a1101cd02a6017806315ea009457d802315ee02a450b80c9075204d457180c3056e0ed456240c980c6008c06480a9817a00ac0318af501522a72017c063025a2bd40118af70056033408a81a9026a48244058897132a02f4577802f203106a608a8063025a2bd40118af700560f8c57780bd154a00be30e802e826b14641d28a2e822b0a342ff80cd01ce0e9416a40e780c6008c064ca1715ee032457a40cd80c6008c57b802515f61d0c06180cd01ba285c52380e7022a490c0174115818603340128afb00462bdc06e80e7142e018c57a86e923f200ba073ca1700c62bd40128afb00462bdc0158aef026a4a7c3748a06819b030c031812d15ea008c57b802b019a2bbc5b1861b22c640640548a16819b030c0318af500462bdc8f98ac5076a037450b40bd80c62bd401181a915ed018e57580cd142e02f40078063158a06fc12c802315ee04541dd823500462bdc015920f0a920da40738b2d21e106fe0118af70c3a11ec0128afb0e8600ac8cf87dd0fbe17fc3c4927101864712031c1bf017a003c11e8023019a00ac57b8a1708f60134248802515f6247495d92d323e60bac571827105560ae436283a912ee20143fc92350f6e080c57993430a5a030c03141bf8046176205ec023019a00ac57b8a1708f60134248802b004a2bec0118af724de06fc05e8115158906fe015802515f60eb40118af708f61c743d840cd819a00640dc40cd804a2bec0118af700562bbc30d846d051a003c1d687b0817b008c57b802b2576077c57140a9804a2bec1d483ad15c6003c0b98ac8805f47cc562402580462bdc01280a9156d009601783bd017a00946bc40bd95f2033450b83c1001e08ac0118af708f602f40d6884103ea06fc5778ac51b6e43c205ec02315ee033450b847b15f202f407790f10cd503be1de924701de24c4357885a805f2be41de80cd142e02f41e0800f0456008c57b802b15ea070401786b7019243c433d8f7703590706066802315ea285c1e08af7004a03240d689c114822b120dfc02315ee11ec33541159016225c3a89332819b0f04007822b00462bdc48e802b15f2033457a811521e20ef40638261158a035406d861d14b62b6c394872f004a546208ac0cd15ea2be41e0800f0456008c57b802b0229033605e83c1047e03342348bc4819b2be4007822b00462bdc015804d090e2bbc575861b09ca2bc43d8887d035a532487840bd819a2be40118af706d200ac05e800f088e2024457837b0de22b5a066c02315ee2bd406681a988ee2baa066caf506d2033208ac02f15d5039e0158ae3035a)))) (q (q (ReplayFast.packedGroup 6 0x514c57440e39566033ea298b86819b03345a091ad0a4206cc90280c717490336a298aa1235a14840b29205018e0bec56040c984a2003a04bc08f051a025c1d283af000e294423480ab019205f4066825101562b94a298c0c819b02ac589945318c9032623480e30191025e06980ab170a006402f8261024604ac06d80d505760b3c06782a90b82039407980cd1256055c04b40e581a602ac5c28019019e0aa42e0826101aa036c09581230186023c3a9828d000e29442348b3f01ca156c48888710f4207f40be80c703ae067449540e581560a3459f808f000e11a4980945325c5038e488945301c5033e06980ab019e2e12071c00725c5037600c829081a702ac03040c981562aa48d68b12811f034c0038b8301920c04146800714a211a4012837301ba3064047899904b24b4c5d940dd81920a3401283730602001c5288469185e186c43e40d3819e001c142801309520692067c0190189005600c82a904e2170406386bf1b0e294c0288183019e2e2c00a40cf802600640a289d12161032600380ab18c62c2c0f280c906ee3182064c019000e02ac1468b57075a033c154825918c202aca4688050ff20eb4585888109ea532406440cf81562c2c1bd8c610dd62fba064d103239a3022060c3310171001e0038019285e08fc243824d00260324067802b1742030413040c988d2001c06482531752121c609862101a617fc0558c1b05ae0a341d287b1001d034e0558c1b004a08c480c83a504c1033e003801903ca02e4000924c8193001c11f814e800f079400c8007018b003405c406983060cfa003c01923da543406d80d5024608fc24380ab0abe15941548007001a13cc2748079229601a425d8b8b0336062489e80eb072e43c408c4069867e0cec1d78068818308fc1d2801908d2521489784f3004a00ac055837701ba30f46278c3304621d441e99511249d029e956914f0429027600c800d0241024e021910e80bb000416b403f962607d4568403b8b46466201cc0012389009e01f8ee680430004167401797ea009a006c00d0156176400b833300420a1400c84c709960bb4015800f09de11840e691bc801b0034010c331002f033c02e400d8306170426585ad001a0ccc15680cf00760aa2006c1830b760654010800d002e033c3ac80010cad005e2e0803b0bb200e416782a9018216342c485ad014e2ddc19389a8801b003400b805d8076017200bc079004215940c185bb032a16f4006849102e217642e08e93007216b40d08469002e131c33d82cf038603e416b928509720c9c061822d018a032496680e300560272006c00d0006132c07b802b016100860c185bb0b1a01e426385c10b7a06542d680210926195424686510126000c067817125a60c9c25c82d7059e070c06292850192087408a40218042382c0524021898e06540678001022612e416780c5025e029200bc1830b1a01e426381950b5a133c66a84b91e3213d40c183c100f2162426384cf0b8216b406985ed0a7e08f40f98021242a005c3ac8039059d034e26384cf1e21027687880d30139033e0c185c101c90276015844b14f901c62d5807b013a0a8c0818071013a0ef41518d2505ae0b3c03c815d275101c604e82a3020e01c41de82d7059e01e407793a880e3041c2e0828300e20ef422e871305ae0b3c03c93a9019e5202083c07b013a0a8c081c26f143213a41de8c9c813b176403dc0ab013a01ea072c00d0996045a04ec09d0026000c40a8117077a19446bc8102813b19444f885c10306000c1e0864d01561664140922b281e49041de8e0c81170b44000c09d0002022a053c27325a5022e053808b036a073c045c11b020e1d6432881c917ee039430982c705960cc45af837d165e3edc045820f24c9046e0838759014e007c2d5865103922fdc49a82290c1a0df408d84c7026a022e2d581a1037a005c2808d1f011504d61be811519de2cbc0c38b8a82370df411492b124ca08341078211073e2db487081a302362dec73687090701046e5d18134822b46541be41078bb2194402d40a7815602760d3809c8123000c01d4067a41a067a032caab153500ee40a801901820a94969801924ea00ec05381688077029c0488019008a0f2493a80e1047a25f407f806700d6019401d81af059e368c08380c18056124409d804c814f006440a804700720a9c2d580a707c22e4a053c019102a011c01c82a700f2039448081d1067d024600c8e0b00560504026405b822a024402d862906ae000c055857d25a647cc97a90d7014e253c5fb80c104d234bc0c1942b065e03ee4a8814309b10246055801f0006046c03c8581022a02cc27a814b0b56193c048895d042203ea0a5c1c3059e0b0c8a4837c80b70c8c02d40fb8c4e439415f80e501f608845da84f50a12095202dc00300b602cc1b5837c8167000c98280a880b70e9402d80030156013491d80b2817b0cbc05e82d6826b00ac0d688dc823b000c08e8175025b0df40b78cfc823b046c32882cf056e044c001848d25a647f4a51411b8226000c08a857d25a647cc3e6894f05720b84706411580b60292089c5ad0c520d5c00194a316d9040e001822900f21d5430983c1015612344f883b303860b3c07c9241275216b419e939925a504061fd8f4681f30b5c16780790342528c36792d32751039e162833e812316fc04840e58b7a) (ReplayFast.packedGroup 6 0x1cc33984b3005601b48de4049802a01e4021802d009201a401093a9002e0034597800306f900ee7a78f410dca3d42016c005002b01dc00189330056000c8f681170b82060c03b80d700f6030c0278637005a005471f90111e86403c5c380350d6a00ec03280d902a23fdc03f86e3075e2e54559402d805647b403b80b101ae01ec0618003083a029445c806501b21934040807f170e00b44b3874d075a49bc4aa9243247e20145598aaf0ff2015203bc02b23da0d42039c17300960cbc077406d837606b2035c0b7018900be371802e80c700ac71f405f834e045a02ac6c50405010602a804104910166000935e802f013c00b4053809e0c3a024c04f17e9010e027942a8067167c09e4031843a0262017c5a32226047c90e402d814e020455e402780d6032200bc01700be005c017802d00060df41928d41004e083c05d402f8006012c096402d8b82000c0b980cf04fd005e0018815099a003431b84c9002e036c72a80311cce39a472d81291cc9005e0018815099a045c38a85c1002e13d406080e50036054c0c58280802f000c40a84cd022e1704025816f139e1c5403d84c900f200343ac84f324ca449c098820f04fa005c7bb802d00fa014c0aa402d9cda24cc4f3402789ea132493240178b82000c19482c501aa47d488a80168033009c04e801901361d3445a80d0804f026c1d2880f012a029a00cc36f0135003e0928043004d00161dd91ed065e00ac05a860b001e0a14067800106d2003400182a31e6e001c00c802d12f61ed43dd87c1110e00bc3b48ba3173e157c6ec93d3119e1b8c7cc90051b9215e432e83cb0d020fe43a4861d000900be00180cb000d00b60658aec803300ac0078001001a3cdc151832f016a182c14282c5019e0e94061806d00323d3c7718f431ea200bc7074019801a00044bd87b5109e2cf477c901100324d4c9aa84db006500664bd87bd0ef21ed43e0875f201e3f0477c90051f3238fc6e485e507b201649d7840507f23a140248181015a0644084400f805647b40168001001a37fc00c800f102a0cbc05a897b0f6a213c03180730ed22e8c2ec855f00f614f425a84f7015e1dc43e390f506463bd2039c063003200b419780cf000200346ff80b512f61ef440d87b50f823a241be834100e6098c6e44063858a033c9aa837d0aae4d4c191919680674e2c805402d801e20541978ee323da00347a88f431c1e00cc0008f4f005a018c0ac809700ee18dc0804063801a3d440008f4f074a00ba016cf4300023d3c70783a515da00ba00cc019005a0cc47a8402f80aa018a016c019102a0cbc77182c51e72003c067802d096a47b47a183d71e5e00047a7859f0bca091c7718f4b0cbe00bc3f887af04ba5094031c3231e7900be7a18e0f00664eb2016c0011e9e179428c836904b248ac13194f305360b6479e83410f9e509440187f10fda215c3ea87e905660ac47a39233013e34bc87a84ff1e9500668f6832f001e0cc416280cf102a00046ff80af0516024c3da813900323b2c7208ef92022098ca7985c91fb500660678815015e020c016879923e612d4915828b00c60064444402d809a2e8c20e85d92342155c05988d0803322dc7cf400f902a0b1406783a5000247b41918331065e510c0008f3706d2003c015822b032e066427784d9005a4d5404886e313c227940179455068e1a6434d88ef0031024670f900d1bb201547f04007800e0242077c00711ed03ae00380fa817b001c05e4047800e011a072c0070409038e00392cc81c3001c09d401f803e245203ec00700f90376003894081b7001c07b40d9800e283a06ac01f222d034e0038944819f001c2cc40cd800e4fe2064c00725c1031e00f89b4818b001c07040c1800e090205cc00714d102ae0038a62814f001c512409d800e297a04dc007153102260038a9680af001c248402f800e29fa00fc007003d00b6000815a80333f147de8fc70cc24294a124007800e006405580c50bb100567f38f43052e38fa003c02d000e02ac01580df011217641428178800f001c016802b290a30640178b58800f08fc02b80070032029c04d9255026e092c4fb92ad002a1ca40a480d9254d005611f8057000e006405380150136092c92a812680af026c11f8019000e0b0424f8056813703742fb8057803206e405580570059025e00393a080db000c60d4023812e3064001802306d20294242809b005600b407b806d1825026e0168a6c804700b453680710006008c5bc802b06e6477204bc02b0fea000c49940919c1605ea044c0ab086217640158019000e49540998ba301aa3e34033400b80160222047c19309b901c60558003013501b641e8c1c80d309ac08e406580ca0dcc323403b84ae00ec3dd857907fd017e00089da80a3024440a404f800218440d38003055900ee372803a807f0004027402d800e029200ac163000f079400380190156003405c812100e241a2003c015007e098406a80db05760b3c095812300be001c246809d00a20a8c2e0806901ea0414087802d00da26c201fc0d3051a001c3254015874a0a340038a51002a023c234809701a60ebc06480cc802b0e94069808f08d200540678abc802b0e9404b808f003211a40608147007e2f4458a80c711ae005201fc01901820a340038a51074a023c23480ab28a600fc063890f0029033607180cd1822)) (q (ReplayFast.packedGroup 5 0xcbc0118015183e525c01691e3052e394c3718e2680470cbc027401f80a2007c2b3800d099a00fc3318c1f007a012c0118aed00920b3c25d93530b7e0c7427680308097014401f800d0cc6307c0278015801a13343b4801515d900f6006866300a2004c26684bb007a008c1928e0f1e9a3d0c7a88e190c6500f6013803f183e013c5d082a904ea00f2022c02b002100fe028803f0c2a0004021403f877a35e201ecae111d100ee02281ed00d500760c98024803704fc372841501fa197432d80be8023013401d804b0002004c006804d003e009c14280df17462e640ac800f12f61ef44348079007e13cc9a988a90022006c00e844127a6014c29b8529018a10f401e4053a0221544009900d00ea3cd2025c04b0049013e2798067004d012e00f804d009e037c025404f82fe02c2025c41d1df2064c7f340038006306a024c003050d010e0019068807f000c274403b8006033201bc003017100d60018088805b39343718e48804f000c2ec40218b42442445840078006001a00fc00d099a00a4015802702b200ac2668029001a007c0138f510026008437184c91e9900860098e0f1e863ce401b8902803f00840158029099a00b400f8029001a00ac01082c5005a198c38984cd029900b601082c5005200ac00984cd001a034c0138e0f1e8600ec7a380370bc6056486f4021805200ac02684cd00423aa47078159080500a6001803e804f013400a90111c82107420b8e4d004e406a00fc0250046007c0f4832901ba12ec7ce8335002a0dcc103401f8096070c07782cf005200b4026801f00060382016c00300ae012c014801f82d6007a014c00300960f0407681d903c200940af831d01d21c5407f8177018e0aa445c802880470004010c015001a000c03084cd040d005e0018096802b133426484bb002a4ddc009859f1c7e403480580350dc6197c34288a70f7e021200ac4bb09921334009859f102a0a149e9900d20161b8c32f93c10d09004e00181ab201e3d3c04385d8800701c4015804f0006036c72580131c86178c00a86371c1e1f0c68e401380e2012402f802d0026113c0019305002e42dc0e2845b001a189c8fa8053008600849f34013805a02a42348023005a02a4009804900e201540b380031171015601680a9090a0154a688e8680ab00b40548013009201c400a8003009e48ac00d826d0afe4f7a024c0150092000c016844f090a013c1688a0527cd0126016805300b500b600a804f0b2d008697a827b28d203aa00ac003102a0054006800300f201540168021275215bc0248015009e02f202ac015000a012400a800d23da000c2c0804f023a12142af856709e6) (q (ReplayFast.packedGroup 4 0x4a010c08d0af20082018c0130072008c01b8031008200b2019c08b00b2007415580330061001600291e2807300147a14037800a3b8a01ac0051e9900c60028f3c805f00147a0402d800a383a012c0051e7d008e0028f50803f001479c401d800a3aa200cc0051e5d00560028f4480133d1c002c027000e0014028801d00de0cea002c0010046001c004801d001a001419e400980ba021c198828500a2069c0078ba70f6a04e4000801d001238fc6fe80311ca239fc168942706fe005c01a40098662069c004802b202100261428051034e003c5d3802d003e0e943de87830b460dec000802f054600242348079238a27c404583af01c60aac01b810d07be103401290ff002a006404f80a30142063c31d86df145a210c08880aa806f005c8064009850a014405280450011007e0d3801e806b0aac02880a51b5e18fc00a402d834e000477c8e9d05460f7c16885c31e29007e0158ebc803b069c013801f050a0c9c000801d005600b200fc00d003e0076003832326ee00d40158fe7003a3be201ac05100c500c60288de91cfa39fc0178e7a805b4f4c009901111c646f200ac00106d227c401c8014804700ac009401f800e0cfa00ac0f1006e4a3401a40078056132400f8015000d007e00085ab008e010a00ac01f00a2004c00684cd007e) (ReplayFast.packedGroup 3 0x138007001a005c0d38285000a0a9c151802b001e000479b80370072008c0268013005a004400c83f1000600c4997946f103a18f431c8323045e063c0858795003600ba002c01d002e0a1401581a7067e0b2c79b80e7006e00e405a802500460134002801f07e2204c40f8009005a00440478193001500260d38039079200ec00c80091d2e1b64220943d002900760d3801d000200ac019401d802e069c142805100523cdc015803700720074012802d009a00440c98bc2802f00340d38051001e00a400b802b000b00e40118013006a0014010403386d200dc01c80230066)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35149 : (runProg 6 (evenMask 217) (s35149,get4 s35149 0) p35149).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4433 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  intro h32 h38 h76 h82 h86 h88 h90 h100 h102 h106 h108 h116 h124
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u96 := (R u32 Z1606 32)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s35149 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3596,(R Z7520 u88 88),(R u1 Z3 1)⟩,⟨(R u15 Z731 15),Z4708,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1787,(R (R Z5677 u38 38) u102 102),Z1787,Z1787⟩,⟨(R Z2775 u22 22),Z6740,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z160,Z3771,Z7698,Z160⟩,⟨Z967,Z4879,Z967,Z967⟩,⟨(R Z2052 u38 38),Z5967,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R (R Z2988 u26 26) u42 42),Z6848,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R u79 Z344 79),Z4040,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u32 Z1200 32),(R Z5042 u76 76),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2327,(R Z6198 u82 82),Z2327,Z2327⟩,⟨Z3218,(R Z7094 u88 88),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z531 15),Z4422,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1452,(R (R Z5279 u38 38) u102 102),Z1452,Z1452⟩,⟨(R u113 Z2527 113),Z6462,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3376,(R Z7270 u82 82),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3644,(R Z7546 u88 88),(R u65 Z27 65)⟩,⟨(R u79 Z754 79),(R Z4748 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1841 u52 52),(R (R Z5766 u100 100) u124 124),(R Z1841 u52 52),(R Z1841 u52 52)⟩,⟨(R u63 Z2826 63),(R Z6762 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z195 1),Z3845,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1004,(R Z4909 u76 76),Z1004,Z1004⟩,⟨(R u106 Z2110 106),Z6022,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3031 63),Z6895,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z380,(R (R (R Z4088 u38 38) u76 76) u102 102),Z380,Z380⟩,⟨Z1287,Z5090,Z1287,Z1287⟩,⟨Z2364,Z6246,Z2364,Z2364⟩,⟨(R u63 Z3242 63),Z7151,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4477 u38 38) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1497,Z5450,Z1497,Z1497⟩,⟨(R u49 Z2547 49),Z6539,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3452,(R Z7319 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3686,Z7591,(R u1 Z44 1)⟩,⟨(R (R Z810 u76 76) u96 96),Z4800,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1977,(R (R Z5807 u38 38) u102 102),Z1977,Z1977⟩,⟨(R Z2880 u52 52),(R Z6797 u88 88),(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u65 Z239 65),Z3876,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u86 Z1059 86),(R Z4954 u76 76),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u106 Z2169 106),Z6087,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3124,(R Z6955 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4156 u38 38) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1341,(R Z5136 u124 124),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6310,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3265 63),(R (R Z7204 u82 82) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z676,(R (R Z4584 u100 100) u124 124),Z676,Z676⟩,⟨(R u86 Z1546 86),Z5487,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6599,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3498,(R Z7401 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3739,Z7650,(R u1 Z104 1)⟩,⟨Z935,(R (R Z4840 u38 38) u102 102),Z935,Z935⟩,⟨Z2025,(R Z5869 u124 124),Z2025,Z2025⟩,⟨(R u49 Z2921 49),Z6822,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3992,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1136,(R Z4990 u76 76),Z1136,Z1136⟩,⟨(R Z2211 u44 44),Z6147,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3188,(R Z7037 u82 82),Z3188,Z3188⟩⟩,⟨⟨Z470,Z4206,Z470,Z470⟩,⟨Z1389,(R Z5192 u124 124),Z1389,Z1389⟩,⟨(R u108 Z2492 108),(R Z6379 u88 88),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3320,(R Z7234 u82 82),Z3320,Z3320⟩⟩,⟨⟨Z708,(R (R Z4617 u38 38) u102 102),Z708,Z708⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5619 u38 38) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2705 49),(R Z6714 u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3545,(R Z7497 u88 88),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3616,(R Z7524 u88 88),(R u1 Z8 1)⟩,⟨(R u15 Z739 15),Z4726,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1808,Z5702,Z1808,Z1808⟩,⟨(R (R Z2779 u22 22) u38 38),Z6747,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨Z165,Z3810,Z7744,Z165⟩,⟨Z972,(R Z4892 u124 124),Z972,Z972⟩,⟨Z2066,Z5979,Z2066,Z2066⟩,⟨(R u106 Z2997 106),Z6859,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z359,(R Z4050 u76 76),Z359,Z359⟩,⟨Z1235,(R Z5050 u76 76),Z1235,Z1235⟩,⟨Z2338,(R Z6206 u82 82),Z2338,Z2338⟩,⟨Z3223,Z7117,Z3223,Z3223⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4436 u38 38) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1470 u31 31),(R (R Z5284 u38 38) u102 102),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u113 Z2531 113),Z6479,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3397,(R Z7292 u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3651,(R Z7553 u88 88),(R u65 Z31 65)⟩,⟨(R u15 Z760 15),Z4756,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1892 u38 38),(R (R Z5781 u100 100) u124 124),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2841 127),Z6769,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z206 1),Z3854,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4918 u76 76),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u106 Z2116 106),Z6031,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3056 127),(R (R Z6903 u82 82) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z392,(R Z4108 u76 76),Z392,Z392⟩,⟨(R u90 Z1320 90),Z5099,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u106 Z2375 106),Z6267,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3249 127),Z7162,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4500,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u32 Z1504 32),(R (R (R Z5464 u38 38) u100 100) u102 102),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2551 49),Z6547,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3460,Z7334,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3691,Z7614,(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4807,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1990,(R (R Z5811 u38 38) u102 102),Z1990,Z1990⟩,⟨(R u116 Z2886 116),(R Z6802 u88 88),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R Z268 u22 22),Z3881,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u86 Z1112 86),(R Z4960 u76 76),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u108 (R u106 Z2175 106) 108),(R Z6102 u82 82),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u127 Z3151 127),Z6972,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4168,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1362 u31 31),(R (R Z5157 u38 38) u102 102),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6347,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3269 63),(R (R Z7208 u82 82) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z688,(R (R Z4592 u38 38) u102 102),Z688,Z688⟩,⟨(R u32 Z1617 32),(R Z5504 u124 124),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u113 Z2635 113),Z6631,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3506,Z7413,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3747,Z7659,(R u65 Z117 65)⟩,⟨Z939,Z4846,Z939,Z939⟩,⟨Z2030,(R Z5887 u82 82),Z2030,Z2030⟩,⟨(R u113 Z2943 113),Z6828,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4004,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1167,(R Z5001 u76 76),Z1167,Z1167⟩,⟨(R u108 Z2218 108),Z6167,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3197,(R Z7046 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z4250,(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1394,(R (R Z5213 u38 38) u102 102),Z1394,Z1394⟩,⟨(R u108 Z2499 108),(R Z6398 u88 88),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3325,(R Z7240 u82 82),Z3325,Z3325⟩⟩,⟨⟨Z714,Z4626,Z714,Z714⟩,⟨(R (R Z1733 u38 38) u42 42),(R (R (R Z5623 u38 38) u102 102) u124 124),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨Z2724,Z6721,Z2724,Z2724⟩,⟨Z3553,(R Z7503 u88 88),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,(R Z7530 u88 88),(R u65 Z19 65)⟩,⟨(R u79 Z744 79),(R Z4736 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1813 u100 100),(R Z5707 u124 124),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u86 Z2792 86),(R Z6751 u82 82),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨Z179,Z3823,Z7757,Z179⟩,⟨Z978,(R Z4899 u124 124),Z978,Z978⟩,⟨(R (R Z2079 u100 100) u102 102),Z5991,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u90 Z3009 90),Z6870,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z369,(R Z4064 u76 76),Z369,Z369⟩,⟨(R u90 Z1262 90),(R (R Z5054 u76 76) u124 124),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2343,(R Z6218 u82 82),Z2343,Z2343⟩,⟨Z3227,Z7124,Z3227,Z3227⟩⟩,⟨⟨Z576,Z4450,Z576,Z576⟩,⟨Z1482,(R (R Z5434 u38 38) u102 102),Z1482,Z1482⟩,⟨(R u113 Z2535 113),Z6494,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3417,Z7299,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3661,(R Z7563 u88 88),(R u1 Z36 1)⟩,⟨(R u32 (R u15 Z764 15) 32),(R Z4766 u124 124),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1897,(R (R Z5793 u38 38) u102 102),Z1897,Z1897⟩,⟨(R u127 Z2850 127),Z6783,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3861,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1045 u22 22),(R Z4924 u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2125,(R Z6047 u88 88),Z2125,Z2125⟩,⟨(R u127 Z3063 127),(R Z6911 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z401,Z4122,Z401,Z401⟩,⟨(R u90 Z1327 90),(R (R Z5118 u38 38) u102 102),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u106 Z2381 106),Z6279,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3254 127),(R Z7176 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4510,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u90 Z1532 90),(R (R Z5476 u38 38) u102 102),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2572 113),Z6563,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3465,Z7360,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3699,Z7632,(R Z87 u82 82)⟩,⟨(R (R Z885 u22 22) u26 26),Z4812,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2006,(R (R Z5815 u38 38) u102 102),Z2006,Z2006⟩,⟨(R u116 Z2897 116),Z6808,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3886,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z4965 u76 76),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨(R u106 Z2179 106),(R Z6114 u88 88),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z3162 127),Z6995,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4176,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1369,(R (R Z5162 u38 38) u102 102),Z1369,Z1369⟩,⟨Z2454,(R Z6362 u88 88),Z2454,Z2454⟩,⟨(R u63 (R u32 Z3273 32) 63),(R (R Z7214 u82 82) u88 88),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨Z692,(R (R Z4604 u38 38) u102 102),Z692,Z692⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z5508 u124 124),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R (R u116 (R Z2694 u100 100) 116) u124 124),Z6659,(R (R u116 (R Z2694 u100 100) 116) u124 124),(R (R u116 (R Z2694 u100 100) 116) u124 124)⟩,⟨Z3517,Z7434,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3759,Z7676,(R u65 Z128 65)⟩,⟨Z949,(R Z4867 u100 100),Z949,Z949⟩,⟨Z2038,Z5951,Z2038,Z2038⟩,⟨(R u113 Z2953 113),Z6832,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4016 u38 38) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1179 u88 88),(R (R (R Z5023 u38 38) u76 76) u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2241,(R (R Z6178 u82 82) u88 88),Z2241,Z2241⟩,⟨Z3203,Z7067,Z3203,Z3203⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z4334 u38 38) u102 102),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1404,Z5243,Z1404,Z1404⟩,⟨(R u49 Z2511 49),Z6415,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3342,(R Z7246 u82 82),Z3342,Z3342⟩⟩,⟨⟨Z719,(R Z4642 u124 124),Z719,Z719⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5648 u124 124),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2733 113),Z6730,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3560,(R Z7508 u88 88),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3637,(R Z7537 u88 88),(R u65 Z23 65)⟩,⟨(R u79 Z749 79),(R Z4743 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1822,(R (R (R Z5757 u38 38) u100 100) u102 102),Z1822,Z1822⟩,⟨Z2806,(R Z6755 u82 82),Z2806,Z2806⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3830,Z7799,(R (R Z191 u76 76) u100 100)⟩,⟨Z987,(R Z4903 u124 124),Z987,Z987⟩,⟨(R Z2105 u42 42),Z6006,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3019 63),(R Z6884 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z376,(R (R Z4082 u76 76) u100 100),Z376,Z376⟩,⟨(R u90 Z1268 90),(R (R Z5064 u38 38) u102 102),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2348,(R Z6230 u82 82),Z2348,Z2348⟩,⟨(R u63 Z3235 63),Z7133,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4462 u124 124),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1493,(R Z5441 u124 124),Z1493,Z1493⟩,⟨(R u113 Z2539 113),Z6530,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3433,(R Z7310 u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3668,Z7577,(R u1 Z40 1)⟩,⟨(R u32 (R u15 Z768 15) 32),(R (R Z4775 u38 38) u102 102),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R Z1919 u102 102),(R (R Z5803 u38 38) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2862,Z6792,Z2862,Z2862⟩⟩,⟨⟨(R u65 Z232 65),Z3868,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u86 Z1052 86),(R Z4932 u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6063,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R Z3094 u44 44),(R Z6947 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z405 u88 88),Z4144,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u90 (R Z1336 u82 82) 90),(R Z5125 u124 124),(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨Z2390,Z6291,Z2390,Z2390⟩,⟨(R u127 Z3260 127),(R (R Z7188 u82 82) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4568 u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1536,(R (R Z5480 u38 38) u102 102),Z1536,Z1536⟩,⟨(R u49 Z2610 49),Z6579,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3491,Z7376,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3706,Z7643,(R u1 Z92 1)⟩,⟨Z917,Z4834,Z917,Z917⟩,⟨Z2015,(R Z5833 u124 124),Z2015,Z2015⟩,⟨Z2912,Z6818,Z2912,Z2912⟩⟩,⟨⟨Z284,Z3978,Z284,Z284⟩,⟨Z1129,(R Z4985 u76 76),Z1129,Z1129⟩,⟨(R u106 Z2187 106),Z6134,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u127 Z3166 127),Z7025,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4186,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1376,(R Z5188 u124 124),Z1376,Z1376⟩,⟨(R Z2477 u44 44),(R Z6371 u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3298 127),(R Z7228 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z702,(R (R (R Z4613 u38 38) u102 102) u124 124),Z702,Z702⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5608 u38 38) u100 100) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R u116 (R Z2698 u100 100) 116) u124 124),Z6694,(R (R u116 (R Z2698 u100 100) 116) u124 124),(R (R u116 (R Z2698 u100 100) 116) u124 124)⟩,⟨Z3524,(R Z7489 u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z141,Z3763,Z7691,Z141⟩,⟨Z960,(R (R Z4872 u38 38) u102 102),Z960,Z960⟩,⟨Z2048,Z5959,Z2048,Z2048⟩,⟨Z2961,Z6841,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z335 79),Z4028,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u32 Z1190 32),(R (R (R (R Z5027 u38 38) u76 76) u102 102) u124 124),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2300,(R Z6186 u82 82),Z2300,Z2300⟩,⟨Z3212,(R Z7085 u88 88),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z518 15),Z4356,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1414,(R (R (R Z5268 u38 38) u100 100) u102 102),Z1414,Z1414⟩,⟨(R u49 Z2518 49),Z6450,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3357,(R Z7255 u82 82),Z3357,Z3357⟩⟩,⟨⟨Z723,Z4696,Z723,Z723⟩,⟨Z1773,(R Z5652 u124 124),Z1773,Z1773⟩,⟨(R u113 Z2744 113),Z6735,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3589,(R Z7513 u88 88),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,(R Z7521 u88 88),(R u1 Z4 1)⟩,⟨(R u15 Z732 15),(R Z4714 u124 124),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1788,(R (R (R Z5678 u38 38) u102 102) u124 124),Z1788,Z1788⟩,⟨(R (R Z2776 u22 22) u38 38),Z6741,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨Z161,Z3773,Z7704,Z161⟩,⟨Z969,(R Z4881 u124 124),Z969,Z969⟩,⟨(R Z2054 u38 38),(R Z5974 u88 88),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R (R Z2989 u26 26) u42 42),Z6852,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4042 u124 124),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1201,(R Z5044 u76 76),Z1201,Z1201⟩,⟨Z2329,(R Z6199 u82 82),Z2329,Z2329⟩,⟨Z3220,Z7103,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4433 u38 38) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1464,(R (R Z5281 u38 38) u102 102),Z1464,Z1464⟩,⟨(R u113 Z2528 113),Z6466,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3378,(R Z7274 u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3645,(R Z7548 u88 88),(R u65 Z28 65)⟩,⟨(R u79 Z757 79),(R (R Z4749 u76 76) u124 124),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z5774 u100 100),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u127 Z2834 127),(R Z6763 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z199 1),Z3847,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u116 Z1005 116),(R (R (R Z4912 u38 38) u76 76) u102 102),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨(R u106 Z2112 106),Z6023,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3035 63),Z6897,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z383,(R Z4090 u76 76),Z383,Z383⟩,⟨(R u90 Z1315 90),(R (R Z5093 u38 38) u102 102),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R (R Z2369 u38 38) u42 42),Z6250,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3244 63),Z7154,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4478 u38 38) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1499,Z5451,Z1499,Z1499⟩,⟨(R u49 Z2548 49),Z6542,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3454,Z7324,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3688,Z7596,(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4801,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1978,(R (R Z5808 u38 38) u102 102),Z1978,Z1978⟩,⟨(R Z2881 u52 52),(R Z6798 u88 88),(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨Z247,Z3878,Z247,Z247⟩,⟨Z1075,(R (R Z4956 u76 76) u100 100),Z1075,Z1075⟩,⟨(R u106 Z2172 106),Z6095,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3127 63),(R Z6958 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4158,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1343,(R (R (R Z5148 u38 38) u100 100) u102 102),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6311,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3266 63),(R (R Z7205 u82 82) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z677,(R Z4586 u100 100),Z677,Z677⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5496,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2632 113),Z6607,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3500,(R Z7404 u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z113,Z3742,Z7651,Z113⟩,⟨Z936,Z4841,Z936,Z936⟩,⟨Z2027,Z5870,Z2027,Z2027⟩,⟨(R u49 Z2930 49),Z6823,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z300,Z3998,Z300,Z300⟩,⟨(R Z1153 u31 31),(R (R (R Z4993 u38 38) u76 76) u102 102),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R Z2212 u44 44),Z6155,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3194,(R (R Z7039 u82 82) u88 88),Z3194,Z3194⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4218 u38 38) u102 102),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1390,Z5209,Z1390,Z1390⟩,⟨Z2494,(R Z6386 u88 88),Z2494,Z2494⟩,⟨Z3321,(R Z7236 u82 82),Z3321,Z3321⟩⟩,⟨⟨Z709,(R (R Z4618 u38 38) u102 102),Z709,Z709⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5620 u38 38) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2706 49),(R Z6717 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3546,(R Z7500 u88 88),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3617,(R Z7525 u88 88),(R u1 Z9 1)⟩,⟨(R (R u15 Z741 15) u31 31),(R Z4730 u124 124),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1809,Z5704,Z1809,Z1809⟩,⟨Z2781,(R Z6748 u82 82),Z2781,Z2781⟩⟩,⟨⟨Z166,Z3811,Z7747,Z166⟩,⟨Z973,Z4893,Z973,Z973⟩,⟨Z2076,Z5982,Z2076,Z2076⟩,⟨(R u90 Z2998 90),Z6861,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z360,(R Z4052 u76 76),Z360,Z360⟩,⟨Z1247,(R Z5051 u76 76),Z1247,Z1247⟩,⟨Z2339,(R Z6207 u82 82),Z2339,Z2339⟩,⟨Z3224,Z7119,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z557 79),Z4438,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1471 u31 31),(R Z5308 u124 124),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u113 Z2532 113),Z6487,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3399,(R Z7293 u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3652,(R Z7555 u88 88),(R u65 Z32 65)⟩,⟨(R u32 (R u15 Z761 15) 32),(R (R Z4759 u38 38) u102 102),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R Z1893 u38 38),(R Z5785 u100 100),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2846 127),Z6770,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z207 1),Z3858,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1023,(R (R Z4919 u76 76) u124 124),Z1023,Z1023⟩,⟨(R u106 Z2119 106),(R Z6034 u82 82),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u127 Z3057 127),(R Z6905 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z394,(R (R Z4114 u76 76) u124 124),Z394,Z394⟩,⟨(R u90 Z1321 90),(R Z5100 u124 124),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2377,Z6270,Z2377,Z2377⟩,⟨(R u127 Z3250 127),Z7169,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4502,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1510,(R Z5470 u100 100),Z1510,Z1510⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6554,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3462,Z7336,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3694,Z7617,(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4809,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2001,(R (R (R Z5812 u38 38) u102 102) u124 124),Z2001,Z2001⟩,⟨Z2888,(R Z6804 u88 88),Z2888,Z2888⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3882,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u86 Z1122 86),(R Z4962 u76 76),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z6103 u82 82),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u127 Z3152 127),Z6975,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4170,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1363 u31 31),(R (R Z5159 u38 38) u102 102),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6350 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3270 63),(R (R Z7209 u82 82) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z689,(R (R Z4598 u38 38) u102 102),Z689,Z689⟩,⟨(R u32 Z1623 32),Z5505,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u113 Z2636 113),Z6638,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3510,Z7422,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3749,Z7665,(R u65 Z118 65)⟩,⟨Z940,(R Z4847 u124 124),Z940,Z940⟩,⟨Z2035,(R Z5899 u88 88),Z2035,Z2035⟩,⟨(R u113 Z2946 113),Z6829,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4010 u100 100),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1168,(R (R (R (R Z5012 u38 38) u76 76) u100 100) u102 102),Z1168,Z1168⟩,⟨(R u108 Z2219 108),(R Z6170 u82 82),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3199,(R Z7049 u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u90 Z491 90),Z4318,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u32 Z1399 32),Z5218,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2504,(R Z6399 u88 88),Z2504,Z2504⟩,⟨Z3326,(R Z7241 u82 82),Z3326,Z3326⟩⟩,⟨⟨Z715,Z4628,Z715,Z715⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z5624 u38 38) u102 102),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u113 Z2727 113),Z6725,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3555,(R Z7504 u88 88),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,(R Z7532 u88 88),(R u65 Z20 65)⟩,⟨(R u79 Z745 79),(R Z4738 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1814 u100 100),(R (R (R Z5753 u38 38) u100 100) u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u86 Z2794 86),(R Z6752 u82 82),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R Z188 u76 76),Z3826,Z7764,(R Z188 u76 76)⟩,⟨Z981,Z4900,Z981,Z981⟩,⟨(R (R Z2082 u100 100) u102 102),Z5994,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u106 (R u90 Z3010 90) 106),Z6873,(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩⟩,⟨⟨Z372,(R Z4070 u76 76),Z372,Z372⟩,⟨(R u90 Z1264 90),(R Z5055 u76 76),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2344,(R Z6219 u82 82),Z2344,Z2344⟩,⟨Z3228,Z7127,Z3228,Z3228⟩⟩,⟨⟨Z579,Z4454,Z579,Z579⟩,⟨Z1490,Z5437,Z1490,Z1490⟩,⟨(R u113 Z2536 113),Z6495,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3418,(R Z7307 u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3663,(R Z7566 u88 88),(R u1 Z37 1)⟩,⟨(R u15 Z765 15),Z4769,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1911,(R (R (R Z5794 u38 38) u102 102) u124 124),Z1911,Z1911⟩,⟨(R u127 Z2852 127),Z6785,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3863,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1046 u22 22),(R Z4925 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2135,Z6054,Z2135,Z2135⟩,⟨(R Z3068 u124 124),(R Z6913 u82 82),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R Z402 u88 88),Z4138,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u90 Z1330 90),Z5119,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2384,Z6286,Z2384,Z2384⟩,⟨(R u127 Z3256 127),(R Z7178 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4554 u38 38) u100 100) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u90 Z1533 90),(R (R Z5477 u38 38) u102 102),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2573 113),Z6566,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3467,Z7371,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z88,Z3701,Z7633,Z88⟩,⟨(R (R Z886 u22 22) u26 26),Z4826,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2007,(R (R (R Z5816 u38 38) u102 102) u124 124),Z2007,Z2007⟩,⟨Z2899,Z6810,Z2899,Z2899⟩⟩,⟨⟨Z275,(R (R Z3939 u38 38) u102 102),Z275,Z275⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z4979 u76 76),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨(R u106 Z2180 106),(R Z6115 u88 88),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u127 Z3163 127),Z7000,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4178,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1370,(R (R (R Z5163 u38 38) u102 102) u124 124),Z1370,Z1370⟩,⟨Z2468,(R Z6363 u88 88),Z2468,Z2468⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7216 u82 82),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨Z693,(R (R Z4606 u38 38) u102 102),Z693,Z693⟩,⟨(R u32 (R Z1630 u31 31) 32),(R (R Z5589 u38 38) u102 102),(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R (R u116 Z2695 116) u124 124),Z6667,(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩,⟨Z3519,Z7444,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3760,Z7688,(R u65 Z129 65)⟩,⟨Z950,(R (R Z4868 u38 38) u102 102),Z950,Z950⟩,⟨Z2039,Z5954,Z2039,Z2039⟩,⟨(R u113 Z2955 113),Z6837,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4018,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1180 u88 88),(R (R (R Z5024 u38 38) u76 76) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R (R Z6179 u82 82) u88 88),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3208,Z7081,Z3208,Z3208⟩⟩,⟨⟨(R u106 (R u90 Z504 90) 106),(R (R Z4336 u38 38) u102 102),(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,⟨(R u32 Z1411 32),(R Z5245 u124 124),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u49 Z2512 49),Z6422,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3345,(R Z7248 u82 82),Z3345,Z3345⟩⟩,⟨⟨Z720,Z4646,Z720,Z720⟩,⟨(R (R Z1761 u100 100) u102 102),Z5649,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2738 113),(R Z6731 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3561,(R Z7510 u88 88),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3639,(R Z7538 u88 88),(R u65 Z24 65)⟩,⟨(R u79 Z750 79),(R Z4745 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1825,(R (R (R Z5758 u38 38) u100 100) u102 102),Z1825,Z1825⟩,⟨(R u63 Z2814 63),(R Z6756 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3831,Z7819,(R (R Z192 u76 76) u100 100)⟩,⟨(R Z992 u52 52),(R Z4904 u76 76),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨(R Z2107 u42 42),Z6007,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3023 63),Z6888,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z377,(R (R (R Z4085 u38 38) u76 76) u102 102),Z377,Z377⟩,⟨(R u90 Z1271 90),(R Z5071 u124 124),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2351,(R Z6231 u82 82),Z2351,Z2351⟩,⟨(R u63 Z3237 63),Z7136,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4464 u124 124),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1494,(R (R Z5445 u38 38) u102 102),Z1494,Z1494⟩,⟨(R u113 Z2540 113),Z6534,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3434,(R Z7312 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3670,Z7578,(R u1 Z41 1)⟩,⟨(R u79 Z786 79),Z4780,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1920 u102 102),(R (R Z5804 u38 38) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2863,(R Z6794 u88 88),Z2863,Z2863⟩⟩,⟨⟨(R u65 Z233 65),Z3873,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u86 Z1053 86),(R (R Z4935 u76 76) u124 124),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6066,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R (R Z3095 u44 44) u52 52),(R Z6948 u88 88),(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨Z406,(R Z4150 u100 100),Z406,Z406⟩,⟨(R u90 (R Z1338 u82 82) 90),(R (R Z5129 u38 38) u102 102),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u106 Z2393 106),(R Z6295 u88 88),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3261 127),(R Z7191 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4574 u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5482,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6587,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3493,Z7379,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3716,Z7645,(R u1 Z100 1)⟩,⟨Z922,Z4835,Z922,Z922⟩,⟨Z2016,(R Z5837 u124 124),Z2016,Z2016⟩,⟨(R u49 Z2914 49),Z6819,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u86 Z285 86),Z3980,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1130,(R Z4987 u76 76),Z1130,Z1130⟩,⟨Z2189,Z6135,Z2189,Z2189⟩,⟨Z3175,Z7026,Z3175,Z3175⟩⟩,⟨⟨(R u65 Z452 65),Z4188,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1381,Z5189,Z1381,Z1381⟩,⟨Z2478,(R Z6374 u88 88),Z2478,Z2478⟩,⟨(R (R Z3316 u96 96) u124 124),(R Z7229 u82 82),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨Z703,(R (R (R Z4614 u38 38) u102 102) u124 124),Z703,Z703⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5611 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R u116 (R Z2699 u100 100) 116) u124 124),Z6695,(R (R u116 (R Z2699 u100 100) 116) u124 124),(R (R u116 (R Z2699 u100 100) 116) u124 124)⟩,⟨Z3525,(R Z7491 u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z146,Z3764,Z7693,Z146⟩,⟨Z961,(R (R Z4873 u38 38) u102 102),Z961,Z961⟩,⟨Z2049,(R Z5962 u82 82),Z2049,Z2049⟩,⟨Z2965,Z6844,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z340 79),Z4034,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u32 Z1191 32),(R (R (R Z5028 u38 38) u76 76) u102 102),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2318,(R Z6190 u82 82),Z2318,Z2318⟩,⟨Z3214,(R Z7088 u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z519 15),Z4360,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u90 Z1422 90),(R Z5273 u100 100),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u49 Z2524 49),Z6454,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3359,(R Z7256 u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z727 15),Z4698,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1782,(R (R (R Z5663 u38 38) u100 100) u102 102),Z1782,Z1782⟩,⟨(R u113 Z2745 113),Z6737,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3591,(R Z7514 u88 88),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3614,(R Z7522 u88 88),(R u1 Z5 1)⟩,⟨(R u15 Z735 15),Z4718,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1789,(R (R Z5679 u38 38) u102 102),Z1789,Z1789⟩,⟨(R (R Z2777 u22 22) u38 38),Z6744,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨Z162,Z3774,Z7714,Z162⟩,⟨Z970,Z4889,Z970,Z970⟩,⟨Z2064,(R Z5975 u88 88),Z2064,Z2064⟩,⟨(R (R Z2990 u26 26) u42 42),Z6854,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨Z353,(R Z4044 u124 124),Z353,Z353⟩,⟨(R u32 Z1202 32),(R Z5047 u76 76),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2330,(R Z6202 u82 82),Z2330,Z2330⟩,⟨Z3221,Z7106,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4434 u38 38) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1468 u31 31),(R (R Z5282 u38 38) u102 102),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u113 Z2529 113),Z6467,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3394,(R Z7276 u82 82),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3647,(R Z7550 u88 88),(R u65 Z29 65)⟩,⟨Z758,(R Z4750 u76 76),Z758,Z758⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z5777 u100 100) u124 124),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u127 Z2837 127),(R Z6765 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3848,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u116 Z1006 116),(R Z4916 u76 76),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R u106 Z2113 106),Z6026,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3036 63),Z6899,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z386,(R Z4104 u76 76),Z386,Z386⟩,⟨(R u90 Z1317 90),Z5094,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R (R Z2370 u38 38) u42 42),Z6254,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 (R Z3247 u31 31) 63),Z7157,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4492,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1500,(R Z5452 u124 124),Z1500,Z1500⟩,⟨(R u49 Z2549 49),Z6543,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3456,Z7331,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3689,Z7604,(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4803 u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1983,(R (R (R Z5809 u38 38) u102 102) u124 124),Z1983,Z1983⟩,⟨Z2883,(R Z6799 u88 88),Z2883,Z2883⟩⟩,⟨⟨Z249,Z3879,Z249,Z249⟩,⟨(R u86 Z1110 86),(R (R (R Z4957 u38 38) u76 76) u102 102),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u108 (R u106 Z2173 106) 108),Z6098,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u63 Z3128 63),Z6961,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z423 1),Z4160,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1356,(R Z5153 u100 100),Z1356,Z1356⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6334,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3267 63),(R (R Z7206 u82 82) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z682,(R Z4588 u100 100),Z682,Z682⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5497 u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2633 113),Z6615,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3501,(R Z7407 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3745,Z7653,(R u65 Z115 65)⟩,⟨Z937,Z4843,Z937,Z937⟩,⟨Z2028,(R Z5872 u124 124),Z2028,Z2028⟩,⟨(R u49 Z2932 49),Z6825,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z302 15),Z4000,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1154 u31 31),(R Z4999 u76 76),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R Z2214 u44 44),Z6163,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3195,(R Z7041 u82 82),Z3195,Z3195⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4234,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1392,Z5210,Z1392,Z1392⟩,⟨(R u108 Z2497 108),(R Z6387 u88 88),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3323,(R Z7237 u82 82),Z3323,Z3323⟩⟩,⟨⟨Z711,(R (R Z4619 u38 38) u102 102),Z711,Z711⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5621 u38 38) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2707 49),Z6719,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3547,(R Z7501 u88 88),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3618,(R Z7527 u88 88),(R u1 Z12 1)⟩,⟨(R u79 Z742 79),(R Z4733 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1810,(R Z5705 u124 124),Z1810,Z1810⟩,⟨(R u86 Z2783 86),(R Z6749 u82 82),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨Z167,Z3813,Z7750,Z167⟩,⟨Z975,(R Z4896 u124 124),Z975,Z975⟩,⟨(R (R Z2077 u100 100) u102 102),Z5986,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u106 (R u90 Z3001 90) 106),Z6862,(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩⟩,⟨⟨Z365,(R Z4061 u76 76),Z365,Z365⟩,⟨(R Z1259 u26 26),(R (R Z5052 u76 76) u124 124),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2341,(R Z6210 u82 82),Z2341,Z2341⟩,⟨Z3225,Z7120,Z3225,Z3225⟩⟩,⟨⟨(R Z562 u76 76),Z4446,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1478,Z5431,Z1478,Z1478⟩,⟨(R u113 Z2533 113),Z6490,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3412,Z7296,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3654,(R Z7556 u88 88),(R u65 Z34 65)⟩,⟨(R u15 Z762 15),Z4764,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1894 u38 38),(R (R Z5790 u38 38) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2847 127),Z6772,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z211 1),Z3859,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1037,(R Z4920 u76 76),Z1037,Z1037⟩,⟨Z2121,(R Z6035 u82 82),Z2121,Z2121⟩,⟨(R u127 Z3061 127),(R Z6907 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z397,(R (R Z4116 u76 76) u124 124),Z397,Z397⟩,⟨(R u90 Z1324 90),Z5101,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2378,Z6271,Z2378,Z2378⟩,⟨(R u127 Z3252 127),Z7172,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4506 u124 124),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u32 Z1516 32),(R (R Z5471 u100 100) u124 124),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6555,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3463,Z7341,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3696,Z7622,(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4810,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2002,(R (R Z5813 u38 38) u102 102),Z2002,Z2002⟩,⟨(R u116 Z2891 116),(R Z6805 u88 88),(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3884,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z4963 u76 76),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6106,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u127 Z3153 127),Z6981,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4172,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1364 u31 31),(R (R Z5160 u38 38) u102 102),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6354 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R (R Z7211 u82 82) u88 88),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨Z690,(R (R Z4600 u38 38) u102 102),Z690,Z690⟩,⟨(R u32 Z1624 32),(R Z5506 u124 124),(R u32 Z1624 32),(R u32 Z1624 32)⟩,⟨(R u116 Z2680 116),Z6639,(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3512,Z7426,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,Z7669,(R u65 Z126 65)⟩,⟨Z941,(R (R (R Z4859 u38 38) u100 100) u102 102),Z941,Z941⟩,⟨Z2036,Z5915,Z2036,Z2036⟩,⟨(R u113 Z2947 113),Z6830,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4012 u100 100),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1176 u88 88),(R (R (R Z5019 u76 76) u100 100) u124 124),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2223 108),(R Z6171 u82 82),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3200,(R Z7052 u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u106 Z492 106),(R Z4330 u100 100),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u32 Z1400 32),(R Z5220 u124 124),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u49 Z2509 49),Z6402,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3327,(R Z7242 u82 82),Z3327,Z3327⟩⟩,⟨⟨Z717,Z4636,Z717,Z717⟩,⟨(R Z1735 u38 38),Z5628,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2731 113),Z6727,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3557,(R Z7505 u88 88),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R Z7533 u88 88),(R u65 Z21 65)⟩,⟨(R u79 Z747 79),(R Z4739 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1815 u100 100),(R (R (R Z5755 u38 38) u100 100) u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u86 Z2797 86),(R Z6753 u82 82),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3828,Z7768,(R (R Z189 u76 76) u100 100)⟩,⟨Z982,(R Z4901 u124 124),Z982,Z982⟩,⟨Z2083,Z6002,Z2083,Z2083⟩,⟨(R u106 (R u90 Z3011 90) 106),Z6880,(R u106 (R u90 Z3011 90) 106),(R u106 (R u90 Z3011 90) 106)⟩⟩,⟨⟨Z374,(R Z4072 u76 76),Z374,Z374⟩,⟨(R u90 Z1265 90),(R (R Z5056 u76 76) u124 124),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2345,(R Z6226 u82 82),Z2345,Z2345⟩,⟨Z3229,Z7129,Z3229,Z3229⟩⟩,⟨⟨Z586,Z4456,Z586,Z586⟩,⟨Z1491,Z5439,Z1491,Z1491⟩,⟨(R u113 Z2537 113),Z6498,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3420,(R Z7308 u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3665,Z7568,(R u1 Z38 1)⟩,⟨(R u32 (R u15 Z766 15) 32),Z4771,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1912,(R (R Z5795 u38 38) u102 102),Z1912,Z1912⟩,⟨Z2855,Z6789,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z226 65),Z3864,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1048 u22 22),(R (R Z4927 u76 76) u100 100),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u108 (R u106 Z2163 106) 108),Z6058,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨Z3084,(R Z6915 u82 82),Z3084,Z3084⟩⟩,⟨⟨(R Z403 u88 88),Z4140,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u90 Z1333 90),Z5123,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u106 Z2386 106),Z6287,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3257 127),(R Z7180 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4556 u38 38) u100 100) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u86 Z1534 86),(R (R Z5478 u38 38) u102 102),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2575 113),Z6567,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3488,Z7373,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3703,Z7634,(R u1 Z89 1)⟩,⟨(R Z887 u22 22),(R (R Z4829 u38 38) u102 102),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2009,Z5824,Z2009,Z2009⟩,⟨(R u116 Z2902 116),Z6812,(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨(R u86 Z276 86),(R Z3974 u76 76),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R (R Z4981 u76 76) u100 100),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u106 Z2181 106),Z6130,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3164 127),Z7018,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4182 u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1371,(R (R Z5164 u38 38) u102 102),Z1371,Z1371⟩,⟨Z2469,(R Z6366 u88 88),Z2469,Z2469⟩,⟨(R u127 Z3292 127),(R Z7226 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z694,(R (R Z4608 u38 38) u102 102),Z694,Z694⟩,⟨(R u32 (R Z1631 u31 31) 32),Z5594,(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R u116 (R Z2696 u100 100) 116),Z6670,(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩,⟨Z3521,Z7445,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3761,Z7689,(R u65 Z130 65)⟩,⟨Z951,(R (R Z4870 u38 38) u102 102),Z951,Z951⟩,⟨Z2040,Z5955,Z2040,Z2040⟩,⟨(R u113 Z2956 113),Z6838,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4020,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1181,(R (R (R Z5025 u38 38) u76 76) u102 102),Z1181,Z1181⟩,⟨(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),(R Z6182 u82 82),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124)⟩,⟨Z3209,(R Z7082 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u106 (R u90 Z505 90) 106),Z4340,(R u106 (R u90 Z505 90) 106),(R u106 (R u90 Z505 90) 106)⟩,⟨(R u32 Z1412 32),(R (R Z5249 u38 38) u102 102),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u49 Z2514 49),Z6446,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3352,(R Z7250 u82 82),Z3352,Z3352⟩⟩,⟨⟨Z721,Z4648,Z721,Z721⟩,⟨Z1765,(R Z5650 u124 124),Z1765,Z1765⟩,⟨(R u113 Z2739 113),Z6733,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3572,(R Z7511 u88 88),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,(R Z7539 u88 88),(R u65 Z25 65)⟩,⟨(R u79 Z751 79),(R Z4746 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1831,(R (R (R (R Z5759 u38 38) u100 100) u102 102) u124 124),Z1831,Z1831⟩,⟨(R u63 Z2815 63),(R Z6757 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3832,Z7828,(R (R Z193 u76 76) u100 100)⟩,⟨(R Z994 u52 52),(R Z4906 u76 76),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨(R Z2108 u42 42),Z6014,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3024 63),Z6891,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z378,(R (R (R Z4086 u38 38) u76 76) u102 102),Z378,Z378⟩,⟨Z1277,Z5072,Z1277,Z1277⟩,⟨Z2352,(R Z6238 u88 88),Z2352,Z2352⟩,⟨(R u63 Z3238 63),Z7144,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z618,Z4466,Z618,Z618⟩,⟨Z1495,Z5446,Z1495,Z1495⟩,⟨Z2541,Z6535,Z2541,Z2541⟩,⟨Z3437,(R Z7313 u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3680,Z7587,(R u1 Z42 1)⟩,⟨(R u79 Z788 79),(R Z4782 u124 124),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1922 u102 102),(R (R (R Z5805 u38 38) u102 102) u124 124),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2873,(R Z6795 u88 88),Z2873,Z2873⟩⟩,⟨⟨(R u65 Z237 65),Z3874,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u86 Z1057 86),(R Z4936 u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u106 Z2167 106),Z6079,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R (R Z3096 u44 44) u52 52),(R Z6949 u88 88),(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4152 u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z5134,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R Z2398 u102 102),Z6302,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3263 127),(R (R Z7202 u82 82) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z669,(R Z4576 u100 100),Z669,Z669⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5484,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6595,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3495,(R Z7398 u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3719,Z7646,(R u1 Z101 1)⟩,⟨Z926,(R Z4836 u124 124),Z926,Z926⟩,⟨Z2019,(R Z5855 u124 124),Z2019,Z2019⟩,⟨(R u49 Z2917 49),Z6820,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u86 Z287 86),Z3982,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1132,(R Z4988 u76 76),Z1132,Z1132⟩,⟨Z2203,Z6139,Z2203,Z2203⟩,⟨Z3177,Z7033,Z3177,Z3177⟩⟩,⟨⟨Z455,Z4194,Z455,Z455⟩,⟨Z1382,(R Z5190 u124 124),Z1382,Z1382⟩,⟨(R Z2479 u44 44),(R Z6375 u88 88),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3317,(R Z7231 u82 82),Z3317,Z3317⟩⟩,⟨⟨Z705,(R (R (R Z4615 u38 38) u102 102) u124 124),Z705,Z705⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5613 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2700,Z6711,Z2700,Z2700⟩,⟨Z3536,(R Z7494 u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z158,Z3765,Z7695,Z158⟩,⟨Z965,(R (R (R Z4874 u38 38) u102 102) u124 124),Z965,Z965⟩,⟨Z2050,(R Z5963 u82 82),Z2050,Z2050⟩,⟨Z2966,Z6846,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z341 79),Z4036,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1192,(R Z5032 u76 76),Z1192,Z1192⟩,⟨Z2319,(R Z6194 u82 82),Z2319,Z2319⟩,⟨Z3215,(R Z7091 u88 88),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z529 15),(R Z4362 u124 124),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R Z5275 u100 100) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,⟨(R u113 Z2525 113),Z6455,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3372,(R Z7258 u82 82),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z728 15),(R Z4704 u124 124),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1785,(R (R Z5674 u38 38) u102 102),Z1785,Z1785⟩,⟨Z2750,Z6738,Z2750,Z2750⟩,⟨Z3593,(R Z7515 u88 88),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3615,(R Z7523 u88 88),(R u1 Z6 1)⟩,⟨(R u15 Z737 15),Z4720,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1791,(R Z5700 u124 124),Z1791,Z1791⟩,⟨(R (R Z2778 u22 22) u38 38),Z6746,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z164,Z3806,Z7733,Z164⟩,⟨Z971,Z4891,Z971,Z971⟩,⟨Z2065,Z5978,Z2065,Z2065⟩,⟨(R (R Z2991 u26 26) u42 42),Z6855,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨Z356,Z4046,Z356,Z356⟩,⟨(R Z1205 u22 22),(R Z5048 u76 76),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2331,(R Z6203 u82 82),Z2331,Z2331⟩,⟨Z3222,Z7108,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4435 u38 38) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1469 u31 31),(R (R (R Z5283 u38 38) u102 102) u124 124),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u113 Z2530 113),Z6478,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3395,(R Z7277 u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3649,(R Z7551 u88 88),(R u65 Z30 65)⟩,⟨(R u15 Z759 15),Z4753,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1871,(R Z5779 u100 100),Z1871,Z1871⟩,⟨(R u127 Z2840 127),Z6767,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3849,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u116 Z1016 116),(R Z4917 u76 76),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨(R u106 Z2115 106),Z6027,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3037 63),Z6900,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z390,(R Z4106 u76 76),Z390,Z390⟩,⟨(R u90 Z1318 90),Z5098,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R Z2371 u42 42),Z6255,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u127 Z3248 127),Z7159,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4498,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u32 Z1503 32),Z5453,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u49 Z2550 49),Z6546,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3458,Z7333,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3690,Z7611,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4804 u38 38) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1989,(R (R Z5810 u38 38) u102 102),Z1989,Z1989⟩,⟨(R Z2884 u52 52),(R Z6800 u88 88),(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨Z258,Z3880,Z258,Z258⟩,⟨(R u86 Z1111 86),(R Z4958 u76 76),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u108 (R u106 Z2174 106) 108),Z6099,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u63 Z3140 63),Z6970,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4166,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1361,(R (R Z5155 u100 100) u124 124),Z1361,Z1361⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6343,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R (R Z7207 u82 82) u88 88),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨Z687,(R (R Z4590 u38 38) u102 102),Z687,Z687⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5503,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2634 113),Z6623,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3505,(R Z7410 u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3746,Z7658,(R u65 Z116 65)⟩,⟨Z938,Z4845,Z938,Z938⟩,⟨Z2029,Z5883,Z2029,Z2029⟩,⟨(R u113 Z2940 113),Z6827,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4002,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1155 u31 31),(R (R Z5000 u76 76) u124 124),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u108 Z2217 108),Z6166,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3196,(R Z7043 u82 82),Z3196,Z3196⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4238,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1393,(R Z5212 u100 100),Z1393,Z1393⟩,⟨(R u108 Z2498 108),(R Z6395 u88 88),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3324,(R Z7238 u82 82),Z3324,Z3324⟩⟩,⟨⟨Z712,(R (R Z4620 u38 38) u102 102),Z712,Z712⟩,⟨Z1712,(R (R Z5622 u38 38) u102 102),Z1712,Z1712⟩,⟨(R u49 Z2719 49),Z6720,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3550,(R Z7502 u88 88),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3619,(R Z7529 u88 88),(R u1 Z18 1)⟩,⟨(R u79 Z743 79),(R Z4734 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1812 u100 100),Z5706,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u86 Z2788 86),(R (R Z6750 u82 82) u88 88),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨Z173,Z3814,Z7753,Z173⟩,⟨Z976,Z4898,Z976,Z976⟩,⟨(R (R Z2078 u100 100) u102 102),Z5990,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u106 Z3008 106),Z6865,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z366,(R Z4063 u76 76),Z366,Z366⟩,⟨(R Z1260 u26 26),(R Z5053 u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2342,(R Z6211 u82 82),Z2342,Z2342⟩,⟨Z3226,Z7122,Z3226,Z3226⟩⟩,⟨⟨Z567,Z4448,Z567,Z567⟩,⟨Z1479,(R Z5433 u100 100),Z1479,Z1479⟩,⟨(R u113 Z2534 113),Z6491,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3415,Z7297,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z35,Z3656,(R Z7562 u88 88),Z35⟩,⟨(R u15 Z763 15),Z4765,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1896 u38 38),(R (R Z5792 u38 38) u102 102),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2849 127),Z6778,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3860,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1044 u22 22),(R Z4922 u76 76),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2122,Z6038,Z2122,Z2122⟩,⟨(R u127 Z3062 127),(R Z6910 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4118 u76 76),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1326 90),Z5115,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u106 Z2380 106),Z6278,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3253 127),(R (R Z7174 u82 82) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4508 u124 124),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R (R Z5475 u38 38) u102 102),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6562,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3464,Z7354,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3697,Z7629,(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4811 u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2004,(R (R (R Z5814 u38 38) u102 102) u124 124),Z2004,Z2004⟩,⟨(R u116 Z2896 116),Z6806,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3885,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R Z4964 u76 76) u124 124),(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6107,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u127 Z3154 127),Z6985,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4174,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1366 u31 31),(R (R Z5161 u38 38) u102 102),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6358 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3272 63),(R (R Z7213 u82 82) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z691,(R (R Z4602 u38 38) u102 102),Z691,Z691⟩,⟨(R u32 (R Z1628 u31 31) 32),Z5507,(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨(R u116 Z2686 116),Z6647,(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3514,Z7432,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3758,Z7671,(R u65 Z127 65)⟩,⟨Z948,(R Z4865 u100 100),Z948,Z948⟩,⟨Z2037,Z5931,Z2037,Z2037⟩,⟨(R u113 Z2952 113),Z6831,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4014 u38 38) u102 102),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1177 u88 88),(R (R (R Z5021 u38 38) u76 76) u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2224 108),(R Z6174 u82 82),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3201,(R Z7054 u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u106 (R u90 Z495 90) 106),(R Z4332 u100 100),(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,⟨(R u32 Z1401 32),(R (R Z5238 u38 38) u102 102),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u49 Z2510 49),Z6410,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3328,(R Z7244 u82 82),Z3328,Z3328⟩⟩,⟨⟨Z718,Z4638,Z718,Z718⟩,⟨(R Z1736 u42 42),Z5647,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2732 113),Z6729,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3559,(R Z7506 u88 88),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,(R Z7535 u88 88),(R u65 Z22 65)⟩,⟨(R u79 Z748 79),(R (R (R Z4742 u38 38) u76 76) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1819,(R (R (R Z5756 u38 38) u100 100) u102 102),Z1819,Z1819⟩,⟨(R Z2800 u102 102),(R Z6754 u82 82),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R Z190 u100 100),Z3829,Z7778,(R Z190 u100 100)⟩,⟨Z984,Z4902,Z984,Z984⟩,⟨(R Z2104 u42 42),Z6003,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3018,Z6883,Z3018,Z3018⟩⟩,⟨⟨Z375,(R Z4074 u76 76),Z375,Z375⟩,⟨(R u90 Z1267 90),Z5061,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2347,(R Z6227 u82 82),Z2347,Z2347⟩,⟨(R u63 Z3233 63),Z7130,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z587 u44 44),Z4458,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1492,Z5440,Z1492,Z1492⟩,⟨(R u113 Z2538 113),Z6527,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3432,(R Z7309 u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3666,Z7576,(R u1 Z39 1)⟩,⟨(R u15 Z767 15),(R Z4774 u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1918 u102 102),(R (R Z5802 u38 38) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2859,Z6791,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z227 65),Z3866,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u86 Z1051 86),(R (R (R Z4928 u38 38) u76 76) u102 102),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6062,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R (R Z3092 u44 44) u52 52),(R Z6916 u82 82),(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨(R Z404 u88 88),Z4142,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u90 (R Z1335 u82 82) 90),Z5124,(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R u106 Z2387 106),Z6290,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3259 127),(R Z7181 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4566 u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u86 Z1535 86),(R (R (R Z5479 u38 38) u102 102) u124 124),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2594,Z6574,Z2594,Z2594⟩,⟨Z3489,Z7375,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3704,Z7636,(R u1 Z91 1)⟩,⟨(R (R Z889 u22 22) u26 26),Z4832,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2010,Z5827,Z2010,Z2010⟩,⟨(R Z2909 u88 88),Z6817,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u86 Z281 86),(R Z3976 u76 76),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R (R Z4982 u38 38) u76 76) u102 102),(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨(R u106 Z2182 106),Z6131,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3165 127),Z7023,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4184 u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1375,Z5187,Z1375,Z1375⟩,⟨(R Z2476 u44 44),(R Z6367 u88 88),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3293 127),(R Z7227 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z695,(R (R Z4610 u38 38) u102 102),Z695,Z695⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5596 u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R u116 (R Z2697 u100 100) 116) u124 124),Z6671,(R (R u116 (R Z2697 u100 100) 116) u124 124),(R (R u116 (R Z2697 u100 100) 116) u124 124)⟩,⟨Z3522,Z7470,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z139,Z3762,Z7690,Z139⟩,⟨Z952,(R (R Z4871 u38 38) u102 102),Z952,Z952⟩,⟨Z2047,Z5958,Z2047,Z2047⟩,⟨(R u113 Z2958 113),Z6840,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z334 79),Z4026,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u32 Z1187 32),(R (R (R Z5026 u38 38) u76 76) u102 102),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2295,(R Z6183 u82 82),Z2295,Z2295⟩,⟨Z3211,(R Z7083 u88 88),Z3211,Z3211⟩⟩,⟨⟨Z512,Z4348,Z512,Z512⟩,⟨(R u32 Z1413 32),Z5257,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u49 Z2515 49),Z6447,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3355,(R Z7251 u82 82),Z3355,Z3355⟩⟩,⟨⟨Z722,Z4680,Z722,Z722⟩,⟨Z1770,Z5651,Z1770,Z1770⟩,⟨(R u113 Z2743 113),(R Z6734 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3575,(R Z7512 u88 88),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3642,(R Z7545 u88 88),(R u65 Z26 65)⟩,⟨(R u79 Z752 79),(R Z4747 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R (R Z5760 u38 38) u100 100) u102 102),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u63 Z2824 63),(R Z6760 u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z194,Z3842,Z7829,Z194⟩,⟨(R Z995 u52 52),(R Z4908 u76 76),(R Z995 u52 52),(R Z995 u52 52)⟩,⟨Z2109,Z6015,Z2109,Z2109⟩,⟨(R u63 Z3025 63),Z6894,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z379,(R (R (R Z4087 u38 38) u76 76) u102 102),Z379,Z379⟩,⟨Z1280,Z5089,Z1280,Z1280⟩,⟨Z2358,Z6242,Z2358,Z2358⟩,⟨(R u63 Z3241 63),Z7150,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4468,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1496,Z5448,Z1496,Z1496⟩,⟨(R u49 Z2546 49),Z6538,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3451,(R Z7314 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3683,Z7590,(R u1 Z43 1)⟩,⟨(R u79 Z793 79),Z4783,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1923,(R (R Z5806 u38 38) u102 102),Z1923,Z1923⟩,⟨Z2875,(R Z6796 u88 88),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z238 65),Z3875,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u86 Z1058 86),(R Z4953 u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u106 Z2168 106),Z6086,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R (R Z3097 u44 44) u52 52),(R Z6952 u88 88),(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4154 u38 38) u102 102),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 (R Z1340 u82 82) 90),Z5135,(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨Z2401,Z6306,Z2401,Z2401⟩,⟨Z3264,(R (R Z7203 u82 82) u88 88),Z3264,Z3264⟩⟩,⟨⟨Z671,(R (R Z4582 u100 100) u124 124),Z671,Z671⟩,⟨(R u90 Z1545 90),(R Z5486 u124 124),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6598,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3496,(R Z7399 u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3735,Z7648,(R u1 Z102 1)⟩,⟨Z934,Z4837,Z934,Z934⟩,⟨Z2024,Z5861,Z2024,Z2024⟩,⟨(R u49 Z2920 49),Z6821,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u86 Z290 86),Z3990,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1135,(R (R Z4989 u76 76) u124 124),Z1135,Z1135⟩,⟨Z2204,Z6143,Z2204,Z2204⟩,⟨Z3182,Z7036,Z3182,Z3182⟩⟩,⟨⟨Z459,Z4202,Z459,Z459⟩,⟨Z1388,Z5191,Z1388,Z1388⟩,⟨(R u108 Z2491 108),(R Z6378 u88 88),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3318,(R Z7232 u82 82),Z3318,Z3318⟩⟩,⟨⟨Z706,(R (R (R Z4616 u38 38) u102 102) u124 124),Z706,Z706⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5615 u100 100) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2701 49),Z6713,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3542,(R Z7495 u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z159,Z3769,Z7696,Z159⟩,⟨Z966,(R (R Z4875 u38 38) u102 102),Z966,Z966⟩,⟨(R Z2051 u38 38),Z5966,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨Z2976,Z6847,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z343 79),Z4038,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u32 Z1199 32),(R Z5035 u76 76),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z2326,(R Z6195 u82 82),Z2326,Z2326⟩,⟨Z3217,(R Z7093 u88 88),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z530 15),(R Z4364 u124 124),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1447,(R (R Z5277 u38 38) u102 102),Z1447,Z1447⟩,⟨(R u113 Z2526 113),Z6458,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3375,(R Z7265 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z730 15),Z4706,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1786,(R (R Z5676 u38 38) u102 102),Z1786,Z1786⟩,⟨Z2753,Z6739,Z2753,Z2753⟩,⟨Z3595,(R Z7518 u88 88),Z3595,Z3595⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35149 ok35149)
