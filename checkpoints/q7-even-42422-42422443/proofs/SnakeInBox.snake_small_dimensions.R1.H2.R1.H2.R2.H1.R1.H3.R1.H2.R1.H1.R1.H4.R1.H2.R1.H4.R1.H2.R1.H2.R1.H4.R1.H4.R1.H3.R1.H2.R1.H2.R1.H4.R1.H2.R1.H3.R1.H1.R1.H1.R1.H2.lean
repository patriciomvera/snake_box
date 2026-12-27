import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s27337 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080971122617221136) (lf 57349) (lf 57349)) (node (lf 319523) (lf 1116976278794076184) (lf 319523) (lf 319523)) (node (lf 65426781003799) (lf 122606686879780) (lf 65426781003799) (lf 65426781003799)) (node (lf 66528305946681) (lf 1062942977796112426) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 11342520453) (lf 123156241842240) (lf 11342520453) (lf 11342520453)) (node (lf 7583834159) (lf 131952670539840) (lf 7583834159) (lf 7583834159)) (node (lf 843877) (lf 105015709204536) (lf 843877) (lf 843877)) (lf 17248952545)) (node (node (lf 5436088337) (lf 1008885487810871312) (lf 5436088337) (lf 5436088337)) (node (lf 32439015923739) (lf 116560447373366) (lf 32439015923739) (lf 32439015923739)) (node (lf 16175145189) (lf 74772696825864) (lf 16175145189) (lf 16175145189)) (lf 3309875)) (node (node (lf 84626873552489231146975240) (lf 1080943083728535568) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 14832722061) (lf 1117015867118256224) (lf 14832722061) (lf 14832722061)) (node (lf 7584161873) (lf 93463857414180) (lf 7584161873) (lf 7584161873)) (lf 3473761))) (node (node (node (lf 1335431) (lf 1116976278525206552) (lf 1335431) (lf 1335431)) (node (lf 100617059377319) (lf 1116992771199516700) (lf 100617059377319) (lf 100617059377319)) (node (lf 1549304248486510616) (lf 6375997476) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 1153058410180968632) (lf 101160439021624) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 13624254603) (lf 119860995842138) (lf 13624254603) (lf 13624254603)) (node (lf 16443187379) (lf 1080981569588297814) (lf 16443187379) (lf 16443187379)) (node (lf 1892515) (lf 6376063044) (lf 1892515) (lf 1892515)) (lf 3178765)) (node (node (lf 10403094675) (lf 783705503892357136) (lf 10403094675) (lf 10403094675)) (node (lf 581699) (lf 1008919572671742016) (lf 581699) (lf 581699)) (node (lf 16040960235) (lf 1062926485121433612) (lf 16040960235) (lf 16040960235)) (lf 3506497)) (node (node (lf 3959644179) (lf 1008898685709058072) (lf 3959644179) (lf 3959644179)) (node (lf 131405532684431) (lf 1080987064193646688) (lf 131405532684431) (lf 131405532684431)) (node (lf 8255332403) (lf 101160438923300) (lf 8255332403) (lf 8255332403)) (lf 3260781))) (node (node (node (lf 9463472261) (lf 14228455459) (lf 9463472261) (lf 9463472261)) (node (lf 101166412513416) (lf 1080983764853276700) (lf 101166412513416) (lf 101166412513416)) (node (lf 9224371956933029675162) (lf 134153237332004) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056863) (lf 108857557303364) (lf 1056863) (lf 1056863))) (node (node (lf 1155211) (lf 1008926174237950042) (lf 1155211) (lf 1155211)) (node (lf 65424633258023) (lf 116559910010926) (lf 65424633258023) (lf 65424633258023)) (node (lf 7852564517) (lf 122608834707526) (lf 7852564517) (lf 7852564517)) (lf 3375389)) (node (node (lf 117108257235091) (lf 116557896695824) (lf 117108257235091) (lf 117108257235091)) (node (lf 12027664488512300269574) (lf 1117015860944044096) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1639378441600868452) (lf 1098955282677628940) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3293515)) (node (node (lf 86441664369572614215221262) (lf 8855256894083166552088) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12470512453668770955282) (lf 105012487815176) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 1675407238955417700) (lf 108857557303332) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 3539321))) (node (node (node (lf 13355901063) (lf 1080959575597277230) (lf 13355901063) (lf 13355901063)) (node (lf 1941645) (lf 116560447733814) (lf 1941645) (lf 1941645)) (node (lf 778327) (lf 105014769516586) (lf 778327) (lf 778327)) (node (lf 1958079) (lf 1062977062656868420) (lf 1958079) (lf 1958079))) (node (node (lf 11745222791) (lf 6715299469142098378768) (lf 11745222791) (lf 11745222791)) (node (lf 66524816023607) (lf 1080959576402952238) (lf 66524816023607) (lf 66524816023607)) (node (lf 16040911047) (lf 666607514057605128) (lf 16040911047) (lf 16040911047)) (lf 3326245)) (node (node (lf 14429659287) (lf 963886878154211344) (lf 14429659287) (lf 14429659287)) (node (lf 1663051) (lf 9150566958536455831630) (lf 1663051) (lf 1663051)) (node (lf 16175194319) (lf 828743699860488212) (lf 16175194319) (lf 16175194319)) (lf 3424599)) (node (node (lf 1318945) (lf 9150512885654113337368) (lf 1318945) (lf 1318945)) (node (lf 134705007206611) (lf 105013292859412) (lf 134705007206611) (lf 134705007206611)) (node (lf 7986798647) (lf 1099005860212703268) (lf 7986798647) (lf 7986798647)) (lf 107213659176976)))) (node (node (node (node (lf 548869) (lf 107212584484888) (lf 548869) (lf 548869)) (node (lf 1400995) (lf 113260972589084) (lf 1400995) (lf 1400995)) (node (lf 135804116164807) (lf 122607492284452) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445950812216) (lf 828760192534904882) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 6198790635083801870468) (lf 136350381572160) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 167133283991568) (lf 963883581229940814) (lf 167133283991568) (lf 167133283991568)) (node (lf 876647) (lf 108864469516356) (lf 876647) (lf 876647)) (lf 3219847)) (node (node (lf 720655664502898824) (lf 819747500822282256) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11585104751532957843482) (lf 1080963974449463350) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16712081641) (lf 74772696924168) (lf 16712081641) (lf 16712081641)) (lf 3506487)) (node (node (lf 101715094462601) (lf 83567178907672) (lf 101715094462601) (lf 101715094462601)) (node (lf 14765605004) (lf 136353669939320) (lf 14765605004) (lf 14765605004)) (node (lf 1153054011731837160) (lf 828760191729549348) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3162467))) (node (node (node (lf 1597587) (lf 117660831105052) (lf 1597587) (lf 1597587)) (node (lf 127005875314855) (lf 131948912050204) (lf 127005875314855) (lf 127005875314855)) (node (lf 67626206978131) (lf 5906096164) (lf 67626206978131) (lf 67626206978131)) (node (lf 8255135803) (lf 1062950674377506872) (lf 8255135803) (lf 8255135803))) (node (node (lf 13624369291) (lf 131955623747696) (lf 13624369291) (lf 13624369291)) (node (lf 1515669) (lf 1080987067146436704) (lf 1515669) (lf 1515669)) (node (lf 1990851) (lf 122610311200836) (lf 1990851) (lf 1990851)) (lf 3326221)) (node (node (lf 12013756563) (lf 7895990169053459496976) (lf 12013756563) (lf 12013756563)) (node (lf 1663171) (lf 119860995244096) (lf 1663171) (lf 1663171)) (node (lf 16040943819) (lf 828739301813977100) (lf 16040943819) (lf 16040943819)) (lf 3195205)) (node (node (lf 119857170497674) (lf 6715398552731947221016) (lf 119857170497674) (lf 119857170497674)) (node (lf 1071978770998018190) (lf 14965833791) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16443662547) (lf 1044936275599491108) (lf 16443662547) (lf 16443662547)) (lf 3457393))) (node (node (node (lf 1105927) (lf 123158389915744) (lf 1105927) (lf 1105927)) (node (lf 127555698237576) (lf 819750800967778350) (lf 127555698237576) (lf 127555698237576)) (node (lf 68725987057755) (lf 1004403883113906214) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105595) (lf 115454224498756) (lf 2105595) (lf 2105595))) (node (node (lf 1171471) (lf 1117012567442522202) (lf 1171471) (lf 1171471)) (node (lf 93696104730988573316399126) (lf 1080959575597252654) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16443613413) (lf 1099000917913403462) (lf 16443613413) (lf 16443613413)) (lf 3490077)) (node (node (lf 14295441557) (lf 116557896744976) (lf 14295441557) (lf 14295441557)) (node (lf 15503843527) (lf 963886882314960974) (lf 15503843527) (lf 15503843527)) (node (lf 16175177957) (lf 801722100888141844) (lf 16175177957) (lf 16175177957)) (lf 3178833)) (node (node (lf 1564833) (lf 1116976278525132824) (lf 1564833) (lf 1564833)) (node (lf 133605361361107) (lf 105012487913480) (lf 133605361361107) (lf 133605361361107)) (node (lf 16443662549) (lf 115454224498724) (lf 16443662549) (lf 16443662549)) (lf 3391869))) (node (node (node (lf 9739988966106397196292) (lf 107214598045750) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3154468879) (lf 100066833432630) (lf 3154468879) (lf 3154468879)) (node (lf 1827031) (lf 105015306387506) (lf 1827031) (lf 1827031)) (node (lf 8658067577) (lf 120952453791824) (lf 8658067577) (lf 8658067577))) (node (node (lf 1187857) (lf 954846693550129168) (lf 1187857) (lf 1187857)) (node (lf 1405189058732695576) (lf 927841584031465526) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 15503777959) (lf 74772159692808) (lf 15503777959) (lf 15503777959)) (lf 3309863)) (node (node (lf 14429642887) (lf 1117009265485086736) (lf 14429642887) (lf 14429642887)) (node (lf 12175328519691862294538) (lf 9150666037728258162766) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040911055) (lf 1044916484390289428) (lf 16040911055) (lf 16040911055)) (lf 3277145)) (node (node (lf 6509830173) (lf 1117009266021957656) (lf 6509830173) (lf 6509830173)) (node (lf 134155184283858) (lf 860288693830090772) (lf 134155184283858) (lf 134155184283858)) (node (lf 16712130775) (lf 91264834371622) (lf 16712130775) (lf 16712130775)) (lf 878301992559493136)))) (node (node (node (node (lf 77978150488493595035746308) (lf 927848735823216664) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1315106069256880132) (lf 131952670539804) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1108007568553951382) (lf 12818350116) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303956283625) (lf 945853783786160178) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 2885787659) (lf 963883580894396494) (lf 2885787659) (lf 2885787659)) (node (lf 11289920815357025861650) (lf 1117005968560816206) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1892581) (lf 122609103093828) (lf 1892581) (lf 1892581)) (lf 3318163)) (node (node (lf 87970662154376) (lf 116559508013072) (lf 87970662154376) (lf 87970662154376)) (node (lf 516151) (lf 131948912050234) (lf 516151) (lf 516151)) (node (lf 9150666052579048063144) (lf 666609715228344332) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3391803)) (node (node (lf 6789122479188201341064) (lf 1116976278524887064) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1695823) (lf 8855446079352376918102) (lf 1695823) (lf 1695823)) (node (lf 140753663541480) (lf 945853783786012708) (lf 140753663541480) (lf 140753663541480)) (lf 3211625))) (node (node (node (lf 2483101701) (lf 95668786282531) (lf 2483101701) (lf 2483101701)) (node (lf 8486322024707362447522) (lf 1080977167783411740) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 104576584825608357357961242) (lf 120959097602084) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732084845) (lf 1044936275599687736) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 15944059559947) (lf 981902377450422358) (lf 15944059559947) (lf 15944059559947)) (node (lf 134152768077972) (lf 131952670638192) (lf 134152768077972) (lf 134152768077972)) (node (lf 7315726437) (lf 127558314950724) (lf 7315726437) (lf 7315726437)) (lf 3195157)) (node (node (lf 1220629) (lf 9150368766067990708240) (lf 1220629) (lf 1220629)) (node (lf 1459221259480481796) (lf 14228095040) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15772246187) (lf 76971183210508) (lf 15772246187) (lf 15772246187)) (lf 3342661)) (node (node (lf 10478164982626875818004) (lf 8855220865286147522584) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 62127843434513) (lf 860268901815189512) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846315731) (lf 5369266212) (lf 16846315731) (lf 16846315731)) (lf 3277173))) (node (node (node (lf 4765048839) (lf 136352529449080) (lf 4765048839) (lf 4765048839)) (node (lf 10994736881380117200906) (lf 116559910862894) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 123709890978005) (lf 1004413778718703654) (lf 123709890978005) (lf 123709890978005)) (node (lf 2105535) (lf 129749620490308) (lf 2105535) (lf 2105535))) (node (node (lf 3154239499) (lf 1117015865977405536) (lf 3154239499) (lf 3154239499)) (node (lf 135801968418983) (lf 1080980470479323182) (lf 135801968418983) (lf 135801968418983)) (node (lf 7047274535) (lf 1098993770618060882) (lf 7047274535) (lf 7047274535)) (lf 3440927)) (node (node (lf 1677910035) (lf 1116971880478670864) (lf 1677910035) (lf 1677910035)) (node (lf 127008023109831) (lf 1117009269645836366) (lf 127008023109831) (lf 127008023109831)) (node (lf 1957999) (lf 81369766330388) (lf 1957999) (lf 1957999)) (lf 3342673)) (node (node (lf 1564827) (lf 1008889885857677336) (lf 1564827) (lf 1564827)) (node (lf 120410953375891) (lf 122604942032908) (lf 120410953375891) (lf 120410953375891)) (node (lf 16443547861) (lf 129749620490276) (lf 16443547861) (lf 16443547861)) (lf 3383707))) (node (node (node (lf 1188963496839159812) (lf 1080971125167358006) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 96218744414351) (lf 119858042454074) (lf 96218744414351) (lf 96218744414351)) (node (lf 70925010280529) (lf 122607492595762) (lf 70925010280529) (lf 70925010280529)) (node (lf 8658034801) (lf 1098999263142838352) (lf 8658034801) (lf 8658034801))) (node (node (lf 1140973577) (lf 8855121781696298680336) (lf 1140973577) (lf 1140973577)) (node (lf 101717107875993) (lf 1116992771199598646) (lf 101717107875993) (lf 101717107875993)) (node (lf 1621357445551800420) (lf 8117333079141820743688) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3309867)) (node (node (lf 48929945346069) (lf 8855401004873196158992) (lf 48929945346069) (lf 48929945346069)) (node (lf 15772377291) (lf 1008923978503028822) (lf 15772377291) (lf 15772377291)) (node (lf 1974385) (lf 8707908119275567382548) (lf 1974385) (lf 1974385)) (lf 3391835)) (node (node (lf 4362346513) (lf 8855419023669752184856) (lf 4362346513) (lf 4362346513)) (node (lf 1098999269653364884) (lf 891817739512496148) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577781975) (lf 1098969576328691750) (lf 16577781975) (lf 16577781975)) (lf 927831143100301328)))) (node (node (node (node (lf 1335429) (lf 1008913529116033048) (lf 1335429) (lf 1335429)) (node (lf 10846928735012479320070) (lf 1116988373152940060) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 53332287348761) (lf 122608834625572) (lf 53332287348761) (lf 53332287348761)) (node (lf 9445854497302812360888) (lf 9002902918560800620594) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5033517067) (lf 1080977171206242382) (lf 5033517067) (lf 5033517067)) (node (lf 133602945163411) (lf 131955623788656) (lf 133602945163411) (lf 133602945163411)) (node (lf 1876131) (lf 14965932100) (lf 1876131) (lf 1876131)) (lf 3211529)) (node (node (lf 3422724115) (lf 1080956279210246160) (lf 3422724115) (lf 3422724115)) (node (lf 4362543137) (lf 1117024657037197370) (lf 4362543137) (lf 4362543137)) (node (lf 7315742795) (lf 76970377641996) (lf 7315742795) (lf 7315742795)) (lf 3350935)) (node (node (lf 828750302635278472) (lf 92369177804824) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 100949364644900102929465358) (lf 8855446081551400173658) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8255348851) (lf 1098976173398310948) (lf 8255348851) (lf 8255348851)) (lf 3342697))) (node (node (node (lf 4630618117) (lf 11274813475) (lf 4630618117) (lf 4630618117)) (node (lf 101716168335497) (lf 131955623329820) (lf 101716168335497) (lf 101716168335497)) (node (lf 121510733439131) (lf 127558314950692) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672658419804) (lf 8560280143281303289912) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1206980094170578948) (lf 1080981569252753494) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 65424767508531) (lf 9150404811357684154414) (lf 65424767508531) (lf 65424767508531)) (node (lf 7852630117) (lf 134153237332036) (lf 7852630117) (lf 7852630117)) (lf 3326229)) (node (node (lf 1243006692703223812) (lf 8264961079325340647440) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 56630687948871) (lf 1117010363385823296) (lf 56630687948871) (lf 56630687948871)) (node (lf 68727060930661) (lf 1098955282677530636) (lf 68727060930661) (lf 68727060930661)) (lf 3342663)) (node (node (lf 778273) (lf 7600878297068635340824) (lf 778273) (lf 778273)) (node (lf 1513271052884099088) (lf 860285394489851912) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 2007157) (lf 127550328700964) (lf 2007157) (lf 2007157)) (lf 3408249))) (node (node (node (lf 13355786375) (lf 107214061174830) (lf 13355786375) (lf 13355786375)) (node (lf 1053937981793255562) (lf 1116988376374771758) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 123160135155924) (lf 1044957720237375526) (lf 123160135155924) (lf 123160135155924)) (node (lf 2023663) (lf 127550328864836) (lf 2023663) (lf 2023663))) (node (node (lf 11745239183) (lf 136352529088632) (lf 11745239183) (lf 11745239183)) (node (lf 9076653869361651826838) (lf 8855419035764380090414) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16040927463) (lf 6789032397843495747592) (lf 16040927463) (lf 16040927463)) (lf 3195173)) (node (node (lf 5838921751) (lf 8043708236831480463376) (lf 5838921751) (lf 5838921751)) (node (lf 1622152) (lf 9150548944137946316878) (lf 1622152) (lf 1622152)) (node (lf 7449927727) (lf 765693305882492948) (lf 7449927727) (lf 7449927727)) (lf 3293523)) (node (node (lf 1826967) (lf 954876380901392408) (lf 1826967) (lf 1826967)) (node (lf 8043744303020015894674) (lf 105012756250636) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147495) (lf 129749620555812) (lf 8121147495) (lf 8121147495)) (lf 878285499884830736))) (node (node (node (lf 11342520455) (lf 113262784528448) (lf 11342520455) (lf 11342520455)) (node (lf 1071961176664260750) (lf 14228455488) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 140752589668572) (lf 1004413779926663224) (lf 140752589668572) (lf 140752589668572)) (lf 8657969217)) (node (node (lf 2214731789) (lf 783705503086903312) (lf 2214731789) (lf 2214731789)) (node (lf 16711622825) (lf 981901279213862966) (lf 16711622825) (lf 16711622825)) (node (lf 16175145191) (lf 828737104132898824) (lf 16175145191) (lf 16175145191)) (lf 3326257)) (node (node (lf 48929945329673) (lf 8855446040869469945872) (lf 48929945329673) (lf 48929945329673)) (node (lf 129206509461643) (lf 1080983771564343386) (lf 129206509461643) (lf 129206509461643)) (node (lf 70926084186217) (lf 91265370996772) (lf 70926084186217) (lf 70926084186217)) (lf 3318163)) (node (node (lf 15100813465) (lf 9150593950447406153752) (lf 15100813465) (lf 15100813465)) (node (lf 65426915254355) (lf 1004418175557320724) (lf 65426915254355) (lf 65426915254355)) (node (lf 66528440393817) (lf 909820588183814186) (lf 66528440393817) (lf 66528440393817)) (lf 981891930814890000))))) (node (node (node (node (node (lf 90117) (lf 1116999919636250640) (lf 90117) (lf 90117)) (node (lf 352291) (lf 95668786282524) (lf 352291) (lf 352291)) (node (lf 103367511432038939215151126) (lf 105014769303588) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 70926621024313) (lf 909820589123387434) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 10268844169) (lf 123158389325888) (lf 10268844169) (lf 10268844169)) (node (lf 7583686673) (lf 136350717116480) (lf 7583686673) (lf 7583686673)) (node (lf 876645) (lf 122607895248952) (lf 876645) (lf 876645)) (lf 141303889133792)) (node (node (lf 82209907356971112272592904) (lf 1080943082922541072) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 67623924949035) (lf 8855446061760190873654) (lf 67623924949035) (lf 67623924949035)) (node (lf 16712016101) (lf 990866690986770440) (lf 16712016101) (lf 16712016101)) (lf 3326259)) (node (node (lf 84628054252200188107210772) (lf 1116971880747565072) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 15906463885) (lf 123159530405984) (lf 15906463885) (lf 15906463885)) (node (lf 111225898279995991999184976) (lf 93464394285092) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3490145))) (node (node (node (lf 1597575) (lf 1116999920173121560) (lf 1597575) (lf 1597575)) (node (lf 96218610196615) (lf 113254932676636) (lf 96218610196615) (lf 96218610196615)) (node (lf 1549304248956297240) (lf 14965932068) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 8389615731) (lf 101160975892536) (lf 8389615731) (lf 8389615731))) (node (node (lf 11476787339) (lf 123159530725472) (lf 11476787339) (lf 11476787339)) (node (lf 1466517) (lf 1117010366607327318) (lf 1466517) (lf 1466517)) (node (lf 1990891) (lf 14965997636) (lf 1990891) (lf 1990891)) (lf 3244301)) (node (node (lf 12013707411) (lf 783705504295010320) (lf 12013707411) (lf 12013707411)) (node (lf 614467) (lf 1080977167783411776) (lf 614467) (lf 614467)) (node (lf 16846266603) (lf 1098955282677268492) (lf 16846266603) (lf 16846266603)) (lf 3522881)) (node (node (lf 6107389979) (lf 1080956279747117080) (lf 6107389979) (lf 6107389979)) (node (lf 1071978770998051014) (lf 1117024657305698416) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7718199347) (lf 945857082320945188) (lf 7718199347) (lf 7718199347)) (lf 3309933))) (node (node (node (lf 10000343173) (lf 14228455491) (lf 10000343173) (lf 10000343173)) (node (lf 127555698237606) (lf 1080987063388209180) (lf 127555698237606) (lf 127555698237606)) (node (lf 9224371956933029609626) (lf 134148203995172) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007735) (lf 111056043720772) (lf 1007735) (lf 1007735))) (node (node (lf 9731940485) (lf 1008926176385433690) (lf 9731940485) (lf 9731940485)) (node (lf 65424633258007) (lf 963865983540789294) (lf 65424633258007) (lf 65424633258007)) (node (lf 6778560549) (lf 1004418178912763974) (lf 6778560549) (lf 6778560549)) (lf 3391773)) (node (node (lf 14295408787) (lf 1080943082922786832) (lf 14295408787) (lf 14295408787)) (node (lf 12027736546106338197510) (lf 1117024657037197376) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175177963) (lf 1044912086343942156) (lf 16175177963) (lf 16175177963)) (lf 3408207)) (node (node (lf 1319067) (lf 9150404799263056248856) (lf 1319067) (lf 1319067)) (node (lf 120410953392339) (lf 122604673859592) (lf 120410953392339) (lf 120410953392339)) (node (lf 1675407239156768868) (lf 111056043720740) (lf 1675407239156768868) (lf 1675407239156768868)) (lf 3187075))) (node (node (node (lf 13356032135) (lf 1080971124630487086) (lf 13356032135) (lf 13356032135)) (node (lf 15839084684) (lf 1008906383364194358) (lf 15839084684) (lf 15839084684)) (node (lf 778319) (lf 122606955561002) (lf 778319) (lf 778319)) (node (lf 1827007) (lf 1099005860212703300) (lf 1827007) (lf 1827007))) (node (node (lf 13892706439) (lf 684626312090026000) (lf 13892706439) (lf 13892706439)) (node (lf 66524279136281) (lf 1116988373421981742) (lf 66524279136281) (lf 66524279136281)) (node (lf 16040911015) (lf 666607516205088776) (lf 16040911015) (lf 16040911015)) (lf 3162407)) (node (node (lf 12282159251) (lf 981901276663726096) (lf 12282159251) (lf 12282159251)) (node (lf 58829979639883) (lf 8855446074954330406990) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194287) (lf 8707691946493453205524) (lf 16175194287) (lf 16175194287)) (lf 3490135)) (node (node (lf 2214830105) (lf 963886878691082264) (lf 2214830105) (lf 2214830105)) (node (lf 121510330785941) (lf 122605478903828) (lf 121510330785941) (lf 121510330785941)) (node (lf 7986667575) (lf 1099008059235991588) (lf 7986667575) (lf 7986667575)) (lf 783715955024183312)))) (node (node (node (node (lf 90119) (lf 878301993096364056) (lf 90119) (lf 90119)) (node (lf 1466531) (lf 14228455452) (lf 1466531) (lf 1466531)) (node (lf 118211661586583) (lf 101159298072612) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955258445145505848) (lf 7305739413381651562546) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1138699) (lf 136352529055808) (lf 1138699) (lf 1138699)) (node (lf 167133284139024) (lf 981897979739455566) (lf 167133284139024) (lf 167133284139024)) (node (lf 942183) (lf 122608834625604) (lf 942183) (lf 942183)) (lf 3260675)) (node (node (lf 79724123619464) (lf 92368640884752) (lf 79724123619464) (lf 79724123619464)) (node (lf 1564735) (lf 1116992771468492854) (lf 1564735) (lf 1564735)) (node (lf 136905372803241) (lf 990866690986868744) (lf 136905372803241) (lf 136905372803241)) (lf 3211577)) (node (node (lf 88520954912905) (lf 981868287690506264) (lf 88520954912905) (lf 88520954912905)) (node (lf 15839346828) (lf 8265123247394833252438) (lf 15839346828) (lf 15839346828)) (node (lf 1153054011731837160) (lf 97861098684452) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3309923))) (node (node (node (lf 7158066364012550996100) (lf 123158389325852) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100617059360903) (lf 136347495432220) (lf 100617059360903) (lf 100617059360903)) (node (lf 67626206978123) (lf 12818513956) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846315739) (lf 1098979471933341752) (lf 16846315739) (lf 16846315739))) (node (node (lf 13624500363) (lf 131955624009840) (lf 13624500363) (lf 13624500363)) (node (lf 2007225) (lf 1117015864165466208) (lf 2007225) (lf 2007225)) (node (lf 1990819) (lf 127550328700991) (lf 1990819) (lf 1990819)) (lf 3457297)) (node (node (lf 14161240211) (lf 8043564121643404345360) (lf 14161240211) (lf 14161240211)) (node (lf 1728707) (lf 123159530176576) (lf 1728707) (lf 1728707)) (node (lf 16040943787) (lf 828739302619283468) (lf 16040943787) (lf 16040943787)) (lf 3227973)) (node (node (lf 15944730714125) (lf 783709902341521432) (lf 15944730714125) (lf 15944730714125)) (node (lf 8781650092016033906830) (lf 12818571332) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662515) (lf 1062950674377408548) (lf 16443662515) (lf 16443662515)) (lf 3482023))) (node (node (node (lf 2617319431) (lf 131952670539811) (lf 2617319431) (lf 2617319431)) (node (lf 1400875) (lf 95668786380846) (lf 1400875) (lf 1400875)) (node (lf 53332555816989) (lf 105014501081126) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105591) (lf 5906235460) (lf 2105591) (lf 2105591))) (node (node (lf 1140973575) (lf 1080987066810892384) (lf 1140973575) (lf 1140973575)) (node (lf 101717107957927) (lf 1116988373153087534) (lf 101717107957927) (lf 101717107957927)) (node (lf 134156258181349) (lf 1099000918181838922) (lf 134156258181349) (lf 134156258181349)) (lf 3522845)) (node (node (lf 14295408773) (lf 963849490866372624) (lf 14295408773) (lf 14295408773)) (node (lf 13893165191) (lf 981901280824475726) (lf 13893165191) (lf 13893165191)) (node (lf 16175177957) (lf 828743699055018004) (lf 16175177957) (lf 16175177957)) (lf 3211601)) (node (node (lf 1826977) (lf 927825091357048856) (lf 1826977) (lf 1826977)) (node (lf 120410819158163) (lf 1004418174752014344) (lf 120410819158163) (lf 120410819158163)) (node (lf 136905641205973) (lf 5906235428) (lf 136905641205973) (lf 136905641205973)) (lf 3416479))) (node (node (node (lf 1188959098322862084) (lf 116561320263734) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 7449468971) (lf 11274813498) (lf 7449468971) (lf 7449468971)) (node (lf 1827023) (lf 122607492431922) (lf 1827023) (lf 1827023)) (node (lf 8658067569) (lf 127550328864848) (lf 8658067569) (lf 8658067569))) (node (node (lf 9346855575561) (lf 7895891089861657165840) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416639145) (lf 116560446881846) (lf 12416639145) (lf 12416639145)) (node (lf 1908841) (lf 74772696563720) (lf 1908841) (lf 1908841)) (lf 3326247)) (node (node (lf 14429905047) (lf 116557897236496) (lf 14429905047) (lf 14429905047)) (node (lf 14698537163) (lf 1080977168588996686) (lf 14698537163) (lf 14698537163)) (node (lf 16040911023) (lf 1062930883168206868) (lf 16040911023) (lf 16040911023)) (lf 3293529)) (node (node (lf 2214797329) (lf 8265105198911463276568) (lf 2214797329) (lf 2214797329)) (node (lf 120960574963860) (lf 1004403881905946644) (lf 120960574963860) (lf 120960574963860)) (node (lf 16712130743) (lf 91265371242534) (lf 16712130743) (lf 16712130743)) (lf 89619861815312)))) (node (node (node (node (lf 1106053) (lf 116561320017944) (lf 1106053) (lf 1106053)) (node (lf 1315106069256880132) (lf 136350717116444) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1108007568553853078) (lf 6375899172) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905641238713) (lf 97862441009202) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5033271307) (lf 963883583041880142) (lf 5033271307) (lf 5033271307)) (node (lf 12282388627) (lf 113260972965966) (lf 12282388627) (lf 12282388627)) (node (lf 1925349) (lf 5369266239) (lf 1925349) (lf 1925349)) (lf 3326211)) (node (node (lf 1204243) (lf 963862688898400272) (lf 1204243) (lf 1204243)) (node (lf 516143) (lf 136347495432250) (lf 516143) (lf 516143)) (node (lf 1925227) (lf 666609716033650700) (lf 1925227) (lf 1925227)) (lf 3440955)) (node (node (lf 720660063086346376) (lf 83571205439512) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 44535523139655) (lf 9150593984532266614870) (lf 44535523139655) (lf 44535523139655)) (node (lf 140753663525096) (lf 97862440861732) (lf 140753663525096) (lf 140753663525096)) (lf 3228009))) (node (node (node (lf 4630585349) (lf 95668787241006) (lf 4630585349) (lf 4630585349)) (node (lf 8486285992611741450374) (lf 1117005965339246620) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 104576584825608357357895706) (lf 122610311200804) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727732084829) (lf 1062950674377605176) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 9887580933094851559428) (lf 981902379597906006) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1499191) (lf 136350717149304) (lf 1499191) (lf 1499191)) (node (lf 7852597349) (lf 129755190755396) (lf 7852597349) (lf 7852597349)) (lf 3227925)) (node (node (lf 15944596496403) (lf 783705508321542160) (lf 15944596496403) (lf 15944596496403)) (node (lf 1459221259480481796) (lf 981902372551442496) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 9224444023324234301610) (lf 76971720081420) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3162439)) (node (node (lf 10478164982626875817996) (lf 9150368770466037219352) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 62128917192721) (lf 105012487553032) (lf 62128917192721) (lf 62128917192721)) (node (lf 16846315699) (lf 115454224400420) (lf 16846315699) (lf 16846315699)) (lf 3309941))) (node (node (node (lf 9597689991) (lf 95661806960675) (lf 9597689991) (lf 9597689991)) (node (lf 11745452171) (lf 963865989043896366) (lf 11745452171) (lf 11745452171)) (node (lf 15101305051) (lf 122606687223846) (lf 15101305051) (lf 15101305051)) (node (lf 2056439) (lf 134148203872324) (lf 2056439) (lf 2056439))) (node (node (lf 5301985295) (lf 123158389555296) (lf 5301985295) (lf 5301985295)) (node (lf 7010591510958326464662) (lf 8265105211006091182126) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7449927751) (lf 134155384815704) (lf 7449927751) (lf 7449927751)) (lf 3490079)) (node (node (lf 1677910023) (lf 79173159223312) (lf 1677910023) (lf 1677910023)) (node (lf 8486466157489704943750) (lf 8043744299713359953998) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211047) (lf 1044916484390027284) (lf 7584211047) (lf 7584211047)) (lf 3162451)) (node (node (lf 1826971) (lf 1080947480969347096) (lf 1826971) (lf 1826971)) (node (lf 133605092909203) (lf 1004393985764278284) (lf 133605092909203) (lf 133605092909203)) (node (lf 1117027414004498644) (lf 134148203872292) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 3408255))) (node (node (node (lf 9731907719) (lf 1116999922186387510) (lf 9731907719) (lf 9731907719)) (node (lf 131403384971431) (lf 131952670539834) (lf 131403384971431) (lf 131403384971431)) (node (lf 106390194929471084095537184) (lf 105015709040696) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658034785) (lf 1099008059235991632) (lf 8658034785) (lf 8658034785))) (node (node (lf 5435957263) (lf 9150269686876188377104) (lf 5435957263) (lf 5435957263)) (node (lf 136901614297257) (lf 100063880151094) (lf 136901614297257) (lf 136901614297257)) (node (lf 1621361843598311524) (lf 801715505026449416) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3326251)) (node (node (lf 31337759301641) (lf 9150548910053085855760) (lf 31337759301641) (lf 31337759301641)) (node (lf 14698504331) (lf 1080981572541087830) (lf 14698504331) (lf 14698504331)) (node (lf 62129856946281) (lf 828753594659684388) (lf 62129856946281) (lf 62129856946281)) (lf 3440987)) (node (node (lf 6509830161) (lf 9150566928849641881624) (lf 6509830161) (lf 6509830161)) (node (lf 134155184283796) (lf 1004411578487455764) (lf 134155184283796) (lf 134155184283796)) (node (lf 16577781943) (lf 91265371340838) (lf 16577781943) (lf 16577781943)) (lf 927848735286345744)))) (node (node (node (node (lf 1597573) (lf 1080953530968047640) (lf 1597573) (lf 1597573)) (node (lf 10847144912193109418018) (lf 100059853537308) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 66526426882073) (lf 111063492804644) (lf 66526426882073) (lf 66526426882073)) (node (lf 1153058410315284664) (lf 990889780731052082) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 9597722763) (lf 1080977173353726030) (lf 9597722763) (lf 9597722763)) (node (lf 1089971177395601554) (lf 136353670299768) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1925351) (lf 115461539381316) (lf 1925351) (lf 1925351)) (lf 3260681)) (node (node (lf 5570207763) (lf 1116985076229275664) (lf 5570207763) (lf 5570207763)) (node (lf 8657575993) (lf 116562057609280) (lf 8657575993) (lf 8657575993)) (node (lf 7315742763) (lf 76971182948364) (lf 7315742763) (lf 7315742763)) (lf 3375425)) (node (node (lf 828750302635262088) (lf 927833892416241688) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 100949364644900102929432590) (lf 9150593986731289870426) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7852679251) (lf 101159633616932) (lf 7852679251) (lf 7852679251)) (lf 3178861))) (node (node (node (lf 2483200005) (lf 11275624512) (lf 2483200005) (lf 2483200005)) (node (lf 128105521160359) (lf 136353669906460) (lf 128105521160359) (lf 128105521160359)) (node (lf 121510733373595) (lf 129755190755364) (lf 121510733373595) (lf 121510733373595)) (node (lf 14020102025499227619436) (lf 9003002001051137835064) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1206980094371930116) (lf 1080981571400237142) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 31339772698647) (lf 95661807058990) (lf 31339772698647) (lf 31339772698647)) (node (lf 7315693637) (lf 134148203995204) (lf 7315693637) (lf 7315693637)) (lf 3375385)) (node (node (lf 1243008891726479364) (lf 8855256889685120040976) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 47834057990151) (lf 1008926169741606976) (lf 47834057990151) (lf 47834057990151)) (node (lf 1639371844329750628) (lf 76971720179724) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3162443)) (node (node (lf 221199) (lf 954863186761662488) (lf 221199) (lf 221199)) (node (lf 1513271053890756624) (lf 1004400582565707784) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 68727597867109) (lf 129749620391972) (lf 68727597867109) (lf 68727597867109)) (lf 3424633))) (node (node (node (lf 11208351879) (lf 1008913530592428078) (lf 11208351879) (lf 11208351879)) (node (lf 1400973) (lf 95668786921518) (lf 1400973) (lf 1400973)) (node (lf 1826911) (lf 1062972118746890278) (lf 1826911) (lf 1826911)) (node (lf 2023647) (lf 129749620555844) (lf 2023647) (lf 2023647))) (node (node (lf 13892722831) (lf 684626310076760080) (lf 13892722831) (lf 13892722831)) (node (lf 9076653868811560468630) (lf 8855446057362144362542) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16577798375) (lf 630578719186059272) (lf 16577798375) (lf 16577798375)) (lf 3227941)) (node (node (lf 10268893331) (lf 8855364976076177129488) (lf 10268893331) (lf 10268893331)) (node (lf 15570878600) (lf 963883578277150798) (lf 15570878600) (lf 15570878600)) (node (lf 7449731119) (lf 8560054943508725055508) (lf 7449731119) (lf 7449731119)) (lf 3342675)) (node (node (lf 1564815) (lf 7896134288639582126104) (lf 1564815) (lf 1564815)) (node (lf 8929188018558074372242) (lf 76972189843468) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121147479) (lf 134148203937828) (lf 8121147479) (lf 8121147479)) (lf 89619861569552))) (node (node (node (lf 9731907717) (lf 14228676672) (lf 9731907717) (lf 9731907717)) (node (lf 1071961176664227982) (lf 117659019165760) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 123709958095008) (lf 105015709139000) (lf 123709958095008) (lf 123709958095008)) (lf 8657838145)) (node (node (lf 5435957261) (lf 79169132396560) (lf 5435957261) (lf 5435957261)) (node (lf 16711622809) (lf 1008922876978135094) (lf 16711622809) (lf 16711622809)) (node (lf 16712016103) (lf 8707691939896383438856) (lf 16712016103) (lf 16712016103)) (lf 3162419)) (node (node (lf 48932092846101) (lf 9150593946049359642640) (lf 48932092846101) (lf 48932092846101)) (node (lf 129207314768011) (lf 1117012568583372890) (lf 129207314768011) (lf 129207314768011)) (node (lf 62129722695761) (lf 1062940778772611108) (lf 62129722695761) (lf 62129722695761)) (lf 3375457)) (node (node (lf 15100813457) (lf 1008889887736987672) (lf 15100813457) (lf 15100813457)) (node (lf 48934106587159) (lf 105013293285396) (lf 48934106587159) (lf 48934106587159)) (node (lf 66528440295481) (lf 93463857627178) (lf 66528440295481) (lf 66528440295481)) (lf 1008895936393117712))))) (node (node (node (node (node (lf 155653) (lf 89619862355984) (lf 155653) (lf 155653)) (node (lf 417827) (lf 100066832859164) (lf 417827) (lf 417827)) (node (lf 103367511432038939215052822) (lf 122606955348004) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66527500640313) (lf 93464394596394) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 11342585993) (lf 131952334995520) (lf 11342585993) (lf 11342585993)) (node (lf 7583834129) (lf 11275305024) (lf 7583834129) (lf 7583834129)) (node (lf 942181) (lf 1062972119954849848) (lf 942181) (lf 942181)) (lf 3162371)) (node (node (lf 79724190736521) (lf 1116971880478375952) (lf 79724190736521) (lf 79724190736521)) (node (lf 11585104751532957909034) (lf 9150593966940080570422) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 136904835899561) (lf 1062924286098440200) (lf 136904835899561) (lf 136904835899561)) (lf 3359031)) (node (node (lf 84628054252200188107210760) (lf 783709901133414424) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 15906611341) (lf 1117024663211278448) (lf 15906611341) (lf 15906611341)) (node (lf 132507192107241) (lf 1044928579017981988) (lf 132507192107241) (lf 132507192107241)) (lf 3514795))) (node (node (node (lf 1204363) (lf 13086752796) (lf 1204363) (lf 1204363)) (node (lf 127005338443943) (lf 14227603484) (lf 127005338443943) (lf 127005338443943)) (node (lf 1794139) (lf 115461539381284) (lf 1794139) (lf 1794139)) (node (lf 8389615707) (lf 990893079265837112) (lf 8389615707) (lf 8389615707))) (node (node (lf 13624270987) (lf 123159530987616) (lf 13624270987) (lf 13624270987)) (node (lf 2007219) (lf 117659019477078) (lf 2007219) (lf 2007219)) (node (lf 1925315) (lf 120959097602116) (lf 1925315) (lf 1925315)) (lf 3260685)) (node (node (lf 14161191059) (lf 7600842263873569800208) (lf 14161191059) (lf 14161191059)) (node (lf 680003) (lf 1117005965339246656) (lf 680003) (lf 680003)) (node (lf 15906726091) (lf 801717704049704972) (lf 15906726091) (lf 15906726091)) (lf 3547567)) (node (node (lf 14698111123) (lf 1116985076766146584) (lf 14698111123) (lf 14698111123)) (node (lf 999912930287337614) (lf 12818571300) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577896691) (lf 101160975794212) (lf 16577896691) (lf 16577896691)) (lf 3342701))) (node (node (node (lf 10000375941) (lf 117660831776854) (lf 10000375941) (lf 10000375941)) (node (lf 127554691580040) (lf 1117024657037197340) (lf 127554691580040) (lf 127554691580040)) (node (lf 9224371956382669815962) (lf 134155384815652) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007711) (lf 111056580591684) (lf 1007711) (lf 1007711))) (node (node (lf 1187981) (lf 1080983768276009050) (lf 1187981) (lf 1187981)) (node (lf 93696104730989123407855638) (lf 981880382318706734) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15906709733) (lf 122608834773062) (lf 15906709733) (lf 15906709733)) (lf 3440925)) (node (node (lf 10268876933) (lf 1116971880478621712) (lf 10268876933) (lf 10268876933)) (node (lf 12027736550504384708614) (lf 131949717749824) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175177963) (lf 8560280119092047478796) (lf 16175177963) (lf 16175177963)) (lf 3457359)) (node (node (lf 1319063) (lf 819738703387082776) (lf 1319063) (lf 1319063)) (node (lf 133605092925651) (lf 891817738707189768) (lf 133605092925651) (lf 133605092925651)) (node (lf 136905641320661) (lf 111056580591652) (lf 136905641320661) (lf 136905641320661)) (lf 3219847))) (node (node (node (lf 7305658333200028598407) (lf 1116999921649516590) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1433647) (lf 1080963977402253366) (lf 1433647) (lf 1433647)) (node (lf 1843423) (lf 1004411579963850794) (lf 1843423) (lf 1843423)) (node (lf 9445859000902036996286) (lf 1099008059235991620) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 13892968591) (lf 684626312492679184) (lf 13892968591) (lf 13892968591)) (node (lf 66524816023577) (lf 100059853570102) (lf 66524816023577) (lf 66524816023577)) (node (lf 16577781959) (lf 828737101985251336) (lf 16577781959) (lf 16577781959)) (lf 3211559)) (node (node (lf 14429642899) (lf 1008922874427998224) (lf 14429642899) (lf 14429642899)) (node (lf 12175328519692063694914) (lf 9150593980134220103758) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040943823) (lf 81369229721620) (lf 16040943823) (lf 16040943823)) (lf 3211609)) (node (node (lf 2214830097) (lf 1008922874964869144) (lf 2214830097) (lf 2214830097)) (node (lf 134704470319253) (lf 1004393986301149204) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712130803) (lf 828753595465138214) (lf 16712130803) (lf 16712130803)) (lf 878297594512916496)))) (node (node (node (node (lf 155655) (lf 89620398735384) (lf 155655) (lf 155655)) (node (lf 160531180961796) (lf 117659019165724) (lf 160531180961796) (lf 160531180961796)) (node (lf 1108007568553951430) (lf 105015708942372) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905775554793) (lf 891810587452407858) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1006739467) (lf 13087244352) (lf 1006739467) (lf 1006739467)) (node (lf 1466419) (lf 1008919577503727694) (lf 1466419) (lf 1466419)) (node (lf 942187) (lf 111063492804676) (lf 942187) (lf 942187)) (lf 3285391)) (node (node (lf 87970662170764) (lf 92368640933904) (lf 87970662170764) (lf 87970662170764)) (node (lf 532543) (lf 14227603514) (lf 532543) (lf 532543)) (node (lf 16175145129) (lf 1062924286098604040) (lf 16175145129) (lf 16175145129)) (lf 3277113)) (node (node (lf 101715094446217) (lf 1008889885857382424) (lf 101715094446217) (lf 101715094446217)) (node (lf 129757137682572) (lf 8855419057754612645974) (lf 129757137682572) (lf 129757137682572)) (node (lf 132507124990184) (lf 891810587452260388) (lf 132507124990184) (lf 132507124990184)) (lf 3342691))) (node (node (node (lf 872488965) (lf 131954482479132) (lf 872488965) (lf 872488965)) (node (lf 127005875364007) (lf 963883575726948380) (lf 127005875364007) (lf 127005875364007)) (node (lf 51133398212635) (lf 6376063012) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846250203) (lf 101160975990840) (lf 16846250203) (lf 16846250203))) (node (node (lf 7453250302387237781643) (lf 136353670520952) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16443187349) (lf 123156577615968) (lf 16443187349) (lf 16443187349)) (node (lf 8929278100447367282850) (lf 127556167467076) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490065)) (node (node (lf 14161436819) (lf 8264925050528321617936) (lf 14161436819) (lf 14161436819)) (node (lf 178127595151426) (lf 131955623329856) (lf 178127595151426) (lf 178127595151426)) (node (lf 16846250187) (lf 828739303156154380) (lf 16846250187) (lf 16846250187)) (lf 3260741)) (node (node (lf 51129237020685) (lf 7895990173451506008088) (lf 51129237020685) (lf 51129237020685)) (node (lf 62128917192783) (lf 122608834625599) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577880275) (lf 1098979471933243428) (lf 16577880275) (lf 16577880275)) (lf 3178869))) (node (node (node (lf 4764803079) (lf 131952670957680) (lf 4764803079) (lf 4764803079)) (node (lf 10994736881380318601250) (lf 95668786429998) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 68725718605853) (lf 122606687125542) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105583) (lf 120952453726276) (lf 2105583) (lf 2105583))) (node (node (lf 3154255887) (lf 1080987068958376032) (lf 3154255887) (lf 3154255887)) (node (lf 101717107859607) (lf 95665833639982) (lf 101717107859607) (lf 101717107859607)) (node (lf 1892455) (lf 12818514000) (lf 1892455) (lf 1892455)) (lf 3359007)) (node (node (lf 954846693886673028) (lf 1008885487811166224) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 15503909063) (lf 1008922878588747854) (lf 15503909063) (lf 15503909063)) (node (lf 1974509) (lf 81368424153108) (lf 1974509) (lf 1974509)) (lf 3244369)) (node (node (lf 1269911) (lf 116558433615896) (lf 1269911) (lf 1269911)) (node (lf 133604958691475) (lf 105012487979016) (lf 133604958691475) (lf 133604958691475)) (node (lf 16712114405) (lf 120952453726244) (lf 16712114405) (lf 16712114405)) (lf 3539325))) (node (node (node (lf 1188963496369373188) (lf 1008913531129298998) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 3154436111) (lf 113260972589114) (lf 3154436111) (lf 3154436111)) (node (lf 1843297) (lf 1004411580500721714) (lf 1843297) (lf 1843297)) (node (lf 8658067553) (lf 129749620555856) (lf 8658067553) (lf 8658067553))) (node (node (lf 1140973581) (lf 8043465042451602014224) (lf 1140973581) (lf 1140973581)) (node (lf 12416639129) (lf 1008906378532094006) (lf 12416639129) (lf 12416639129)) (node (lf 13282196226605860044900) (lf 990866690986508296) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3162411)) (node (node (lf 1253401) (lf 8043744265628499492880) (lf 1253401) (lf 1253401)) (node (lf 15772278987) (lf 1117005965608026190) (lf 15772278987) (lf 15772278987)) (node (lf 16040714415) (lf 1044916484390387732) (lf 16040714415) (lf 16040714415)) (lf 3342681)) (node (node (lf 4362346521) (lf 8855401009271242670104) (lf 4362346521) (lf 4362346521)) (node (lf 1098999269653364884) (lf 105013293121556) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577880279) (lf 1044926379994939430) (lf 16577880279) (lf 16577880279)) (lf 89619861864464)))) (node (node (node (node (lf 1138821) (lf 963859940656201752) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 95661806960668) (lf 1368103) (lf 1368103)) (node (lf 9076798001593970114710) (lf 14965833764) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956185273) (lf 1044932977064706098) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 2885804043) (lf 1008919577168183374) (lf 2885804043) (lf 2885804043)) (node (lf 16308953267) (lf 117661972627542) (lf 16308953267) (lf 16308953267)) (node (lf 1990885) (lf 12818448452) (lf 1990885) (lf 1990885)) (lf 3350935)) (node (node (lf 1543675923) (lf 981877087407915024) (lf 1543675923) (lf 1543675923)) (node (lf 1564855) (lf 131955623329850) (lf 1564855) (lf 1564855)) (node (lf 7449976939) (lf 8559955859918876213260) (lf 7449976939) (lf 7449976939)) (lf 3506491)) (node (node (lf 828750302635278484) (lf 783718704340123672) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 61028331806795) (lf 9150666042126304673878) (lf 61028331806795) (lf 61028331806795)) (node (lf 1990771) (lf 1044932977064558628) (lf 1990771) (lf 1990771)) (lf 3260777))) (node (node (node (lf 1409392645) (lf 95668786454574) (lf 1409392645) (lf 1409392645)) (node (lf 8486322021408760414342) (lf 119860995244060) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 104576584825607806998102042) (lf 127556167467044) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 70926889558125) (lf 1044936275599753272) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1206973497100812292) (lf 1008923975214694486) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 31339772796967) (lf 819750793988456494) (lf 31339772796967) (lf 31339772796967)) (node (lf 7047258181) (lf 129749620613188) (lf 7047258181) (lf 7047258181)) (lf 3277077)) (node (node (lf 15944596496389) (lf 819734301314039824) (lf 15944596496389) (lf 15944596496389)) (node (lf 1459221259480481796) (lf 1008923970718318656) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1941613) (lf 1044912086343778316) (lf 1941613) (lf 1941613)) (lf 3211591)) (node (node (lf 10478164982626875768844) (lf 819738698957897752) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1513271053890756686) (lf 122604673597448) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16309182643) (lf 5906137124) (lf 16309182643) (lf 16309182643)) (lf 3252619))) (node (node (node (lf 10134560903) (lf 95668450885678) (lf 10134560903) (lf 10134560903)) (node (lf 15772016811) (lf 1008901985317683246) (lf 15772016811) (lf 15772016811)) (node (lf 14832853205) (lf 1004418176765280294) (lf 14832853205) (lf 14832853205)) (node (lf 2056431) (lf 115454627168324) (lf 2056431) (lf 2056431))) (node (node (lf 9731956875) (lf 1117024662070427760) (lf 9731956875) (lf 9731956875)) (node (lf 9076653869361651925158) (lf 8855401021365870575662) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7986798663) (lf 1062977062656868447) (lf 7986798663) (lf 7986798663)) (lf 3522847)) (node (node (lf 3691192343) (lf 954876380364521488) (lf 3691192343) (lf 3691192343)) (node (lf 15637995657) (lf 8265105228598277226574) (lf 15637995657) (lf 15637995657)) (node (lf 7584211023) (lf 1062930883167944724) (lf 7584211023) (lf 7584211023)) (lf 3227987)) (node (node (lf 1237135) (lf 1116976278525181976) (lf 1237135) (lf 1237135)) (node (lf 133605361344659) (lf 1004403881369075724) (lf 133605361344659) (lf 133605361344659)) (node (lf 2023543) (lf 120952453791780) (lf 2023543) (lf 2023543)) (lf 3506559))) (node (node (node (lf 92919001325703) (lf 13086752826) (lf 92919001325703) (lf 92919001325703)) (node (lf 855780147877691534) (lf 136350717116474) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 106390194929471084095471648) (lf 122607895085112) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658034753) (lf 1062977062656868440) (lf 8658034753) (lf 8658034753))) (node (node (lf 1140957193) (lf 684626316519211024) (lf 1140957193) (lf 1140957193)) (node (lf 136901614297241) (lf 8265069186607118663734) (lf 136901614297241) (lf 136901614297241)) (node (lf 1621361844068098150) (lf 828737102790721544) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3211569)) (node (node (lf 48932092846103) (lf 8265123208911926280208) (lf 48932092846103) (lf 48932092846103)) (node (lf 129207314800843) (lf 1117010369560117334) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856946257) (lf 91264028819492) (lf 62129856946257) (lf 62129856946257)) (lf 3490139)) (node (node (lf 6510092321) (lf 981868289972715544) (lf 6510092321) (lf 6510092321)) (node (lf 1761367) (lf 105013293219860) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 1062940778773020710) (lf 16577650871) (lf 16577650871)) (lf 116561319952400)))) (node (node (node (node (lf 1138823) (lf 1080971123154092056) (lf 1138823) (lf 1138823)) (node (lf 10847144907794593103878) (lf 116560446799900) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 66526963769369) (lf 122609103093796) (lf 66526963769369) (lf 66526963769369)) (node (lf 1121531563521933496) (lf 891813885987291192) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10403029131) (lf 1117005970372755534) (lf 10403029131) (lf 10403029131)) (node (lf 1515699) (lf 14228455548) (lf 1515699) (lf 1515699)) (node (lf 1990887) (lf 122609640030276) (lf 1990887) (lf 1990887)) (lf 3293449)) (node (node (lf 5570453523) (lf 92368641425424) (lf 5570453523) (lf 5570453523)) (node (lf 11806492703664705568800) (lf 963883575726948416) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7449960491) (lf 76971719819276) (lf 7449960491) (lf 7449960491)) (lf 3408193)) (node (node (lf 3959660571) (lf 116559508078616) (lf 3959660571) (lf 3959660571)) (node (lf 100949364644899552838074382) (lf 1080983765658763354) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7852679219) (lf 891813885987192868) (lf 7852679219) (lf 7852679219)) (lf 3195245))) (node (node (node (lf 4630683653) (lf 11274838080) (lf 4630683653) (lf 4630683653)) (node (lf 128104447402121) (lf 14228095004) (lf 128104447402121) (lf 128104447402121)) (node (lf 120410684874907) (lf 129749620613156) (lf 120410684874907) (lf 120410684874907)) (node (lf 14020102025499227619420) (lf 8707908139066776682552) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 9731940491) (lf 1117010368419266646) (lf 9731940491) (lf 9731940491)) (node (lf 65424767508519) (lf 1080959575597203502) (lf 65424767508519) (lf 65424767508519)) (node (lf 7315693605) (lf 134155384815684) (lf 7315693605) (lf 7315693605)) (lf 3424537)) (node (node (lf 1243008891927830532) (lf 9150404794865009737744) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 56630151012359) (lf 1080983764853276736) (lf 56630151012359) (lf 56630151012359)) (node (lf 1639378441600868458) (lf 990868890010124300) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3195211)) (node (node (lf 188431) (lf 7896026202248525037592) (lf 188431) (lf 188431)) (node (lf 1728595) (lf 860288693024784392) (lf 1728595) (lf 1728595)) (node (lf 1675407239156768882) (lf 134148203773988) (lf 1675407239156768882) (lf 1675407239156768882)) (lf 3449251))) (node (node (node (lf 13355835527) (lf 1080959575597105187) (lf 13355835527) (lf 13355835527)) (node (lf 1941675) (lf 100066832891958) (lf 1941675) (lf 1941675)) (node (lf 794719) (lf 1099000915765919782) (lf 794719) (lf 794719)) (node (lf 2023615) (lf 134148203937860) (lf 2023615) (lf 2023615))) (node (node (lf 11745222795) (lf 756688309945827344) (lf 11745222795) (lf 11745222795)) (node (lf 1515577) (lf 9150593962542034059310) (lf 1515577) (lf 1515577)) (node (lf 15638257863) (lf 630578720528236552) (lf 15638257863) (lf 15638257863)) (lf 3260709)) (node (node (lf 10268893319) (lf 9150512881256066826256) (lf 10268893319) (lf 10268893319)) (node (lf 15570878600) (lf 8265123242996786741326) (lf 15570878600) (lf 15570878600)) (node (lf 16175194347) (lf 801722102096216084) (lf 16175194347) (lf 16175194347)) (lf 3359063)) (node (node (lf 1826959) (lf 8265069170114444247064) (lf 1826959) (lf 1826959)) (node (lf 8929206032956583854226) (lf 122604942295052) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8121147447) (lf 1044956066809085988) (lf 8121147447) (lf 8121147447)) (lf 107212047613968))) (node (node (node (lf 92919001325701) (lf 117660831105088) (lf 92919001325701) (lf 92919001325701)) (node (lf 8781505959233624260750) (lf 119858042454080) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1153045214564941984) (lf 122607895183416) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 17249018097)) (node (node (lf 2214731785) (lf 927820693310242832) (lf 2214731785) (lf 2214731785)) (node (lf 136901614182553) (lf 1080980471016194102) (lf 136901614182553) (lf 136901614182553)) (node (lf 136904835915945) (lf 909801896486141960) (lf 136904835915945) (lf 136904835915945)) (lf 3195187)) (node (node (lf 31338296188937) (lf 1008885489690476560) (lf 31338296188937) (lf 31338296188937)) (node (lf 8634058124478159274122) (lf 119860995522650) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584194665) (lf 828755793682972708) (lf 7584194665) (lf 7584194665)) (lf 3408225)) (node (node (lf 123156108083344) (lf 9150666008041444212760) (lf 123156108083344) (lf 123156108083344)) (node (lf 65426915254295) (lf 1099000914557960212) (lf 65426915254295) (lf 65426915254295)) (node (lf 66528306077785) (lf 93464394498090) (lf 66528306077785) (lf 66528306077785)) (lf 1008913528579162128))))) (node (node (node (node (node (lf 286725) (lf 107212048400400) (lf 286725) (lf 286725)) (node (lf 1368227) (lf 11274813468) (lf 1368227) (lf 1368227)) (node (lf 103367511432038389123694614) (lf 105015306240036) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 113643749955258445950943288) (lf 8560280135584721895466) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 11342651529) (lf 131954482479168) (lf 11342651529) (lf 11342651529)) (node (lf 167133284139054) (lf 116562058346574) (lf 167133284139054) (lf 167133284139054)) (node (lf 827459) (lf 1099000916973879352) (lf 827459) (lf 827459)) (lf 3187075)) (node (node (lf 88520417976457) (lf 783718703803252752) (lf 88520417976457) (lf 88520417976457)) (node (lf 11585104751532957909018) (lf 9150666024534118629430) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15638241449) (lf 1098953083654275080) (lf 15638241449) (lf 15638241449)) (lf 3424567)) (node (node (lf 84122774184073) (lf 819738698689249304) (lf 84122774184073) (lf 84122774184073)) (node (lf 15839494346) (lf 131955623428208) (lf 15839494346) (lf 15839494346)) (node (lf 141303419347177) (lf 1062942977795899428) (lf 141303419347177) (lf 141303419347177)) (lf 3539297))) (node (node (node (lf 1335443) (lf 14228676636) (lf 1335443) (lf 1335443)) (node (lf 100616656707719) (lf 123151745286172) (lf 100616656707719) (lf 100616656707719)) (node (lf 51133398278219) (lf 122609640030244) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615675) (lf 1044936275599589432) (lf 8389615675) (lf 8389615675))) (node (node (lf 11476885643) (lf 131955623329827) (lf 11476885643) (lf 11476885643)) (node (lf 16443138197) (lf 1080983768611553370) (lf 16443138197) (lf 16443138197)) (node (lf 1925283) (lf 120952655151172) (lf 1925283) (lf 1925283)) (lf 3293453)) (node (node (lf 14161207443) (lf 954858788178214928) (lf 14161207443) (lf 14161207443)) (node (lf 1630403) (lf 117661971955776) (lf 1630403) (lf 1630403)) (node (lf 15906726059) (lf 801717704855011340) (lf 15906726059) (lf 15906726059)) (lf 3178821)) (node (node (lf 14698111115) (lf 92369178296344) (lf 14698111115) (lf 14698111115)) (node (lf 1071978770998050958) (lf 105015709261880) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846332147) (lf 990893079265738788) (lf 16846332147) (lf 16846332147)) (lf 3285391))) (node (node (node (lf 81373256810629) (lf 119858043052122) (lf 81373256810629) (lf 81373256810629)) (node (lf 1044936279962468488) (lf 131949717749788) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1810525) (lf 1004400584578973734) (lf 1810525) (lf 1810525)) (node (lf 115457138689183988937637950) (lf 1044946171204288580) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1155205) (lf 1080983770423492698) (lf 1155205) (lf 1155205)) (node (lf 93696104730989123407757334) (lf 1008901980485582894) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16443580645) (lf 1062972120894373958) (lf 16443580645) (lf 16443580645)) (lf 3473693)) (node (node (lf 117108257235077) (lf 927820693310537744) (lf 117108257235077) (lf 117108257235077)) (node (lf 14430101703) (lf 136347764326464) (lf 14430101703) (lf 14430101703)) (node (lf 1941739) (lf 765693303332306964) (lf 1941739) (lf 1941739)) (lf 3490127)) (node (node (lf 1319055) (lf 83567179153432) (lf 1319055) (lf 1319055)) (node (lf 118211795902611) (lf 1004411577682149384) (lf 118211795902611) (lf 118211795902611)) (node (lf 16712114419) (lf 1044946171204288548) (lf 16712114419) (lf 16712114419)) (lf 3375485))) (node (node (node (lf 1122313) (lf 100066497396790) (lf 1122313) (lf 1122313)) (node (lf 3154468903) (lf 1116992774421282870) (lf 3154468903) (lf 3154468903)) (node (lf 1827035) (lf 1004403883919212594) (lf 1827035) (lf 1827035)) (node (lf 2105473) (lf 990900775847395398) (lf 2105473) (lf 2105473))) (node (node (lf 7600842263877932630150) (lf 7600743184681767469072) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11511308769138242404376) (lf 1116992771199549494) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 16577781927) (lf 74771354386440) (lf 16577781927) (lf 16577781927)) (lf 3260711)) (node (node (lf 12282159239) (lf 1080980468466057232) (lf 12282159239) (lf 12282159239)) (node (lf 12175328513094792527882) (lf 1008919574550937678) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040943791) (lf 81369766592532) (lf 16040943791) (lf 16040943791)) (lf 3227993)) (node (node (lf 4362346525) (lf 1080980469002928152) (lf 4362346525) (lf 4362346525)) (node (lf 134705007206549) (lf 1004400583371014164) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712130791) (lf 828753596807315494) (lf 16712130791) (lf 16712130791)) (lf 819744752043212816)))) (node (node (node (node (lf 155659) (lf 107212584779800) (lf 155659) (lf 155659)) (node (lf 160535408844834) (lf 123156577386524) (lf 160535408844834) (lf 160535408844834)) (node (lf 999917328870719638) (lf 122607894986788) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905775456441) (lf 97861904138290) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1812045835) (lf 116562058305614) (lf 1812045835) (lf 1812045835)) (node (lf 11289920813158002606098) (lf 1080977171541786702) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 106994141370981130044981282) (lf 111057050353732) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293443)) (node (node (lf 87970662170760) (lf 927833891879370768) (lf 87970662170760) (lf 87970662170760)) (node (lf 516155) (lf 119852807749690) (lf 516155) (lf 516155)) (node (lf 16712016041) (lf 8707854069482969071624) (lf 16712016041) (lf 16712016041)) (lf 3359035)) (node (node (lf 101715631349897) (lf 1080947480969052184) (lf 101715631349897) (lf 101715631349897)) (node (lf 15839494284) (lf 9150566962934502342742) (lf 15839494284) (lf 15839494284)) (node (lf 140753663541484) (lf 97861903990820) (lf 140753663541484) (lf 140753663541484)) (lf 3178857))) (node (node (node (lf 1409359877) (lf 136352529055772) (lf 1409359877) (lf 1409359877)) (node (lf 6715398561535624495238) (lf 1008919572671741980) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 104575551798932480008470554) (lf 14965997604) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 138004951548122) (lf 990893079265935416) (lf 138004951548122) (lf 138004951548122))) (node (node (lf 1155085) (lf 14228676732) (lf 1155085) (lf 1155085)) (node (lf 2007189) (lf 1117024660258488432) (lf 2007189) (lf 2007189)) (node (lf 1876069) (lf 127550328922180) (lf 1876069) (lf 1876069)) (lf 3178773)) (node (node (lf 7748434236364146507923) (lf 8855220860888101011472) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 178125514752004) (lf 136353669906496) (lf 178125514752004) (lf 178125514752004)) (node (lf 16846250155) (lf 8117396131735627300876) (lf 16846250155) (lf 16846250155)) (lf 3293509)) (node (node (lf 10477894764999764770828) (lf 8264925054926368129048) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 53331750412305) (lf 860264503768612872) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880243) (lf 111055641018404) (lf 16577880243) (lf 16577880243)) (lf 3195253))) (node (node (node (lf 2617368583) (lf 131952670539843) (lf 2617368583) (lf 2617368583)) (node (lf 10994736874783047434250) (lf 927837192024866862) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 68725987057693) (lf 1004411579695415334) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105567) (lf 127550328799300) (lf 2105567) (lf 2105567))) (node (node (lf 5301739535) (lf 1117015860944044099) (lf 5301739535) (lf 5301739535)) (node (lf 135802102669479) (lf 8855364992568851546158) (lf 135802102669479) (lf 135802102669479)) (node (lf 7047274567) (lf 134155384815696) (lf 7047274567) (lf 7047274567)) (lf 3408159)) (node (node (lf 1237015) (lf 1080943082922835984) (lf 1237015) (lf 1237015)) (node (lf 14430036103) (lf 1080980472626806862) (lf 14430036103) (lf 14430036103)) (node (lf 1941733) (lf 81369229459476) (lf 1941733) (lf 1941733)) (lf 3293521)) (node (node (lf 1269903) (lf 963853888912883736) (lf 1269903) (lf 1269903)) (node (lf 133605361377491) (lf 105012755988492) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712114389) (lf 127550328799268) (lf 16712114389) (lf 16712114389)) (lf 3359103))) (node (node (node (lf 1188963496839159814) (lf 1080963977066709046) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 7449468967) (lf 14228455482) (lf 7449468967) (lf 7449468967)) (node (lf 53332555800657) (lf 1004418177570586674) (lf 53332555800657) (lf 53332555800657)) (node (lf 8658067521) (lf 1044956066809086032) (lf 8658067521) (lf 8658067521))) (node (node (lf 44531361898509) (lf 8264825971336519286800) (lf 44531361898509) (lf 44531361898509)) (node (lf 16711622839) (lf 1080963973643763766) (lf 16711622839) (lf 16711622839)) (node (lf 13282196226605860044900) (lf 765686708007419912) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3195179)) (node (node (lf 31337759301653) (lf 8265105194513416765456) (lf 31337759301653) (lf 31337759301653)) (node (lf 13893197963) (lf 981902380738756694) (lf 13893197963) (lf 13893197963)) (node (lf 8855513644349823500462) (lf 1062930883168305172) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3359067)) (node (node (lf 6509830169) (lf 8265123213309972791320) (lf 6509830169) (lf 6509830169)) (node (lf 134154714497172) (lf 122605479165972) (lf 134154714497172) (lf 134154714497172)) (node (lf 16577880247) (lf 1062940778772856870) (lf 16577880247) (lf 16577880247)) (lf 107212047908880)))) (node (node (node (node (lf 1204357) (lf 963877532842246168) (lf 1204357) (lf 1204357)) (node (lf 56628540137479) (lf 1080959575597105180) (lf 56628540137479) (lf 56628540137479)) (node (lf 66526963769431) (lf 108864469516324) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153058410315284712) (lf 1098976173398458418) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 2885902347) (lf 1008919579315667022) (lf 2885902347) (lf 2885902347)) (node (lf 16308920467) (lf 123159530766432) (lf 16308920467) (lf 16308920467)) (node (lf 1876163) (lf 6375997508) (lf 1876163) (lf 1876163)) (lf 3178761)) (node (node (lf 1812111379) (lf 1008898685172187152) (lf 1812111379) (lf 1812111379)) (node (lf 1564847) (lf 1080983764853276730) (lf 1564847) (lf 1564847)) (node (lf 8255283307) (lf 828739301008506892) (lf 8255283307) (lf 8255283307)) (lf 3522875)) (node (node (lf 828746454143238280) (lf 819747501359153176) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 100948774286038799349235726) (lf 1080981566635507798) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7986913395) (lf 1062947375842476068) (lf 7986913395) (lf 7986913395)) (lf 3309929))) (node (node (node (lf 2483134469) (lf 107214062026798) (lf 2483134469) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 123159530176540) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121510733439179) (lf 127550328922148) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366109) (lf 1062950674377670712) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1206980094371930122) (lf 1008923977362178134) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 31339772796951) (lf 8855256906177794457646) (lf 31339772796951) (lf 31339772796951)) (node (lf 7047258149) (lf 129757338239044) (lf 7047258149) (lf 7047258149)) (lf 3293461)) (node (node (lf 1243008891927830546) (lf 954863186224791568) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 1630279) (lf 1080981565829988416) (lf 1630279) (lf 1630279)) (node (lf 68727060930667) (lf 1062926485121695756) (lf 68727060930667) (lf 68727060930667)) (lf 3260743)) (node (node (lf 270351) (lf 819738699360550936) (lf 270351) (lf 270351)) (node (lf 1513262256791076880) (lf 1004393985495842824) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 9224480056519836713138) (lf 120952453627940) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3375481))) (node (node (node (lf 11208302727) (lf 95662008434734) (lf 11208302727) (lf 11208302727)) (node (lf 15771984011) (lf 1080959579355742254) (lf 15771984011) (lf 15771984011)) (node (lf 15101305045) (lf 122606687289382) (lf 15101305045) (lf 15101305045)) (node (lf 2056415) (lf 120952453791812) (lf 2056415) (lf 2056415))) (node (node (lf 9731956871) (lf 131954482577520) (lf 9731956871) (lf 9731956871)) (node (lf 9076653869361651925142) (lf 9150548926545760272430) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6912794663) (lf 630578717038575624) (lf 6912794663) (lf 6912794663)) (lf 3178789)) (node (node (lf 5838675991) (lf 7896134284241535614992) (lf 5838675991) (lf 5838675991)) (node (lf 1900742) (lf 8855401038958056620110) (lf 1900742) (lf 1900742)) (node (lf 7584210991) (lf 747678906567671828) (lf 7584210991) (lf 7584210991)) (lf 3277139)) (node (node (lf 1564823) (lf 83571205734424) (lf 1564823) (lf 1564823)) (node (lf 8929206034056162730178) (lf 76970377863180) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8121147507) (lf 127550328864804) (lf 8121147507) (lf 8121147507)) (lf 3539327))) (node (node (node (lf 10268778631) (lf 14228676666) (lf 10268778631) (lf 10268778631)) (node (lf 1071961176664260774) (lf 113260972589120) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 106390194929471083827036192) (lf 1004411580903374904) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 8657969249) (lf 9003074085033454960744) (lf 8657969249) (lf 8657969249))) (node (node (lf 44531361882121) (lf 92368640638992) (lf 44531361882121) (lf 44531361882121)) (node (lf 12416524441) (lf 9150512902146787754038) (lf 12416524441) (lf 12416524441)) (node (lf 1621361844068098148) (lf 828737103596027912) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3244337)) (node (node (lf 31337759285257) (lf 8855419019271705673744) (lf 31337759285257) (lf 31337759285257)) (node (lf 120410416439435) (lf 1008926177526284378) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584211025) (lf 91264834125860) (lf 7584211025) (lf 7584211025)) (lf 3539291)) (node (node (lf 10805780625) (lf 8855446045267516456984) (lf 10805780625) (lf 10805780625)) (node (lf 48934106587207) (lf 122605479264276) (lf 48934106587207) (lf 48934106587207)) (node (lf 2039929) (lf 828755794488393770) (lf 2039929) (lf 2039929)) (lf 963877532305375248)))) (node (node (node (node (lf 1204359) (lf 1116982327987077144) (lf 1204359) (lf 1204359)) (node (lf 10847144912192639614982) (lf 1080963973643681820) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1549304248956297302) (lf 12818448420) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 1153058410315186360) (lf 909828284765208632) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 11476770955) (lf 117661972848726) (lf 11476770955) (lf 11476770955)) (node (lf 12416606357) (lf 1008923975550238806) (lf 12416606357) (lf 12416606357)) (node (lf 1892547) (lf 12818513988) (lf 1892547) (lf 1892547)) (lf 3326217)) (node (node (lf 10134659219) (lf 6715398548333900709904) (lf 10134659219) (lf 10134659219)) (node (lf 565315) (lf 981897974504865856) (lf 565315) (lf 565315)) (node (lf 7181262891) (lf 1044912086343516172) (lf 7181262891) (lf 7181262891)) (lf 3440961)) (node (node (lf 6107144219) (lf 963862689435271192) (lf 6107144219) (lf 6107144219)) (node (lf 113813078204559) (lf 9150666047623862812768) (lf 113813078204559) (lf 113813078204559)) (node (lf 8255332435) (lf 909828284765110308) (lf 8255332435) (lf 8255332435)) (lf 3244397))) (node (node (node (lf 4630814725) (lf 113262785265742) (lf 4630814725) (lf 4630814725)) (node (lf 128105521160329) (lf 1080981565829988380) (lf 128105521160329) (lf 128105521160329)) (node (lf 9224371956933029675210) (lf 129757338239012) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14020102025499227553884) (lf 108857020432452) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 9731940491) (lf 117660831416406) (lf 9731940491) (lf 9731940491)) (node (lf 30239992635415) (lf 927837185984954414) (lf 30239992635415) (lf 30239992635415)) (node (lf 7852564549) (lf 1004413780866187334) (lf 7852564549) (lf 7852564549)) (lf 3490073)) (node (node (lf 10268876947) (lf 79169132642320) (lf 10268876947) (lf 10268876947)) (node (lf 12027736550504854511682) (lf 1080987063388209216) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1639378441399517284) (lf 1044912086343876620) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3244363)) (node (node (lf 778263) (lf 8264961083723387158552) (lf 778263) (lf 778263)) (node (lf 12470512451469747699730) (lf 1004403881100640264) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1675405039932162148) (lf 108857020432420) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 3506553))) (node (node (node (lf 11208417415) (lf 1080959579020197934) (lf 11208417415) (lf 11208417415)) (node (lf 15906201741) (lf 100066832941110) (lf 15906201741) (lf 15906201741)) (node (lf 778331) (lf 1004403883382341674) (lf 778331) (lf 778331)) (node (lf 1958111) (lf 1044956066809086020) (lf 1958111) (lf 1958111))) (node (node (lf 13892706443) (lf 6420151563962208682000) (lf 13892706443) (lf 13892706443)) (node (lf 35737953558553) (lf 9150666020136072118318) (lf 35737953558553) (lf 35737953558553)) (node (lf 15638257831) (lf 8117197971152999383048) (lf 15638257831) (lf 15638257831)) (lf 3309861)) (node (node (lf 12282175639) (lf 927820696397660176) (lf 12282175639) (lf 12282175639)) (node (lf 1900680) (lf 8855419053356566134862) (lf 1900680) (lf 1900680)) (node (lf 16175194343) (lf 7305712375291212873748) (lf 16175194343) (lf 16175194343)) (lf 3408215)) (node (node (lf 8191210140627507527822) (lf 8855364980474223640600) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8929206034056095482002) (lf 1004411577950584844) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986896951) (lf 1062977062656868388) (lf 7986896951) (lf 7986896951)) (lf 92369916657680))) (node (node (node (lf 10268778629) (lf 119859854393408) (lf 10268778629) (lf 10268778629)) (node (lf 4362461201) (lf 123156577386560) (lf 4362461201) (lf 4362461201)) (node (lf 140752589668512) (lf 1004418177973239864) (lf 140752589668512) (lf 140752589668512)) (lf 17249018081)) (node (node (lf 5435957257) (lf 116557896450064) (lf 5435957257) (lf 5435957257)) (node (lf 1116994424628641944) (lf 1117009268035223606) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 15638257833) (lf 74772159954952) (lf 15638257833) (lf 15638257833)) (lf 3277107)) (node (node (lf 48932092846089) (lf 9150666003643397701648) (lf 48932092846089) (lf 48932092846089)) (node (lf 15906611403) (lf 1080987070099226720) (lf 15906611403) (lf 15906611403)) (node (lf 7584194641) (lf 93463052107812) (lf 7584194641) (lf 7584194641)) (lf 3440993)) (node (node (lf 303139) (lf 1080947481775046680) (lf 303139) (lf 303139)) (node (lf 47834326425623) (lf 105014500835364) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528306077753) (lf 1044928579018194986) (lf 66528306077753) (lf 66528306077753)) (lf 1080953530431176720))))))
set_option maxRecDepth 524288 in
private def p27337 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a2c00846858d0a0042183c30f060d0c261878308886b117c21a443188be10c2201c4610805101e2308406880b1184202439788c60e5a1cec46307390e6e231839a86d30c8c1b4436586460d921e0c325078111ce22e84729eaf07d47ab447f88ca11fa796c2071e593c562348f149e73082479c4f3586563cd2779c4e91de53c1e0f98f069df716d477d4ebd863e3af27bbc4bd1d853b861908ee09d470c5c7514277862e09da13ec31704f90eae23583aa887f119c21f437d86520df21d2c46b07490e8e23583a2875311ac1d442d5862a0b5216cc31505b10b6e18a82da87af0cac1eb4235840e08d2118c207046108de103823687bf0cac1ef43d986560f62117c207045d10562348414882711a4209441188d21042169c31505a50b5e18a82d69cff037473f429b84160a6a12cc20904b10d4e193835287bb0cac1ee440d88d21032207c469081d3d762b08e82888b119c222444188ce1102221c467088511ee232847a88f3119423c447d88ca11f27acc3271eb90bd617a8f589e570cac7954eb788d23ada762c3151d89150610385409eeb158c2c84f738efe1af63de86bc8d9f1b3c0e04f71807a0cd27b7c13b1edb3c2c19a47638f0a1d8a383c7bd0e0d3a6e74d828e9ed707dc0874f698b7e3d9e19a8f658e5e1eca7b1c11906653d8602d8f5b04653d7e0fc81989ebb018c27483529eb7038406e802a8047127c01182329eb30c542f5815f05ad3d5e22e867b08e50f6e19583da9eab0c5c06c8ea29ea7058479e4f51833a06c27a7c1e90f0e3d360d886cb8e4a1b2a23bc45d08ed3d2e2af855d09593d2618a815f05a53d1e3bf87bb8f7a1eea4cbcf4713320b844cb4f4785ca0b8c52f4f4589be14427a1c057008602227a0c1110e4d0cce18f803d02723c2c19943db8b6a0f6a533ca6713493cfe19583ee9e7b11a42f8834d08253cee0fc819487b704b41ed4f39865214c42564f378a360244247824f0f1a1bce38c86f294cf2a0c16f8a669e6b04941ee4f338036008c0444f3180860534797c01f01113cb602b82349e57119c23483d69e53139c2718664851f08141474f2785062b2a792c32b07b51a763bc869c9e47081c26f823084f70c5c13d4f21896a13ca78fc2770ad715ac2b384ac9e3b080c048825088ff1a0423f4f1b896a0cca66cc0fb01fe336278cc6530c92187a78bc66b0c793c560b08410866300e41984f13838607340c9472f8ef21cba788c1c3039a0662787ceb102711ade3bc86b69e1b0c7c0d68ebd1dc63c2e39886b98e321ae2742c4e91d093c26337831c9e0f117433b83b308e93c1618f833189760cc2781c03104213c062bf8cfe9dff0c9c235846906a53bf60bf81791ac139ce30786150cc91bee04c824e82231f0c37d410b8222071c0854dbd9b7a130425e8e649b7b36ec25c8dbc8337066c72884bf1ce5066e25c84bb1ca5065e0cb81c503353bee09683de858b0c441624ef98d321ca277bc03306613bd6193805d01ca0d4a774c32708d63ba46294ef385963a12778c02b1d160a6416b4eef8efa1b0e3e586c29ddb05840cc4233840e08ca742c2071d093bae0cf84329d3f11ac0728e9e874f0c9c13d83a71dd3018c1a94ee78e421e0e3c287829dcb13ec30b4ee3823204ea770c4d700a20d1276fc21100d63b5e36c86998f8a1a62348c5630b1d084e2578da51c4607fc01f82130dbe1a443978e23063e369401f8ed68c43018c1ae461d8c42192c30e4edd8f3e1b6a76dc4eb06bd3b663ae87d10d753b5e25783309dab00b407b80b49da71a1c393432d863e0cb2768c48f0f361f0c3c44ecf8c6e1702107c1ff041d3b0e0ff8ec29d9b15ec765c5190a750cd618f83349d93146c29d4ec78e561e7e3da879e9d8b17d40b582d68e771cec3e187269d8700dc1094ec18afa14ea75fc18b030e077a75ec4bf007a0cd275dc11b02753ae626082129d6f17d40b584109d6b07a40e084730d9a1f443bd4eb382763ac636e86b58f4e1ad2757c1c10ee21f2c3674ead8c1a18443324eab82ae176c0c2860b1d531afc3c287be9d4f15842c74ea5838e071413d865905b13a8e2b1827a9d430c440aa85dd058e182c38287d10f6d164e232847e8a83137c11d82cd00be08d229ec541090614f22c6c58d0c9a164a74ac48b09e5001e00380051d29047e090811f03bd3a6e37d87c30f591b8e74d86e29d3f15b41d34755862e15b413d4279862e09e2004c00900061d5274ac59d051d1bae23583a68d2b1a5437546ed9d2a1bb2399c7c30e751a1e34387329d3b001c00084d104393a6e3e1878e8e7b1f0c37647358e6a1cf274cc0070006146c1274df982c2077a3abc51b0a3237e2346c68d0ead1e460048001099e0d0a344c6890f211bfe34686fe8e6b1a2439a47558a320d9a39fc73f0f6a1d52372c6e50f8a1bf23a0c7410de13a5e018802d1a353a563e1879a9d271f143724275862e09d23a0c6910e813a4637287c50ddd3a3e3e186e28d571eac3554e8d82ca05a40154e8b82ce058c0154e8982ba056c0154e878b1e13142c84e8580c608d2741c46706d60e9a740c70f0fa21f1a73fc6510c9a094c13c4e7d92d2259420b89609c7b16042bf8e3c842307fc10847e58fca221c3f78863850621623f2c7e510c609fc400492185020a1449047e585020a143f24e7b85020a14498432f863e0cba73cc1f50639) (q (ReplayFast.packedGroup 6 0x189c3c4506f8e0a1c6a836c7230c8d41ae104820704ed16ce1e984148b5f16cc2d750698c4e18fa833c297025e41962d482b09fff00ac7ad8ffea0c700ec1064f858d023e12830c27904f6095411284aca0bf192c209505d8c9a164a82dc1fb08fd41660e386ea8b17192c32c858aa0af029404d838aa0ab00c4260905380da414676b8210a09f012c019806d1df20cba826c67f0c35035e06a80d70055412e0ce90498c4e0c1a823c5f305b541160fd8592a087178c0ac82c6a083113c0d9440382ae176c20146d58dc21b526b1ce8b00560a4c16b46078bba0b8c3034cfb99f605e46b1503f889a2e0a7b9c2e31ee540f617181550bba0b1a81dc41b16e140960ce862720493fee3128ffaa0730c3c31385550f1140de0b58414932711244c950358c4a3dea819c1ef03093dce0aa8f72824f04ac09381dea06329cc5588fcd142140be1e1840c9ee719cc0f7841d1ee52c5e3138625162d40b62268368a0570dc42214eed96a20ebc4b44b69810e0bdc776495d92ba2e7c4bf83af16d125764ae83b307622d924aec97b075a2572814c56d01ca0ea27cac0df1f29409e388871ca04b1c3c184414781c208ac13d41418282051c015502387861042362c19d061e079436281af01da03d436686bd03011b1636286c10d7a1a4c0788180a0430f2c1f550158ada405280fc27503aa0b6a80ec6250c7d1d163a28780a03705ac209501982c2104a7bdc66d1ef5405e7ad827aa02b039413d501386e6069c221501188ae11ea805c36b2015403e0ac85e31e3d40360d281dea017192432684432013073c37550078c9619347fa50059f4e06ca801c6c90e29400625a83349fff094c13c4ffd82c23bc27fdc19f08613fe60e784429fef088413b82750cb23fca7fac22104f63fce0ea82d89fe30f0c75b46c781ca1b1a7f7c0b51fdb1aa439846f18e620cd2347c68f0de13fae34487289fd30dfc2c740538086014c0154fe780a602227bccf7908e50fee38c819f0c4a07041fd84309fcb1b0c0d94fe382be06527f0c34706ad3ef636487208d173ef419a41538d023b920a8c15302a20a3c37f868a9fbf092c7e64fdd8bda19922d7c5af0cc93f6e2798fd98d121b627ebc64d04f53f563c184769fa706740d94fd183ca15647e7c44f0cda11d27e6c19d0c4e0c226fcc4691bf13f2e31f8fc98f621c727b9c4771ee606127e3c6890f393f16033821504893f0e2618fc1807e3efe19682111f7b1b843984f83863a3e0c0c24fbb9d160b627dcc54b0959030e06180bd00553ede74582d29f6b05642024fb38a9a16322acc627033a0c3c227866d03d211743bd877d0e1e1b0c3d88309060e06c40d9863f0c7a3b3c048851b0b3a046429d879b0e7a0444247824f051e17842ac87889f63057c16b4faf8222123c14785e10aa61e227d6c54d1f5714342c64fa986fa0e2a7d3c6cb0f9910ce0d184329f4b09641314fa38496098a7d0c1c703aa064a7cfc15f05b13dae0418f6a9f3b015c1194f7b9ef611d27cdc4df04653e660cf844d1f2f1894219453f9dba14fa7cac36f01593e4e1b58e9e9f230d1c1d4865908253e3e0f484748d5b1ab43904f8d81b209e27c5c0d91f013e2677384749f0f3d9419645c39eca170a7c2c1fb08f93e0e35f87209f03158c13c46c78ada09e2355c6ab0d8d3dfe31284309efb07540cc4f7b8c7e3de63d8877c9ec307e42c9405380a601540ef46d38d1e1b4a79bc4c50a213c7e0e0878a9e3715841d44f0d803a0222784c4bf1ed13bde2628f448b1315842c44ef1868e104a3e2c6250f893bae3368ee9889e11ca772c54d0d213b8e2b182769dbf1c5c3c34ecf8c7a12e431f43a7862e0e9a75cc2031e6d3ad618a8ef09d57117475a4ea5862e3c7a750c0311dbd39e620d8eaa94cf081c7b0499785c63a823ebc4b91d9d1f560198f1a8fa7265c53347d1861a3c223e7c4691dd11f2e18f8ef68f9300f478646fb8a3e1bea3e2c45f1dd51f0e0e48ea48f7b00ec75c47b5898208423d5c03d1dc51e162f38ee48ef312dc108420d83fe0832126c203049909461018250849f080c127447588ba11d219fc321067d0d161908344858f0c44163421f8402087a10dc20104350876100821c8433080410c436786460d9a164c31105910c161878304852308141484775861a39e218ec30d06391c9601e832e877f0c941df434186420d021a1c321068510be22f842e8867117c219439988c60e62368c7250da11c8e39287228e2f1c9438b41c18f0a0702364c7850d911d1e3c287468e331e143ba46ad8f0a1ab235fc7850d7d004638c80108df31c6437c46e18e321b82354c7190d511a7e38c869e8e071c64381468f8ef21a3a3b5c7790ed51d3e3bc874e8d4f1de435347598ef21d623d4c7ab0f511d163d587448ec31ef43b047b18f961f223b8c7cb0ee11c463e587108f131f443c446938fa21a4a3b7c7d10edd1d763e8875c8e1f1f4438747058fa21c123d3c7a70f611da63d387688e1b1e9c386474d8f6a1d3237bc7b50ded1a8e3da86a28ecb1f143b2474b8f8a1d2a385c7c50e151bd63e286f4891f1f0c24746858f861a123a9c7c30ea5191e3eb86468f1b1f4c323478b8faa191a3c4c7cf0c8d123e3c4848e8dab1e3424746d38f16123a0e0c6d303811b4636a81c08d9b1b440e046938d9a0702008c69300211a3e34780108d17) (ReplayFast.packedGroup 6 0x121a003c69b056a00044d48baf1882001c37e8e930432099c1b44baf87ca30942d1828f1e820cb24d4c2dd0ca20c5432e82af1882186c615860115fd1cfe6038119194a0cca2ccc21b09160a3a243c28f20fa1c020c8c9a903220a94620436984b6300a0c8c9a91822121c5e7819121922f8401e83150536044c8458c250b3630d42df8ebd0e621ae409d8139053a078c2cc8c0c8323422c612859b09463b04601819118762ebc1c283831862306c04c851f084e0f0439f8368832306445d7d0d3175d06460c88baf85462f820c8d08b184a166c64d87b30b8204c42518ec118060a5c254820b0d3608540eb81c9062e18dc618829d181a099c0608baf00822ecc0c8824102ee26525d7c69b1d82300c133803d063e08040158049175e026434786fa986b326c3d94c179d1e0872243c9a9090e12fc608448793520c546088c410b560a6c153811317c200f425a84bb090e1a6c10082a1186a2f3c61d8c0d18f6300c7ea86af0706306c04c8685009601445d98355182d3f5609c8ca582f630aa4d4c9a90986130465c82a1054e31cc5f6803b194a418c36f86b7027205ec64f49a99f8226a27e3c3351dbb3b1c29d4ebb8096414a652c11321a916662dc908b051a0c5417182e515ca2bac0ce83f1088e06cc360870f060e412c2cc85c099371cbc75e49a985462f645f689a918c231ec7608cb30a262ffc64ac57f192926a634d803b2116326c10886dd0f4e1b7c35b86d70ea61cf408d820104ce1bec64689a90b363aec2e083c1089a0e0465249a9854a32e23dac2e105ca26a2345c03f0d161ed2760c317216d33462ff85be999b099c6304c7b862e149c85b4bff841e2fc676e853a978b2f143cc4bb98af613c23c8c4cf17f51a6e5dc87910d3612dc5ff909f17e2322426782110db21a2464a8bfb8b0213c25f8cbb90f221a6c25b82110f221a6c25b868a97731e4434d84b717e22ee439c8bc58dc2083a5dccbff0d361e440188bc5006e00fc000909f19122f641c18c8d177232525f8c69b0f2212dc1078791007e1b6c3cf87910d3612dc6598ec10a3614648674bb987260d0a34dcbb90f221a6c01f8cac97731a6c3c8820d0dbe1cbc5dc869b21952ee619a8cac8f231e445dc90d718211e466088bff0f221a6c61a857d09620c5418b8057046e13345f4c4f1179b1e5c397832c975f0e0460d479197721a6c5ff909f186a305c61d84cf175e30441c184b51836307c1c987910b021a1c3c784f0975f2ee45e78039182100b65d78033005a2f625d7cbc100722eba5e4c4cf09e12ef67e3853a97732ee460847358e6a0d9a5dcc69b17fe432c61a83350e521a248624bb185060a144d5469b97fe0c5418b8f2309be08f411d8237009233345d88bb3181a2f847ea817721a601b434d86b502712ec66668bff062a0c5c26f823700923c8c11d823d1792083436f8bb90d3a2ec45f4909717f52ee65ff8ccd062a0c5c7918bb9177a130c11e8bc909be08dc02486df17821a7485c4bbd862a0c5c791823b047a2ef463d8ed720c52ee618a8bff062e3c8c11e8ccd17922ee41084bc980763f545d84bb9979233345ff8315062e137c11b801f1e4608ec11e86df0d6e2fc45de8bb100762ee45e68bf582f604e25dcc119023633445dc4bf197fe333436f869d18f60c5418b8fd509be08dc024909f21822fc407f8bf49f7f046c09c4c7b862a0c5c7918fd509be08dc024823b18f601aa666cfbf21b613045e4cbff062a0c5c26f823700923c8c11d8bc90062084436f869d00d601b463d817f01fe33325e4c31517fe0c5c791823d179a08ec5de86010ca219742dc861b213e19840ed865103920ea40878593179214344ae505582fe415286dcfbf17fe0c5418b84df046e0124791823d18222ecc25f90d7066a1cc434f806b01fe307a7dfcfbf055e32e27dfd0d909860c545ff83171e4608f486b8fbea1b30abc62050d7807e00cc5d950d58236334618a908b053616ac66850d38232046c603908b184943460488093219f31848598c8c9df300cc19a8ef900d531ee07f8c7aa19b1a7c0364bf180d601c4026817717e142fe02690bea197432c25b84b51821432e65684c31869432618a81230535431e14282831581431684f8c17099e13c42c08c1ea187013403650c1807605dc82950bf81ea01aa85ec5a9024a0f9479250bb809a42e60bb806ca16f027c12c50b5812202d25e2d09f062a0c5c26684cf046e015c5e250b3862e42c629880ab04b142be0188778a0eb41d43eb50ad9fb213c2855c51f06cd3f56018802f17c11c267ea8708a15310745c550a189664282853c68d0e6d3f6e25b897b9fb61de24b7c41b083a25ba4b9c97311e610644bd50a588c6034c0e050a391c20b844724eb182323ac2850c59d2121427e18a8317213b13a403182369897142430b4bff97fe312a84dc0fb0169426636b86df0db61ccc353879f06ce02d41d8853a97ff3f0c5ff509782fe01b284ac4b71f81424e2bd853aa12317f42df508f956a0b8c4d5508d8b52174a845c315211304b42da829a9f4702bc7d15087841a420405a508596860b8c577508389623b0278ec51b1e39420635186daa0ff00fc3458778a0fb1cbc19a4eb182723ac43bc507b807604e475882108333021c0cc50798b4604741df5077842216fc83ac7a70db941ce2ce85be8807106c2015071861e))) (q (q (ReplayFast.packedGroup 6 0x11a47ac8c4d09d613cc5fc84b5007a0cd4394868918a632c487044f388d611a47ac8c53189a13cc874849b09d604c44bd86fd17a6300462d90b9007e15ec64d8c5089e743a424f846908d631742598c4f09e63d6462b8c4d0bfa3da46004c6588ca11ac8648b8113d2020c7764c4f88d2119c2cd859d178e3bec87244f3983207fc627805718ba12cc87484a1093e127424d8cb109d613cc873897b17f22f4c0218ec121722f1c65f8325091e147c632809f0056048c66390e4a1cf439c60c44f38f1e12cc6588c570bfa13ca874d0c121d23062875c6d7041d43a625b90c120fe322a5fac11b17e9331e10290b7197e0c8c10786d7091e146412f8cc6a1cf00ec6588cc1179f12dc5e790e0a1cb11a423590e48d6303fc77c46998d321ac2869c03b027132c68699095196143966368f59188d2f1e234846b18aa3d646614bb788d211ac5e38f59176d3da601f8f6897a711a42358bd2a1b308e47964cb188d211ac86c473f84061cfa37ecbf912f630e466686fd184e2f441c18385183a305461984b519620cb237ed0e521ce2fe461c84b7199a434c64e8c4d055a31d41538c6b0b46047415a828f0dfa1bfc74986dd043e000410850e788d611a47ac8356a1cb425461c4ccd87ca3332870c4b717f542e6233846b01420df25fccbe3187242545f74be797f22f7c5f3500185820d5a665c6871dc12e765ce8a4692f725ec85b8ccb21c230146118c39182a400439886a9213703ec85a4eb387c23aca845c04b1d412e765ce844b17413d068568210999700dc61c84b712f6119c23590cf0dbe1a9c3978ccb0a4a0df419a808b21363262665c97b216e2f96057826292f742e45f28ccb12f600dc61c84b7219e1b7c3978f41066a422a4bdcc3907ce00dc25b897b066a1cc437090ce92f700dc25b90d3197a328c2fe897a9997332c870c0391829422e05781dd03963264086858121c1332e6658c15187212cc60e8093066a422c61150e387260d0a667cb1105062aea665d0b917ca333c86e8cca999f30540498c39096a4374667908b0669438607d8966a1bf0e4c1fb89daa1bb119423383e708b1436e1f18ccca1b313442678bf798023d6460c4be597de00e461c84b5066a1ca43448be517f62fda5f2c46908d613442678be51eb22fca86bd0d70bfe17f464150d799a6181464350d58d761d7420250d388d211ac26884cf085b31347ac8c8a885710b42158f1e98af11a42358c571eb2331262ec46908d631747ac8cc89d8311a42338ec0a19f12dc7614427884e26a2658c4270e4e1d4c4d482a7181130e661c8cb0a0fb1a3483e50c9a19211942348b7508322e02864c46508d240ee20e903aa18b0e4c5a44c399f8630e21a1c05109ae0d0a3d5c41d16b11dce0f7867308e63d1c30545a18b363c22008c59d0d7212fc18f87ab023217042df81e3033e1684148828f089a10c40aa87730eee1c1c38b86d1207a00447e650a988ca11a4233841b2151430602c8efea0a300c482890c2a17302bc1c44b8389760cca51ec46508ce28f45be844b170542de233846b213302ac298837ca1171cc4354909aa0fb1cb41975037855606527f6c6b50e5a1c927f5cfc90c7527ee234846717bd27d616b82d9052a27be11484ac9317262c4fd89ef089e27d24fdc44b089a27ea7eac4bf06650c2e392830b0e613f1e3b287289f7b0ebc4b04faf9fda2eca7b3c28514f53d0632f864f0b213cd682880709e57099c10e4ec1824a0f7a75ed07d0f2d3336234846719993ace2d48f2a999b04941ec4bdf86563bea5e9cbdf1eb22f4a652ca3d146b112451a4c9b8a3231ee25d8fc68b43168431382909327081c121498b9316264c4c64c418cfa187a61dc2f105b130d67f584f0986312d44b9c60509e525be4b78972984b12cc8484c1f80a20872372c4df0dc9306e04985192131300e35a86a48eb31d643804bed9d6608425f0c5fd09d92f3e7ec82109767024c05a4baf812614641b346e5859608d2185c6b902710c0e7878f76860317d481b42c186a601641af42bf806e00c466d421b886e3cd209dc67b08e902565d9800703221a6c6348bd917da086c15a82bf058231cc372826119662f8401d819118d204645ec825b18c2084436f86b7027604e40f186db0dee1b743d386d70222146c5d5869b04020c2c18b859d052217043eb8301060618d45d781b3012a215c3608faf050d1b962608be0843700ec08c869b179e086a2ccc4c10b3a084414781110dad086e2cc86d704221214240828f0dca086a2ccce8f022216625f0c2ab19712f3e12d8ccc809f013c6304bb39f86001a29fc53f04212ebe1478291056a0c040d98fbd0fa126a608e89a8974b130c01f82109353168c1e0473f84ce1bea381c17900d91bce261803f06691bc639187c0849b1e9c3d040958d360c2c136826f1e3d013e133869a800f06446088007181a301c15482ab17c231042ce84bf007a0c7c5e78ba50d36098412d8c3b1806146c13380950fae1bc408c869b06161ae43798703002204ec09c824d051e06740f18155009d025601e8f66809f1a4c36081b28023080404a804f00210da624984a30ba5001e5e780070976098461d4007980e1cfc5f0869b056a001c08e8c25183e0abc4d48c4105ba19440e483150cba0f8c618847d1856186c300846f1609001e5f08bcf000e436434d82b50b3a) (ReplayFast.packedGroup 6 0x940a6518b838a462a740ce8120d13aae225819f1d55460e22791832081477e22a8440937b105c4de51dd8c4646028edc3c10ea61a5a8ecc80f05c621a280fc209040e082c80f51d7852a059a625c64d0cb2312a8eac7470e41474e04391c6a3a305240c951cf85da46a28e6c4530881453e0e2841082cf0b5c16a816704651b368a786cca31707540864f479e8e462a8e5c3c5082147262e7861aa38f0bdc8e2c149032d43ee1de84028e030f241b5843e8c4710740f7845d0bba05541888671089e11cc3bf877b0d7a1c1c8388789030643ec81e8623026600bc148804b00d61a7438051c3840e082c16a51c189b214428dfc3472345439e2b490e6a37b19348ba51bb85f2171c82651b785d646da032c22300c946de11091b6a3730f242db5145a28a1eda8dbc29505a946d6326865905f2171c30c51b386560c9c20651b184160cac2da84ac8f8708843e151af8a1e187a8d6c29505ad46ae17080baa3530a547d8475d8eba1edc3055043842a410a8d3c209040e1e028d2ce8d0825468e1e2840ca3430f1475b519f878a0fa28cec1f908fd466e17b8248a3330bdc0438248a32f07a447d51958106042a8c9c445039a10527d3cfa7036146460ab8f82a31f08541214f799ef241a22a4c5010a91447617c911ca31b1774838518b883a19cc23b45498a9216328c4c16b05b5461e7e28f729e9f3d3c23a51858442090a8c1ceef08e52a8e20c8aa2a30305543388f732066160435f87bf017545fe8ba8966a2fb45d4596517b88a611e28bcc1c308812c1e17282df160d3b6676c8184a2ef113c773517588ae11e28b9c2eb048545c60aa90fa9f1319ec7c48774a2df176c202470983de40f420e8708899f133c7ed516d88322dca8b0d161179145ae2ee82e30c1545a633b858308ed3cd60188f34a2cf0d1c2b751658ba2132a8b1c6310f11182620e8673030a3aa430451618f1e457e7478c1ea2bb05ac16c4c17982e1b5a8adc51917fd456628d8e998a761e963cd87a50e7a1b8474c8210983f135c60f5157838a104a8aac1c50b251bd637a86d90421454e0f387d0a2a31dc438e5081806e02dc8408210a29f1c1c87d41b5889e3f3c77781b49deb3d6477a8274a29b2e7c4fe8b9588322e528a5c0ab071545265c28b2d05c22bf28a3c0830fa545163829042a28719d47c15141888e0e3a89fc919121e38f61d689169c6738f4719857d1c6144f602f8234a277268c54082df14c93e0e0f68f82a273268c557841b154144de1e3802aa25f44bc5c246d382321b4a89ac0630465448602f9120a267107447846e38dc613c2837c67503da41ba591cb23075e2cfa898c1ed0de30c74378860aa25f279c20e8b7ea25b11541e183e89adf15f47284d6d9ade35b26b8ce6b0afa39b26b7c5810afe35c26b6cd6f0afa35b2895c0fb1a3944a62ee81551e3d449e2a081de80ab015c02a82daa24b346c07a8ce8a24719cc0f7841d08ed3a467428358843b3a4410e5121859a08d2837d03d20de0c7288ec64d0cb21734282861899cf00bc67344878b3a046424347a9a23a1ea46ef511d8afa4472773cf571dce1dd288fc04d1df130ee1108c3a8177177430540b78176000c05b47a98afe373a3c0c0d904e9160e3c087a90b0544762c08dd0a2371224841511989a213c43c787971d1e1cbc74e8334a22f167408c8290a22b00e4889cc350669444626884f08173003c05c510f823233021d3cef5074d2ffe25e8bfe860700dc1814fffa0d63ffa830c56b20c13ad62548eb4a20317b48804cd1896633425dcc4b11771424e2589092a06b112481a4eb180763ac2820c1e9208143c626c90f09ddb112c776510d80760842618c4d11861442e01c83349d9b12c476650a58626429281fc44b207d089e0b382269877057c61d42bf807e0afa2d9c5ed0b653f3e0f48fce86630c7c19846fb84061bea3dec1ff0f791dd633d877498b313cc62c51098386073c08651078032006c7a551058122146c1275103897e0cd2880c4ab09523a34015834f082543fe1b780df0749406e2fa901aa1fb136426d8664a1f7177416250f9813e026c13c474588ea1d141cd50f78cb219542db8f4aa1eb0df41c350f38a520df2878c521098a12b202ec05d03bd089e11382d89a13034c2ad839c99bb342407f80fb19b9342668480f51a7543be268821c902f11ac06d81de902b205440b84aca1db079c0f881ed11b543a60fa81ed13f1288e874844b14520eb451150e9963e0eb459e50e78aca12b2872c45306d6402c23e81c3038e110c32a86eaa19316ac2e9500d88ce403285dc1fb021942b62e7861c9df70bec0ca4eed833e07a40d94e9b83ce3f4a663c2e105be27e2660c59d051d32fe3a983be994b0fdc83c4c5d823604646374c5b952a105c54b4c5788d2119c629c5a907bd2fb601d8bec98a32a1c54b83ad1531313e6528a3697ef2d3c5bf83af12cd13ce279833709d60d5a5e9c1190b3a3a6c8504bc7805e42ea279c4f30df91f56289837c8dfb11a42358bf689e71bf45e3832509e62edc018842d0faa1cc437087788dfb13cc5db803108d2119c275832b1df6439437e8c5d199a2fe4758817918ad1bf62798bb708d2119c1958efb21ca42bc36e87a70b3a12dc2df85fd18ad10b6234846b085913ce2798cc109e630642c08cb1096e42b410744f388d611a47ac8c0108d6)) (q (ReplayFast.packedGroup 6 0x287e8638b2d04fe2b424c2c63300d610143268953a2ea1ede4a489670502249a2c2cfc520dd11de0fa847680d72bbc319806b0f6e0bdc2c244a7894e254a2c2c5850c6601ac3dbc659167e1c26124824300ae2e7a304c7b7050a26122c2c5510c6601ac59b88df0b0a0bac16e841d08da287c38480ff0766182250fc7b7050a287a2c2c2eb11be107416e89330b0a24d42c087089267253c499892e8e1319cc8c38708966f18cc50c8aef80d63eca355c6ab02052ad614088f887bb04b41ee47b7956a2bba035c06b0f6e021c1208b371ebe057c8fe4b3780d61edc04382410c6614343f291c709b213ac32c8405166e085450c8659046e018c80c8763082e3c9e50c89711e4e2b041418b2c92e319cc2cf894912e20b848a291aa9e8f04c41584f27850a09fc0f88bb1156d256e5148951850628523dbc6330a1a2544326895b0f6d39ee8ab8592925b2d141418acc8f6f14343db892d129d1ede286864d0f6e45fa5d8c5dd05c21bc24a8c06b0c66196428687e5166e2544319850d11be28640358bb105ca0b8c55a8b069763143446f8405083a2d0e6d28fc31c452546319850d14321f940358659166e143420288df12a2107427585510b092cfe3f28b37a386030406391f6926b24d44b8c971127524f649e90a312a30b941718934927b254447982df12792ad61418ab493a7115c1c349978cea19c44a7458591be1614499894f11f624d48ee8952930b09fc55b49718502247a499c4a7050245dc48144a792660a044c0406b8a1a01ac253864d12b7256c8be864d04fe45d4568495b8c9a0a141418984894f129c3198a1900d61f9416e855105ee0bac46f841b0a0e24b44a7893b0ffe259c4b891ef0cea1774310898112b61f44231871b20e2250a496c64d12961ede326828122ea249a253c06b125a18cc50c82dd09d60bdc17588df094e0a0c13f8a2915de1edc3348b448f6f13ac05d89970f6e099c3878b451f9a2c42253c1eb0c6628644e98ac9094e2ada4e9c64d050a26168ba8ac0925b18cc035864d125a3d8446f492d8c66286403584eb02da0b74175892d130a253c49d91ef094d26163268281129745d44a4492d82da1616491892f123e2614253c5dd0de101ae253858509b214842b786330cb22864202806b082e107446f8ffd0ec710a42cfc94b125101ae2c2823f05ba01ac4e94405967e24b2035c5850fca1364290856f098a14d4275855103de01ac20284290b3e1d8c13f88850c422cb23b1c85f0c422b422cfc3b322d110a65a1828304fe2cda202c67303de39e42ed80ff1e8e182a035c58509b214842b784eb0aa22ec4189806b1296100e1a3835880d719cc0f7845d1cf2176c0ab84030c161efc3db87830ec61afc3c48473080a060c214859f009a04c408d91db00d52ec649188f922ee24ca253c4a70c6614344e94b3f967e0a148c94b4395860a1456a492d925a25e24a5c94b050225c259fcb3f04fe2b6a50cca1917622d0c13f8ade976339ec7934a19943225fa4e9c2f711bf274c5d888e50502237a8c9c283158d274e4e988f104fe26c26fac45507be0fba686cd0d050a0a0c563841d1595343650c841d125b24b4140894c943339ec4a846218cb246fc87344a78a1a196431091b302da08fc31986610cbe07f406080c706b20d1c1a784a70056039c74681270821188611f862092df05b44b7462182da188428689ad143118868f986210489286617582dd015e05b431985510a1a08ec50c8df51a1a15fc30480ff120625e44a79177130139b60e282d89beb392c73691ff1b95343668680ff1be9453632a86592325271e05e918a930f26241708986936b271c17089b4a04b4764170880a9ef3222c16f88728c6702148f646098eba287c0aa860922862cfa304c1550bba0c4422e81ef2066182435d86bd0f121dfc239863322862d125cac44f1ef12e46812871a961319e418e4add814e47d256bc03f0076359a50cca1923f5129e25084a70add2b4e33a831c93db04940a649afa29a26bc4f689f6935f107420d8b90935b26b456b8ad3135e27b620b89ec95af26b456e8b9523e126b656b8ad3135e105c4e7828113592b4e20e841b15a52b5e56e91f108322b5a571c4e106a5287e5778b09143e45dc5814a1995ba47e456e8a190cee2b8c5a392011625480e06d83a4a3f747ec5a1475d8ce619d459f44038bb61d7420146f18cea1bc24c2c28103da079c4c25201833a460a6facdd91cb6130c6fa406b80d600c40178d50a10b270417089d2960f2c1c84251318cea44c288fc4bb223d47fe25e8fc0a3fb017c5cf4e75878e10426b8cd710b0215fc73a4df59a1a37648458df4a3f72b7450c917717452b8e140917715c547e60fa81e903de26228fbc2271ac547d62958258a3e347c44fe51f3848a09241758b9e9433286451551f193aa0a044d951ef83ce07b44c78281130926be4fb89d1050226ba8d2d1b323490a6610584ad0532030a513c9d103c6289a8f2c5ab23c947ae104826295af2b5c1408b3895a747ac56951ed818a042a50cca190502291277cc4bb1df11d160698744a3d3195432c84a90b6e0f340154b9f8cc2195432f864d23d12b765cf8b4105022b728f5cb9105022cd204ec6610cbe026e04e809b03bd47a67948236a31b463438d51e7882e278a8f2d1b107dd44de1959136a3c705ac8d882daa3c3) (ReplayFast.packedGroup 6 0x68261bc4af186e118c22e92250659086e1f1821aa44b1ca43a592238afe0ed261bcfc3186e131461e4817820e205a910c0a1005532ee04f802a9887310c65d521f88c6117c28c8364a43b16041da4125824a00aa908c68108f1310e7e18c4284a31d3436d41a188c6117490840978e7a025c12881a10d093ee62d1828e9f1307d47c446cd822e045408c86cc8a8b15147dc5059a0b211ea90dc1f908f5486632683a8a24f17c42095077898241da2d8d1271d4516b62d885ad0cc9485e2f686650b621052908c6f324220ed237ac6f5050d485626f8234a4270eec908c74d0e55320e2d385a50cc91c0631587009903320c64081dea41f179c2f284aca41b143c17c82488c17176c20d860aa41717a430b52098bd2481e1a38ef1240b07541d44c418a1231028b7c157083645ba900c347205101c62f4841280df01c4000806ea3ff19fc23c4a57a3f6295c48c827f15011ede50f87b6a3fb14941be51fba3f60a141408906a3f72934141890ca3e741ac0158f5b00ae09ea8f8ca8312360a145575067840e09f2032c07500c9314e1f98c5307d51ab625484ab20ce00aa081c1f102061ab418e51ef85f63e7a8f3c6550c92163a279c4f31871478e0fc813d8cfe164a09bc13d000a04da291c4c50936148c7398510a3bb477433c8285123a41a448551dd950a29ac3359068a3b7280c5088281140d476608d81191c21138619384e0a39f09cc8be4b458cee19b45a251cb94b20a045414fdf89863f7a513c535144d26160f58984a38f17b48e5475d8ce21d728d6c5ef235946de2f791b6a2e30b8c8b851a38bda468a8dfc67f208946f62f791cea2bb17d48ae513589d244d22d9c1650b6510ae22f842a87f7117c1fd415182aa05428d5c14907e5138627084aca35319cc2394b7596ea2e028c9c4390351461e8f18eb6953f2aac54f841b134145fe1a3901aa28b45145bf517d80ae138a8b6c1cd0881332e6658726a2d300f401f8d4e8b8712fc01e85c2a2cf1d2c3ce853c94c30b845305157833e0674538410981b204228a2d16d13cd2cd659a8b409ef33de453f51439346266414089949547297c524828114c9267e55189a5082e267a551c41d1545160e33b858308e943c64ce8a9b083a2a5a531ca7f14c60b8455550ab813242aa2e1c5c30669428e76b820ca077046c1994e77896e39da812c01f04693f7e25d84b51bbd3f1625b84bd09863982271c4e304653e9e0198f089ef32aa41408a549ebf049c0d44f2785fe0a748c449b985c226e2774cd5102ee369276fcd6702ee388a740c03d1e110f762da83dc9a1b02448434cf78076338a663c4bd0421289e25d8dbc931b26345134a2185c62ba24c3c9871441289e8fc8a26930f0b944c34971998e25c417289be8b3f33dc2cf4b35966a106c4e84cf7a04a0b948ec42c98bc61c1c1644ccf824605325bacb75083227a24fac36b0749190e321830893cb40ec8f389e493df0bac8e189f482d70bac8e1816b22ba46b44f74b9f864e0d625c8c253017a098a4c6d1f903da079c4c64b3f818a0e2a59bc627033a2bba585c625033e11342184aef9f4e18fa510ca2105be2642573c0c521752b7609285b6932f3f3c76f8fcc92e3331c582470993920b7c573459f9ef2208a214ca0105be2c2a0c1c64d03063d84035854d0c66060c214865905e2470c3f2806b235243c48cc456f89c2459a214c6330ade101431981831432196417b870909d6021c8e38241042a2e7c031842920323c9a2b7c633080a18cc0c18a1900d6148432c82f70e1213ac26c856f010e167c8e38241042a2e7c031901912e110a620b901908511c2617b87088b3f105c7fe859e848f143412349538cc2197c295825915ba028c0ef492d9ebe0a14496406b80d6252e1318935a1620e2a0c1cfad03051bc669580f519ed1b562a691ea8c77165436a462380a2087a114d0b104c502ee27580ba830718cc46f81830c4618cc50c806b05d61bc47af822912b62c445968633143207ac3348ac90c761c543c186c5237a1012362c669083a3ba2114c2eb03d61f9432c82e504fe285c55e8ad10fa21c6c387904b04520a3409886c48de30a14496895b218e18cc0358a190ce207ac1428283157646f44a946c59d8a0b5c3b1814f08c21b120c1c63311be188c2538633130a28644cb82eb0306253c481892f12860b943e890270c75060e31989851432265c035864d126a1bc44a9818305ca252a378cab511f518ee0ce8627061e154432c904b1f9a0a341348ec505ae1d8c0a784610bb63c7a0c1c6590c6601ac50c82eb0306265c4c2893512a619344a542298cb20bac8e1904b1f9a0a3412582d50562098c11485d10b9214842564183926a189c4c289970fa21bc438f871b0e3a092c35e870f0f62098c8258535051a18ec76282d70b721d8c0a782b1083604c40c14953880a34342278b9508e614d43bd82630e1e3f7a49ac921127d188e31186331432237c304864d0aa22cdc0f585dd08ba19cc20e858512b624b422784730ef641c466746238c6619342a8862312a61012499ce811f991bc614087d112422e4447c4623894e237c4c28a190c120b8c20e89332302161431188fa8b0b177417186f109d60554171858522851826304893480d72bbc035498583da078c47d406b8c6601ac59f89849ebf24b413f8ae0967f193459bc40522ea)))) (q (q (q (ReplayFast.packedGroup 6 0x19041bd874916ca181c3dc87b10f7e1c040a58b6707d6111c31e47bf912e22543168441088e18f45b347498786116c2f4861320462e9c0e68ead0a5211120d2c46308ba0d440d28b4c8e03069c91541a588c21174231835116aa117c5ae83c3037e0d3c44b889506be1c040d381a50056010c450470188c21174231835116aa117c5ae83c30342225c44a81bf069a18b48ef46bf808248820dfc45d06a2118c2308b5506ca06fc2d485a508190dee16f8b20837f11741a884630342225c44a846116aa117c5ae836506b206fc0b0807f00e20dec2e941bf86a2118c22f845d16ba0d5c1ac806708c22d5480d8af509d60d942dc81b9037e19044ee87490e0217a45b286070f7e1afc5a68181078604c4450c45507d51c06231845d08c22d5422f870116b91d2617192228e0340bc5a641a186ca1324263870119aa32d40d08c3c8e0315fc1a883650992131c231845d0b1a2d8a1bad0050c790d461a888a30e020dd41a8846108ba402c22a8b708e0343941ba44158afe3fac569440988ae486a1bac35108be118422e837511462e2a1bac46106a21a0422f8409171a15fc1b283750992131c903437588c2117c45888b306a210542fb83750c9a0d942e9901108ae47848a69058882b0d44204845f08c211745c5867f171d1026451835086eb10241ba8414887b18f47e48ad2882b118422f83650b922dba1bac35106ca16a4326864b068e0dd2204c3650b520d44326864906d60e8c1cf86ea86eb10541d4435186ca1c041a885a906ea0d1c7fc437586ca0d4490f845f08ba0dac2e48b7686a31c041b28351098e3f821a8c701087a0dd43a4921f08b61174650835086eb0cac1948327191d0d468738351166618b425683750dd6076c2048664887b1d24380921f06ca117c22e843d16ed1d26380834708be117490f8ca716ee1c048d1921f0e02329c22f845d0e9222d446088c321ce0ea40ea836d11411d263a48364916b487c22e845f194e2304461870106ca22d48048ff9074616a48735009868e1c0245ac8b506c9329e380836b068e329a45ac4c9070d1c06914921f08ba11845b888b5116e117c5c5836524621c041b583870992439c804922ea463117c22e846117160dac22f845d08c22e2c1a48ca6a45f18b42568375088548a690f846108ba2dc422f84551715487e23c8457243e117c23090e516dd487e2c981c5038e3e4221ec3e10879481e2c08cd4a25b0dac1c34749898e0d5a292c1c70b2510263298409073d10f61a3920487970ca48a643778652132429243658e920ddc8bd843d06ee1d241b284630c9619248d983cb12ae44b423d81c3038a110c2208f3d079e223c914512d8e92114c1bb495788a2408c0e2847a91471934325920686a312742508351166510f61bb874908c611841e58b49163a114423c847b0d0207ec5ab828512ad0f2e1bb90e50e910dde896874908c211741bb83cb068e487c5b843cb86ee44b4230845d240a2dc490f874886ef44b43a4836508b6118422e832b245e0d6445188b516e20f2c1e490e707460ea41bb843d086e071c0ed805307e548be195912d0e920d94230845d068e0d2445a8b710c5a0f2487384ad06ea1bac0e784550885228e1e783c311462cca916c3471ffa19641d1522b834a00aa914c371095944b622e84630e9244b45a6522785f6065a912c2fb0c35488e546850f16c944b622e846308c244b45aa521f88aa0fa290ec46308ba2d321bdc3c3234640bc20786530be2073474684ad06f61112599d0e707460ea41ba81d51143449c256439f839e0e7c222474988c6117c230845d166622845c58b5d0e924816207840d03aa19641d448a188c2117c4508b3316de115c1f45167827a17a48a748a19142459a7e5cfcb0639459e5998411038a11ec2068457068e459a450c46308be192c32c84790b26071c45086eb1de3115c5a548a19666192c2c981c5081e0c9c23c85f10bda0d9422b845f22ce22848a64b3388c2481422f8ef1243a2dbc3408b8d1666115c23d81fb050a25b290ec45f08c245d45b752059de2118c22f9205068e2d2c2318ef1240a0d1c22f901103f6256458f91750d022d7e1428b5ea40b481480881c50826192c8ba520588c6117c90281c5038e104c32c83a9169548162c9864b0c9a104c9029166a3c3118c22f8461038a071c79e8b53069215a41d4516788c6117c5a54ef188ba117c460846316ba11845c5832b06ca1d245bb8621075207548938ef10cb217b41d1914d86da12b27fcc3a3074a196420ac1d50829329e1d183a50caa3fe2650c4551145323e8a683a28c5b18ac31684ac988715843754c3781b60ea2616c019004e0532609c01523c12f6e26d85ed09591d9e31b853c8ea3118c230845d16b247fc5aa45258a4a12b23a6c7650f5d1d26231845f08c211745c5834716b912be132909c876f007c0a643658e9a12bc1db836506fe323a1b2cc13098a0d9465743b78e9a12bc231845d196a0edc3a8874924451d46399921f0702323a1dbc4af196a2f6c60980fb08c611741db87510dc23dda3a6c4af18861d3465784c5196a329c31b846308ba15fc8b383b48e9b12bc621846308c2117465085fd083e1d9c3a6921c86cb118c22f845d0b020ed43a4874f0e661e5c1b2848921c112be61b8c43095e4894616846108ba17f41968fc7083d489661b81a18b02) (ReplayFast.packedGroup 6 0x31cc72786051c4131ce3a08c3318e61814647cfc31b4131ce3a083551f86373a3a0c3550b021d046d48fc31c4d1d062c0835518e636e41aa857f0b02398464783b101f60a0c69a83831c8e097c6ff90ab0e821bea647c3550b0215fc7308c8f1c8e0e0c69a80371a1a09746ff4c8f86aa16042bf8e61191e0d841c483550afe16041308e60991f0e141bf8d351c8e03ec01b8093210d31ce61986010b020d546398fc31bc23f0c1aa8581191e325401e82af1aa5328687c91f2992b160419787310d52325464fc261071132561c18d1f01f642d412e8d84991f3f0c1bf8dc7070a347c07d80391f5e0cba646c03d19133fb45fa4c739f861ea2634c039012202d435086a90e7a1cc4127848389060cd2630d1351d0a1b1c7628f5898670d546198dcb0b02375a619cc330b0230f67e18e5898673f0c72549df875e277a615c9a3083a2aa260bc1410329304620d81571db245ba601d1bf23c602225f2c56115c52f6606c827a978305845d5c5e908212e9e0f4844b08e92e3e10985111c692e2e0fd901096c719f42848f74863706fc90541d1862e07e46fc80a903a10af60af913c85773db409b426f8bea462210fc2551d49023e7bb86db0dee1b7c35386d71d1e12f401b80fb0afe420405a828905160dec005808d011e09bc0f3831b0912145c10f82bb057a3c7a5afc17f21852d7602590968a3b14747ac4b5784ca441259ec2351e46016c13c4a018b3641da0ccc1f902be0bc40cc49fd802a01047d249c9923a0a14542495b9206285c13f895a92ef25dc13f8b3c934b15f474c4959897a099c2bf9158903f00b47e18c2a8f7f0b943df4217822208042ce8119091e1a1410b8cc08bc311a47ee454993aa152447982850bbf27f47d689a48a9326442ef854913f9177e50085e113f2113c2ef80d904f2092c3368959139215fc49945498bbe036413c8549010a042c12f8faa8a932d5c0e28a0113aa17844fc85df01b209e4125827b21d219b4411881f04aa27247e6870f0e360c7416e87d3045a46b42a484ac96af28042f089f90bbe036413c824b13923f340ce87150d92043405790408bc3208447985df0bc227f4599c681163f15342c74ae781b242ec3408f85070a163a2efc9d50ac627f457385df104227e2573c28511e5208606c8ae68bbf28042b189fd0bbe23cc2f0c28513a9177e4d2856313fa15b44f083ad132225643c08fcf0efa1ec4361877b0cee118c2a88265104208844e189c90e1e113c313819d1f9a41c48348ecf2082177c2f08eb892b3092c4cb89c883a3074c0e881cf039a070c2c9847b0c96114c7af841091832c1c4fe41258086049231cc31102aa1b422ddc5bb0a7218e245ac5ef052a0b6a459c5eb0c3d22c608e8fb8914312dc107489189fa1414256488f871247f41c747bf85c62baa3dcc4c3096e389a3a8c49b092614423a4c49f092e1442377c20920cd147675b8e848a17406c89a915c89df0c5c34085630cc91056285867d05e6187a0c8c5eb05ad03e614982d2809f021c0cb402d882a0254154802d1966304425e80f9082a02540c88c6918c2146c027869b18e60ad410786d7055e1cf40888cb9049e003c660441581f200b45f2437b897a2fc47bb40f9982200b465983172162323428c8c9517fd00b634d825d18c2013c07c8bc1009609845ec802d082a304207cc0f904ba1a6c1308bd91822434401b837a81f31a6c10a8cad01f2090c1308bd921a209740278c611822433c36b873d049e123436e87a7055632e46128c9e81f303e41308bd881f31a6c656825d009e318407c8c8d0df61bbc39e8e930dae304474e877881f34344057869b195a13445d581db03920c5418b90b318c2013c5258a491822432c01b87790dae1b6439e8689049e14740868a4d120e47ec07c84ef14b60b8433a918d15a50dee1bd805106aa32221bdcc610d36013c1bd46418c8230ca126c5bf049a14ea322cc03027119067e18ca88b8b3fbc3e545a782360f062cd83c08b4b00fc01e8d48882b02441bdc37b0906120410ec21d049d0dee10883650dae122439e824e86cb305c108435180763d020dfc5cb0b8a12b20d3c2af206d06961528ec4834306841a8846308be069477881a68373058479d41a788c60d4422f81a1163e11ec23c81fb0d022d7c4ac41a583420d940d284970932132426381bf038607140fc837b08f2069c3258649088606e41e88413071e0d7c1a786be86f7114c0d041bf8342114c23d41a583420d940df849d034a07140fc8f3d037306841a883650b72191423181b90c82118458e8b5b13b62d2422884790ea21a04172841516ad06fe0d0835106ca118c23081bf0b4e16a41bd8b4908a245e423d437b86ca16942d485a7034210440e691cc837f06841a8836508c611840df837b11220f0c447437b88c2118c1b28351034206fc19581a5038618b4256837b08a240aa1bdc3650342174c33f917a837f06940e181a708a2174c8b38b48834f11043248478834b11ec09e84510ba50686230845d08c60d445aa8365034206fc1a681a5069e0d5490e846308be11745ae8897112a18b42308b550c8a06e432081a713ba17241bd41a78786225c44a85b91e2a17a45b281a70882111c1f3819716ce0b7421e8b20834f069c0a08f1286f711742318895112e12b42308b5508be2d741e18eb715ea13ac31685b90c8a)) (q (ReplayFast.packedGroup 6 0x3ec6944517977a13da1e0c0850106268a0b8c08f004a044c19b8c1b02e203ec61a8dbb1b6a35d426884f10f1e1e5c3cc87930ea61a9c3a786f90f3e02dc1dd83b90512420c766853d089e11c41c88d090a26145c6d78db70e860df43d88425086e18f41e08db2986b0cb464787291af61a248884c1b9b6235dc19684d1186905c60b8832d1b7635d468c84d109e21e3c39e8e8f1836096c6bf46bf8e822aba0b8c7290d1213c42688cb31af5023e0478171096a32b42c086bf19660cb235fc08f195a16040b884b5195e35ec26884f10f2e1cbc8858d210d7e361c1339118995f023c84a8170995b023c0b884b5195a41fc6e84cad896a15f484a8d7709a213c43c787970e7a3a3c3978c1b1b021afc8858d1a995713447a04c8f8afa12d4659910a989713942f4835282e3023c0b88def1ca213446258e010d7e34dc6dd90e11fb2433a625c08f02e237bc2688e5106aa099c6dd8fc521c21b863c787991d1e1b8474e82108d7f082402c8327008232ea0b8c171011e15f425883550b1a35d426884f10f2e1e4c3a7879f189608246d88db50d7e3b346d74c4b811e15f40b88d7509621344278878f0e7a3a3c6bf8c1b84ce146c877800b049d1afe6d88059064e1afc68c8ec90a7603ec6bf851307760ee4055846f072200ac6db837d0102115454c4171811e15f42588171172e08420b8c08f0afa12c401d820f0db21a2427b84f102e213446f58d570bfa0ab46f84b978db632b436c408f86aa0cdc5cb8fc518963f047278ded195632bc7308d3501f615fc04780371eee420436f86db18361d3c37b879f07720a24145853d1a1247548a94c4b86aa2e5c02c83270082323c01582091895323e04f8c4b9856393c6f68e6112b237fa615cfc51f812f9619880391fdd12be2578e6a972f0d542c68059064e36e43d48ddf1fbe0cb4395879f0a763b245f285191b0a01ec5cb8dc697cb0d546e78059064e14ec76485191b0a371c10480ab0d7e00ac68f808101f624625cbc209015600aa5c6c32704ee1b1c13a821f0cb22b8c4ad8f5a947f099c63445918cfa312c2c849ff8c960b6a3acc03921350a463ac8290931f12fc7b1421f8946087a4bbc327069a468425647418e8205c45e7898f12ee01fc041808700b2157c48c8a5713fe19342b68a8f147e3d845544a3f875e323a4ffc3271ffe04fc0ad8f3b032a2aa40e3841704f62a8474289f185263b124bbc35512ed25e68998978931f157c21e8bcf02e21d041aa8327131e264c12184e90bee3f0c6d28da90f8a44bc25a85c90ba212b41968547196636aa4c7c55f087a2f3c0b8874106aa30ac4bbce35212a36924adc327069a059420883d30959157e1aa8fb28a9737d41f9443d86aa016421e858d20b611fc34081c50b221964290855f17ca3eb42a58411011246c40219065220d10f65e78171087a3f0c6d2443d8e8205c45e7843d12ee0d547e18da906aa0164020844708f6041c0448993038e11e4326864b08da0c9c25a832d0e4e1ca439587330d121d2c3cf84f1091236841dd824312b647dc84e853b04f2097c6d5495b8116028487c8d9f12b640b449649778e8205c45e7843d06aa255c7e18da9096a0cb465983851b55255e7e18da68f8b36a42fe8dac887b0d54033843d08da404422b9175038e07ec1c4838f0c9619344ab87c51c7234bc71784b501f6484c1964957930227fc496841b04f22e5c1a380ab12ad1f168ba864d202207ec0e381e1066e1f141fa8c11131e237c226827b13e23e4c7ac47c5a02207ec8ba864d0f8a192c0e38957068e0dac51f844d1719255e8fe89571eb209ec3b147c5838e02ac1b9827912b611344bb8ad8887b2cb44f3841b03da2dcc5c3834d068e2d3c65a843d088e0e241c7847908f628e4325864d038a071c0fd844d08221edc5bc854f04f20f3c79c443d887a38e42fe8e3a887b118c33a830d08a628e45bc91530c4a1c84391843d0e3217e42fe87c50c8e0e547184cb5970e2cb433a88a90b7232d4223845316f2189421e4cb587120e3c23c847b06ee192c8a74bcf82e23f0c5e743778b520dda654c90d05c2242264ace6b222237ca5e7cbcf0c0a17fc64a8ca899671ca43958cad8d121e7c88d84f09953376c1578d50992b2f3c2ff860502e21d046ed82a51b260464302803d096a0cd439387310e52044437c868909e2122c268828f192a35e25e7c3551bae2f3c3008355054a37825e7c3551b2a05c41aa8bcf1bae354c653c03d023205ec1854bcf9bae18041578de0895f03ec6a143e58c9619642c8417186aa05c46dc835502e2396471386011cc60a941578e151ad204640bd803b1e1e418a0b8c3e51c4617f471582a5095d04560b8811521a512be257821507ca382471185fd1c5638843a083551b361ee41578d61007604643bc8bcf0dae122c088828f05664274132803b0dea41bc75844af87ca38841aa8de509a2366c3dc8bc521c10f9630283e51b690de61bc86ea87cb18142ff8e5d0e820d541f282a51c250f9625b86050bfe39747258327051a083c25786d70db61b6472a81110dee1a242d490e1099a122c2688deb040e325414781191ace0f9485e8ec515fa15142c64c9585660b8484e8265050d31ce1078c338db61b643cf868921c2122484944af823a083c36b86db02221bdc7dc82b305c20ad414384af1bd51d061aa8c330e82) (ReplayFast.packedGroup 6 0x36c0358d8506aa0164193808f042a13a477987cf05e6022400a82cf03fa16341c784571a5e2a621e0c45714f10b3e86c82cf22420c5c131825504e2473c0ef858d05de0aac0d484cb0c5a12b433285b70d0610e423d42f381b6361402c832700fe00ac1298262820701ac02c80410112040c0c2c4e905da4362081c06b00b2010404480db06aa163480a8d2f12320d542c6806705f62a3c06780af05ba2abc54086750205060654783af1551036e1aa8d2f06aa163406d80870106295a06dc06b01b6023c00b83550b1a016417981810112061455491bf05fd06161aa858d00d606044d1812105e6299416e833700ce061455084190f25061603580db06aa16340c082f3011e059417f8d43153106061aa858d010a237c1aa858d010a145c1e082f300d6036c047802505ba016403386090ec605541a380e70302061235dc90304fe285a0c2c4050d7607f40c246bb82ca10744d28a18830b10140b28469103e061480681270d7a2eac3bf8a192352448c3ae8f831445060603580db011e02141aa858d07821d8c179860902aa145c16e80670d7606040988816934b350c3db48178f6e1c161e38d6e8d7701ac06d808f010a0d542c683c10ec6059417986090d761c1440b8a190f6e45c41e38143051a1044097864b0386164a40bc2f900d50f0604282f300d60b741aa858d066e019c1fa83c111be182428b8793197619fc8ba87b68f27178c0ab8ed91f690f06042806b05ba0d542c6833700ce1e4a179c06b01b6023c16e83550b1a0cdc03383a70782021417987630f27286446f8c110a2f07b40f5894e878301ac06d808f074e0b741aa858d066e019c4d18aa102420bbc6088aae874f09bc0968eb6824307b454040db847244d2035c3550b1a0e9c06d8085182e0d5406d8243010e08840358d191c6501ae06d83550486088404383a70b1a2f3c28b806b0782059406d808706aa090c84f8085068e04841c7802504c609c412a837d201a114c0fe41218a2e0f0406d808706aa090c1108c2b04ca01ac1a383a70b1a0e0412d8121225e1bb623d8479038e193413c412182ca009425883c708220fac329812108820df428986ed1f820cb46d58cb31b511bb62588d9b1c52389c4d28df68a2f0e2c13283550962096c28b8fc11c3e38a47108e271bee1e9476645179b5635f46cf843d9d921bb437d43c1864e016406d80811b0a00ac12982298182098a06dc06b068e0e9c6c283550b1a016419380db226a14747428ec5025a1d048f8807b02532e4401540db80d60e9c1aa858d011e45746bf81650b1a020c3e98d7b1c662abc1e0841d198101ae1d38d8506aa163402c832701b61964571856d00d644d40478a57002e00940418fbb0a2d036e1d38d8506aa0164193843d011e090c00b802501b632e40418517062a3eec3c9816309ca04a41a99015102e08a265cc43d06aa090c1d3858d1afd036e21e808f004a005c1aa8243074e36142c68059064e036c1a984e51f76361c28bc58d0fa635ec719913881b7405437580db14ad10f67ac843d1d3e32e489a443d874e0d542c6843d0a2e35c435f45179eb210f489a86c70156145a6c3c0831aff1d048f8451780b213a41d38d8506aa16341938d2f155e44e455082bd082e2aa454c81411e7510f67ac8d8506aa01641938087010232e411086c70a2e02ac0158c2b1a3238cc1d383550b1a26bc21e8b85028635be22b83ea9a330e9c1aa858d0e8234bc4604c2b874e0d542c68d7118562f3e5e788c0997302141d383550b1a305e3a08a188a2f13a47ac86c7064e01640408d85015600ac1aa8517079a459479c4517874e0d542c687411a5e2e121d3c51706aa187460b84e91b0a0c9c89a83a70082098c12a81bf1afd299e46e8999050a268a1d3cc17226a0d545e68059197202247c6861d042a13cc74285eb09d236141938a671afe00ac75a8e8b0b96350c79c83a699730d5430e8c17179a3a1489a84e900b20c9c03f82bd05ea16ac7ff8123025a065428e81c70dd61b1c6bf85cb1e71305e02c83550486023c00b8c0306aa090c258858d1ade34640ea81c7064e36140478025002e32e41aa824300b2350c60b858d011235ec06c8f79183610648a14d6f864e36140478025002e32e41aa8243179a16346bf827b1ef2295c04191431af6106460d83c71add36161038027011d35fe1aa85170962163468cca991a321ea26bdc58d1ae244ec6154d6f82ca2eaa533c327002a009404784e9226a299c87c914b04f1350e2f48e74979b1964326861e86f3037c1bc451786aa350c28985f70962145c7e187a91ade2f3427b4d6f9bbe2f1676e832c8a2f12c46868517178a359e5ff8e608a2f12c46dd85171b71350e1aa824309d2264c30e83270b8e173425644b19f8a3f7c6dd84b11b712f165e284f69a5f1ea47e28d199f82343668685811add3436727857f1cc134266eb85ff1bb530ae7118c2b1b49335609f819499832aa454c9045078e192c2084cbb880a237c20c8762997317ac7dd4cb581f60dd2657c1c703291d5613d87550cb23c545714cad850a29e2647ceb7077a07b43e88a990e420fcc7f88719088e3fec5534c3585ba0bbc8df8aa31ef205540f784190bc643540c24c1b9542294c1408a7a953f0f1c1f7499f933e2a7a5deca590506246a3ccca79050229423c9c027004a005c7db47439c42))) (q (q (ReplayFast.packedGroup 6 0x1fc02c8355064e08241298e8900560bcc09f829885e70c5c02c875504f604ac32f8bcd031e077a14cc1c71df507be02c80b30116068c06d800106aa05b40448019086a196432685210c2e13242e384e081b700041aa80d901b609ec1bb865903a319342648616834702cc000835500ce0cdc52b80832286068c2908bcd0ade30d460d41a38166295c8df8f79034619b4041914303de0d54033833723b6113c0e88a81149a155c14c8c3514f60d1c53b83ad0e890a668568a7883a3022c52b8083228601ec059800106aa016419381d105ba0b7c30e8aa3099217ac16c915d05e60a648e18e8b06f20d4a0e8ca57237e3de4227866d03de14d419387d122ee3e2438e84190f62306c80e834d068e17a462880c52316408c8e3884702e1068e52d8ab105022a12090c91705062952059c08b0166020c0d1855f134604845578067066e2a041728c11154210cc17f826f053e0a840e844338abe068c35f439d883a0554171903281670e740d1808b00020d54219807f0a9a268c557891914ae405454780b309422aa2059c41d075e12bc72590950165128629a8a810cea284425081c704f609d4326824b08f229cc22389331561128623d8593088e193413b8ab1049624cc53944338346022c00080590112157c2198aa903f2295c2c9864d086b097413b44338116068c2af805901120e74000835508662464557884d064e10d420b8aa115320d340b091c702e110d62578d3b1c9612d401c8ebd192910ce04581a30abe24641d78a8f202a295a1f2d17711ed0e9e41d87df04fe20ca1cec26100010d464ca828311b9068e000808b06a20e741cb83e504ba01640d19015064e09d413b80dd0cb22b8c1d3802b00fe3c9a1f2c39d06a20f9417f807f01160e5c00080590a9e09745c643e58ae235fc1cec08b06a2000406d854f06ed0d462b8808b0002019c19b832714ae472c0419143073a1d0416e83511822306c1a6826f04160a540b8439d8ae2295c04191cb05fe1d021cbc83b050a1f7a1bbd01500b20c9c03d91a70f020364129827b005619644ad8ae286a3078c8ed42f3864e128427282d9138e3eea14cc2d505b20a648c542cf869a0a1e2fa9186834740548ae8ae306a609ec2728ff282e3153c2a384ac811705c4742820700b20c9c045807f05da068c1688d6283f73b9c48b408b8abe022a059d12b1b95022e000825d01160164044804102e23a1489a800106aa1b1c7ac80b30e823b148f882a50c3902ce89a86c70a3a3d6474284e9040e0b7429a832701662a642a78547095a0f3c447844714ce47744c287cd0e462c2453c41d195622a046478a10834705c4742808b040e0d5402c832700fe0bb417a87411ac60f948f8417180b213a474291350116081c0008355064e005406e8089237a0bb40b887410992187410391bd0a8a47c20b8c56b095a149c13c40b38a9e151c4bb408b80b2081c0008355064e03a4041807b010a44d474280d901b60314884918b021a07ec0b8802b1ffe094c32c86550ac615b40568f590346053454c851d0252081c27483771d0a022c16e82d720260f72045c51d1d0a0acc89a82650252074404580b31c5e39a47388e6f1de62f4c70d40b38b02381c6a28c691cbd022e0458c51050e06b401a80b30d4a1aa43d38731065e38847258e4f1ca63bcc8508e0e850f3a141598d2b1a7e350469d8ef317a6349a0e8c1d11a2635946348d5883a3160468a8d5b18d235a20d1c54f12ed061632485b682e30004042913502e209747c64171810a44d4103800101b619642b68f590a9e256a094c43708b103ce1bf83f281b714842938f8c80d719b42278932800301641938d8501b6000403d812901b6000406c8085010601ac6c2835500b203cc80a878104f62b8c12a8659074e256c17f81038b9a132a079c06b09d2436417780591dfe000404291211de6036c07980d9062e36141aa858d064e0314884810d0202098c09781fb04aa0aac26586830b5a12b2080c27304c503ce154806a800300041aa8d2e800301ac1548000811f14c421b837c8003023c1aa858d00d6000411c891901e6040402c84e921b2036c081838b00820bb4044410386aa163411c891909d243640d0805906c2040c7ac8a8f075e2aa40b8826300820e0490d808882e3094c138853103a20df4044845300820e3a081c3471f262a845538a73034618a40818777086610d422383bd07d62a62081ca73061e1b440ab82ed1345000604780db04ca01ac16e835509620cdc00081710962375c6ef8d531b7200f47828c9b0e621ca43958dc70df21d2c3cf8289050e14ec29e810101f603cc28a866f1a3e0e040818ddc800309947e080011ad2398472c803b0dea084436f86db0e9e1bdc3cf82890a7614f408080fb01e6146428a866f1a6a391c1c08e5f020711bc1da831d23aa0e72000cfc102062e5c10880010076355c26886e321dd040e6f781851ad5023e0358355011e08e46978102830b13441a8410381b609941aa84b102063f046f48e4f09a21b84278410386aa12c40b88dce811f0d540478d2f0205023e0358059011e005c0c2808882070b3c179810301b601ac16e83550b1a0cdc80a8919151e033c54081f115a61c843a3839708730d841c542f386aa16346978aae859f01ac02c808f002e040c16e83550b1a300c6978a81155245047c4408f8206) (ReplayFast.packedGroup 6 0x125c252849f0df2155c45e46f98656173c1f782a90c3a143c42245578b3e155c40a46298c5220aa37ac8a50832204a219c32b0b9e10ca350c32710261a843fa45578bee0c9c19491d306ae155c1c546e188ae227a0fbc327065207dc90187f683ef0a1437a88ba821307dc04181088d7b0c9c1ac83570a1e3cca350c08306b116961d682f111750fe622f81c10d9e1e2c3b883f88b43115c413455fa366192c193832b22aa103a1bccad308e90c06193832b095e1384180880b10e61074435845710d90a6e0f3819f036100a6312866f0c79006e2d2829b0546006c6cc8fc31c2d006e2d2829b06f2157c00d84a5093e052424b84a9102a167c151832b0052362c6928e11006e2802014c4bf0052166c2df8f090f5a001465f459f883a115c45b455f8536006c0a482a905461384193832b0602157c2cf8fc31b11157e270832706560c042cf8e0886f30a8c1548379064e00a41fb8d8d1c16386401f86010b4100a6195855e803700a400d83270656053415184af113e0de435083f70abd1a867e18d8c86f30c9c1958e1107ee383214dc5a51e7e0a6c15882dd104e22bc43b802303ce1f44813904a85373cfc1bc8813053a12a4014829b064e0ca4195830102be227c0ca81c303ee07e43fa88a5004611641428417088a22ac45685091e310de61bc88a5064e0cac35088ad0836227c8d9840f0c964552350c379114a0a742548029209a17ac14d45a5855e1692311c17b0665169615582a50656188c35083f70b4a362c6928d5d1c1200dc8ec8bf502f61abc3a983bf090a41ea2d2c6230b4a1af47e18d488d7b3f0c6448d888d430c9c7068d8d1abe382c2d284c31ee23c2c5fa4623865638442afcfc31b21155e2a6874889070e4c885873b175d10ce0a483ee86f73e1c2df400986f63f0c1938dc1065237146e5839306f6002407480c51a3a00e404980b50d421aa4399873109060d9a004c3271b820ca46e28dcb07260dec21987f30aae15c42a68dd90976146429d879b0f461ccc39780090669155e1938dc1065237146e58393113610d61428022886710d437a87e486f70dec1948e45064e390421984350aad10ce01183291c8a0c9c720843307f6155e41f83931c950dee6da83271c822e7c1bd8e23047208fc6f58e590046135c25b820f0dae1b647478689183e0a04278437b9b6a0ca47228b9f010a3eb401187e504ca155c6998037041a1b5c36f873d0d4e1bec1bd8dfd04ba396a2abc265173e021c16e832904c2096c72d8dfd0eae3fdc25e87a52106167c2878e5886f700dc28c837b050a2eca298c03109ae0d92268c66d230510fe2ab8555113a10d44324415897614ec76387ca8803194c324861a87ff135c3114023804622321fec083173d0fee19383292405008e011882487f30fe421843898a9a0e2a178c50906ad008e298847510b20c4c19483fd1116134433484150802220c37087890f8e008c0f287ef018a2cfc1c48535088e18fa011c87507fa222c3348531082a11d442c831309a2100444186e10f1a1c44825828d0c8e067435e832906561b440a7855f10fa055c0ac880f10d20fec43f8453087e194c7d882db05e2008a1fdc47510b20c4c1fe888b09a219a429884150802220c370864710ea067435e86d10abe21f43c58719064e113421883fb10f60ffc22b8e668dc3117c231887f21ca21e22afc14f0dc114c63138874880310541fe888b0cd2134422e81e9089e1004239877b20e221d220ac47510b20c9c19485510ab60e8c43c4401882e107443e84af101d0ff635e847510b20c4c298888308ba19b40f4844f09c221f42af887f033e189420083fb082a21e42ad878b07f20ff47578430882b11d4193832924060d5c28487e48803067c270887d03d2117423a8859062611cc755877b02ae05643b7880f10d210c42f591ef0802008c3c484150aae221a35ec47510b20c9c19480cd01a61fbc90188788abf21ec19584550d7914c629888870abe46fc3f7455f88ea218a298c5310abd1bd61938329072d11d623a888d10ea189c41286f5110e10d443c8821018a220c1d689970346092c29a82628deb11d441286f5110607a47c5824b111a03645b1888b1ed6203c362877b0e1e3f3443a46f58ac62b9a371c0af1fa51b86193832b081d1afe35f88d10cee235235fc6710ce6233235ec5cf07d11a961d783b3113518a620c88088a7b15647e744e18bd246ca268c327065617742ed8869060221f223ac4d1065214f4268854d088e10d443c87ef09a2054c44183af03e620943488667111a11d43be86c309c1157e194853d8a9a0e1a268c4d1065214f429883868a7b098419483890a63115c43d44d1910e1fbc21a887907620ca444181f3104a22342278fcf0efa1b0c27085350a620e24268903510fd14c61c285179c9a3f0c6e644e1889e0ca41c580af1fa621d2268c45510f512be193832b0943058420744358ada0c9c19480e5075510ce3f0827f106d0e5e2b083a286f3107420c8379115a17a444f4379883246cc44f43779f9a409c8a942f38afe265a14cc28514fd07be2e6861c83a3295413f8a7e8347113c06dc1e91ef5022e4268833050220ea000c0010a9a022a059c9c91561022e04580b30346036c179800106aa01640f78a6700fe0a6480a8c4b04ee07445c642f3872e213214cc08b0166068c06d81ef14ce)) (q (ReplayFast.packedGroup 6 0x1eae20c87aa874f037c071814085030e9c7d682808f9b400c7e947a588ae0fca3c9c41b23210b0e161904a874f02ec13283a68f1716940c9406193ca2dd202ec06100b91e0628184fb09591dfe33b8f8e8ebb0f241f44757842a3ca426f84f28eab0a9c16b474981c600aa3a3c2ed1fc51d161708ad28e83067c7bf84d30eee05ec7a644d3833e3dfc8a89152868b0ec471e43418c4a0d141a084d307261e343b88f968e77114423e81c5204513de26f8207098e18447568c830a5e12b227ac4f7090213d2381c02f0e0505c6043920c801300240b847238012405a10fc009043d0c6e004831a824b0024092470b801222420dfc009037d18b6004862c8e0300245ed46f980121c0237ac00923e51bbe004920e8dc300247dd454580121512362c00913dd05ae004816a8c43002431046bf8012439a35ec00921ed1a960048ffe81af002406b46a18012418233ec0091ac5050600481408ad700242b540538012014a061c009018518ce0048f4a8c53002475245e380123a2a2d2c0091d1116860048e8c8057002401544ad801212b22cfc57f1935162688480ac8b07002403d8ca1021910fe33e843e8abf12ac01382a90556152a24bc1e9092d117624a845c89a307a4268420585c60812241c4bb090501960708064885712ac21545578cfe45d223bc67b08ed13be23284ee81f3058c07c45518cf62d12270c1a1192d12be0d08c2088bf002413280bb1eb5004622f801089530c4489444a583d23d3a24bc66d172911d625591e888bb12748f24205883a46020a8c20502a1110e1729130886b12f43d2442b8bde3ad21cdc1e30d890e662f291ba860f1b1c77a4281860e02ec13f82810ffd0c1e05d87ed05062212045c0bb04ca022a05dc43508ea02ec8d384a5092e0ebc25487fe817711d421a80bb040e08248d3906b04ea1964064901f0fda1fac3f388050fb6189c0fa831108ba06747e7844f0ef63e243878693056e0c1a05dc399107610d41cc906b0cb2407c433843508ea0e6410482071dc6221433b80bb040e09044c9808700ce20347b9850f111102ee10382dd05ee0be44068889083a3dcc89180670efe09143dd80ba873311d421a8285092e12a442680cf03e6081c104906b04ea19642a88655039e075480f886f07320b7416f8241010e206a1ccc67b061a1dd47c48721088e1d1c1cd8399066e0d842098443117223142f181590855125e24b820704123b8c44c447588ea10d425488cb234e1fec14288808953081c1048ee2894b11d421a8497095212943fd44a988ea10d424b83b307622252252c3ad0fe1127e229837c892f03942b686ee88eb10d48358207041209d4222c1c720b910d621a8fad106510fe2848588886b215442f8285106618cc3f14029889a00a21f6c45707d910ce48d8913082e245a1fec4df047a3cb21fdc1e903ce07944a643f9952e282c53c917715390eae54c8cad12210de61d8828514ed0cae110917286531c2c36c43278bd60c0633f91ae85e31a4c36081ae83ef19b423941098d02163a00dcfc319d9002600d80088047255c712401b80360ca464f838680370c04178801b004623341fe84350ff9008e00d82f103ee042420b8023115610cc46a402380360c9c1ac8083010e008c14287e0803707dc084837900360caa1bcc1f702120c0440c841b11a2006e35e80c500350cae20b841910450bc619382f1064e0d5c286830103ee0424424841710a10c06180919d06f10c0618091e30e450c061d581f70212106c22b802311560a1435041f789c20c9c195840f03aa46cc32c864b00360e141ab83590b1e1d2411e808504f61f92084c109004506d63098356821322fc4148109094a127c24b84a907f220540f6801b015e0c9c19586e1116e0c040fb85cf11260fbc09885a5036904261fc8109113d0fe644f91d310890e260e68194860311b437a889e85eb3f1c19741098952125c252849f102a167c45e40db85fa013a00dc01b06520e2200dc327003604241ab401b887e0c0400d828d088e0c9c19488cd082e106445588d5103a115417a88d7105a231c438866d03d2067c312831102b20e2c1ac85350106200406d83f90d49036e31280da821310fc1fd810910b6111408580851091111614187fc821310fc1fd830108ea111408482850ff9111640c841b11a2143c42443fb8602006c14683fb086a19dc20c841708c2111c19383290fb2200c3fa82f508aa1fa440387dd0ff20c440ac85e303d218940cf84450fe60fe61d283a3019215441fc44458cee0eb42aa874487f713ac1808419087e111c193832907f60d641c580830a6a204431481e90b0510fe18086f9087e1c8c1d5443f8836115c4094379864e0de21d5c45711590de682d835906ae143479943018aae138425783010b4220bc404841d10550c0619391b30cb20ca4195840f03aa0eac0e68653088a0c0418885d5095e1384223855f0e821cec35f837911a2232444e88d911aa10fc22e8625075a1d163c58783174d0de60f1832706520eac188841d05c6230c44b88cd11a6117c0cf85550c4a44a43c480d30e360de442d473b895e0c9c195840f06b21cec1ab4741864e0ca440c881103d20d641ab838b09d614d42c1881d0e7714348c58f328b070eb42aa85828e4746fc35e46f9a33a127c19383290716478c1ac8357010e3cda2abc89f0952) (ReplayFast.packedGroup 6 0x32c422387eb100616544b980bf18721fa43cb87950e5e1e9c1968cd119790dee1c180bf17f20dec0bd8c2f06f602fc5fc838302f630e425b8fc119450e0e05f8c39017231d425a8fc1181d0dee05f837b17f21fdc23284670292262a1bdc0bf077e30e41c184b7221a41ec36f81130d6e315c1bd43bf817e30e41c184b70fee111c1df81311d620fc47e08584877f02fc5fc80bf18720e0c1df865b0172193c30c84b70fee11942338fc1197a17fc0a4899113e6112c4fc43bf817e30e41c184b7017231d43458c868707305405f8c39096a0cb405c8c0f0e521a2405f8c39070630c46174383817e13ca1bdd0d3054a31720e9cc271f7e2f8a05fc469017e074c1bd83bf06aa0a9c024838307d642f423785d10cae00fc379872702221a345e58bbb0b062eda346d0970465195e6518bc302fe00c403645d18d2e1a7c08887310de610b46358c9d0b070ad445843eb877e0d540e980bf07d611be6178c150dfa2ed4213c17f209d0fae1df82a700920d5405f88011f86328c82a8bc2877f074c6458fc318310dee0e980bf0fee111c234846718a6044c00f82a719162fcc1bd8cc4854f11a4235866283a702fc3fb80b9088e076423481cb0cb6119c0e989fb05ae0a9c0ca8c53022608cc1f58bef18d605ec1df82b5189a0ff45e18c1521a61a645e343eb846611a43fb844708ce0a9c6298113017e3f0c1bd8be2877f119423489bf0b0626f44e1437b82f60c2e01e830a854f08cc0e98ec10b2a333405f837b054e3f0c622437b83a6196c05c864f199a186c0ec89fb05ae0cdc05f8c6b197a18041ac80bf08ca32641fe846f189a0ad458242a78c0212fc1bd41d384661fdc22383eb07d202e40ec865b0eaa1fdc22383eb07d202fc0e983bf054e0ff42138c27182a30245da8ca5006641f2213c4271f863272213c42718d62f0c652817f009a00c4866875a884f00fc37987270e621d4c34f8ca516be2eea1dfcc551802313415386f3188e1c9c3a98ca483a71fdc22383e907d60cdc15381d31dc20efc12f87ef193a0ad41ff86e90e5e1bcc61343bf8fee111c1f583e9054e328c63882b5077e0cb43938e8f07fd0efe65184c3185d074e3fb844707d20fac343872703a6328c3798c2e83a71a1c39387370d1a0a9c19b81d30fde31ac637832d065e121400283be83a71ce434a82b507fd02fe05c81dd03b2072c0e98c81017e109c63386b11892195c2e88c7e8caf02e43588c49017e195c63a8ccd1d82321c25184bf065a1c9c39886870d5231f48718c79216e42e462f875917a91ac605c842703b2196c16b80bf066e202a213c65707071fdc223846908ce0e0a05fc6570fee02e4223846908ce02fc633838397be0a9c1f440bf817231d463b80bf06aa2efc63e84dd1dfe01241c18c7900660cbc39387530cae109c63f8ccd190e12fc358438381720e0c642875789761ac232bc7f70172111c234846708d6314c00f865718ee198e26e83528caf02e43fb8c7503a607740ec81cb19022fac39287310d721c9c343844707d627ec32d82d708d2119c6298025022600f432f864f08ca11ac32b83fd18fa223c624846f21c609ec63c90b70706317c642858f04ce15fc56d46578172074c0ee81d9039632043fe81388ba30fdc12f90a720f1160e05c87f70c9e196c8e44233985e3f0c65140b9901a11a405c8215040e1fdc22386630cae193c233858307e6314c3ab84f30ba2172400f823b1e8a151434882328b071fdc234846b01723d6422382ad028605243f5849d06ae11a42358f590cbe07740e5823b06b23d0c2c18f9c901b11a423580b91eb21fdc327865b0b9e185c177880b87fa0d62404ccb117c1201e7e18bc2857700f415d40b9855602e212fc3f71dc1043e6008c3f183230545e88c27185e0cc41fb8cca817f111c233846b09ba3bfc00e888e81731fdc22381dd0396097c05c810d021e02fc03983e90fd612ac0924803888e1fdc3f5859519a6328c3f98c2e8173201c05c865f03ba09ec401823f14ad200e401833706b1201e05c850d0a12097c40183370fee111c0ec865b07d20d644fd818d05b60bfa401c80318323324260868b1915200e05c84dd06aa3bfc0248801100630545e18c990982201607f8ea0900702e425f8fc309ba308c1aa8bb51dfe01243584801988a3f0c65e47c9828600aa3c7cc91216e318a2c0c59b0b3a1604613473f8a32146c60e90b71809097e3fb844707e502e661c87e90fee111c400825f017230545e8897b02621f241f8858193f6302205ccfc101722f7212fcc5918721fa4658844704be0e1c85b81ad0b0213c43cb872f065a305465b895918c5097e658825f070606b42c084f10f1e1e5c39e872f065a318c39f8c90835b32647e18c22817330e44bd8037035a433c36f8bed0d4e02e2400cc390fd231147e08cbc8fff13fc25647fd82f205ec5df47e18fc22d323fdc46508d21fe662d8a9a8fef28f423284670fee28d451b47f788ca119c227844d16ed1fd601d8fda8fe712fc7b447f180ee00aa3f7cc6f07ee31b23f6c1d90396184c0ca47eb87e63b041f447e9896612dc62247e78b3616743f2cc9d0b0b27ec635456983da16122b2c6590c9a15a42b287db0c35069615581a48fc715ac39147e1875e0ec45bf47df80823f9a3eec149244d1f6e2e685c709591f6689a901a8f9f1eac4f0841713b5))))) (q (q (q (ReplayFast.packedGroup 6 0x6341f78bef19320ef41c987e5192204641bf8233196e064c5ee41dd805e069c04380b708ca11ac54641a7816e02fc327846508d2196c23581a716aa277420d8b650c2e143c54641a7993202dc05f8cbd0fce00bc05c86410c9e119423381a7085a322c10090c100b20a9c2668785187212cc2fe88cf0b7e2e6c3d687af091e1a241b18809192215ec1bf8cb6834f02dc05f8cbd0fce00bc05c864108ca11a419b839306ae324485b837f18c632dc10184b90a36069c2fb860118ea08fc4cf41a7864216fc3d687b3091e1dac19c841e816f02fc65e87e7005e02e4320864f0cb602dc2fb861706aa322c64c81a7075a0e4c64890b706fe318c65b84b90a3609320d3c02f0c9e02fc32d861706aa322c30d85f7197a1f9c17783fd189a0d0c39b87a70b7e130460a40b7827200bc05c81d90396119c23581a706aa11bc6458c9908e2077404180b7064a105c1fb8b610292065416e8a3316da134c5924325827202fc65e80b908d2119c2358b5916a618040a48a2d16b60fbc1de84d3163902de05f8cbd0fce2ea405c864108d2116c23383ad075e0e4c64890b706fe08cc6318cb717ba080c25c851b0a761e6c3d187a10e7a1a1c24786a70f4e3c7426a833d067202dc2e0819d068225b20eecc990172190432f864f08ca11a40ee83ad072626bc7f48c9083bb11a423587ce834f02fc65e87e708d211ac61c84b30bfa16fc3d786891012069c0ee87ab13c107761d68c98834f02fc65e84b30bfa1f9c2df87af0d1220242b8802f08ca11ac041895d193104e605f802f0c9e1194234865b0272185c2134139993200bc1aa8c8b08de02fc65e87e701721904232846902720e4c64890b706fe318c65b82030a3612e40ee81a700c2279417785bf07fa1eb4626830389ae123a0eec0bf197a00bc327865b18ea186c3008c64834f02fc65e80b90c82322c09c839319220dfc65b84b904662f7485b8c630122146c101802f08ca11a40c68bef010600d40d38fbd16e1069e645846f017e32f43f383f706720cec36987e4827300bc327846508d2196c2358b49169a106420b89d9244a319205fc02f017219040ec8469039611ac7598c9d017e2f741198c910272069c19283551916328c1fb819507ce431464c41a7827205b405c86411d663274017818d182a2fbc08d803b21a61ad436e8485005e328c09c818d17de30540b680b90c823acc64e811b21a61abc3a98355191632941508c6a827302fc5ee8233192202e43208eb3193a00bc232846908d6328c0ee813906aa069c6458c9907ee0e4c3d58b54827304e46518c15017219041568bef00763acc64e811b187232c425b87f5042241ec36b841b05421d4c83c8c6a83bb04e41568bef0c260c0a09ccca318ea02e4320846508d204e403083e717de05ec0d38c39196207720d3c0bf17ba08cc64880b90c823acc64e802f08d211ac1aa8c8b21be326209cc0b90c82119423385cf08b102fe15581a7194602e43208eb3193a11ac017832506aa322c1fb846908ca04e464c83e717de00d405f8c7502f62fd44f589db0d660ebc35180b4864b069c65180b90c820f9c5f78c3919620aac63a81dd8c0a077209cc0b90c823acc64e81a707ce2fbc08d8035017e0c940ec81cb02da065409c86af0d6a30543a986dd03fe1a141c184858ef230e21c1c049194602e43208eb3193a00bc1aa8c8b194a01441c141a7834e2fbc05c90dd0c81069e65180b90c823acc64e802f08d204c4242835519160fdc0d386130fda31d40bd89e2834f328c23481d908ca072c0d38060890b328c017846508d20c0c213c061010e1fea181cc39196217dc0eec7f51829064e1818c14817f024c048878e805f07740178fc3194600bc0c980311f86428c5ae8b5f085900be05c8641005e2f8c86e8bb5185e064c62285810c023e9c60a402f976a30bc05c8641026200bc75989fb0d2e3112017cbb5032630bc0bf8c15005e04c461381d3023640ec21386af090a02fc65f43f1931e3022119c0b9070219020c9c19304650fae36c86891791064e0c981dd900e2ed20c9c5d10c32064c232846900c20bdc3fd41938ba2064c34a861907e20fac34c81dc87d70aac62241dd88ca11a40ee83ea87e307640e591d083271744154819283bb267c23284690cbe077411d850d0b09064e34685b90c32076423284690396064c1f846978d3e3022346c0b90c82436c34686970d3f2f8c60a8179131d1a5e34680b90c82436c34b869982f21a6234bc6970d333f0c5f746978982046483d468d93f60ef46048fc30fc91a2e24a85108c33193c32d82ef05f21a2c2dc86190c2e12142ca85810b3a166c27d868d0d2e05e42798699053a31ba34cc46908ce27ec1ef9025188d1a5e234846717cd1a3605c864121b60a7c637468b8d1a1a2c34ac2ad10011a3617c82fb02f21a3430988008d1b193c32d86170b9e2672345cbf90c262ff230cc5f70c31195e05c8641184e436c5f146199f4e3054018907689e700c475d43eb987213cc1f590ae8ba3303c7e18c748b0b09ec4d6446f863e0c8464543f187de01821c1cc6b070631321f5ced700d90efe02b838280db00c4025806c870708ec372437b91de23ac20b88f2817f309c1fb86fc817302e4157837a817302e405f8c3921ae1fdc2238383181e321c63a87eb0b2a1fca1c1c7f7017202fc61c90d70fd2) (q (ReplayFast.packedGroup 6 0x14241aa841f2316104c4cf8b428f5700041ab47a194d629741708a748f2b19bc7e547858f2a1e123cdd1c709591e5e3378feb0fa11e168f680830f0910462d084108d4718cc35147959f661e4611f91ec8f1f009c4ad46d5818a1b523c2c2ff0bc314247d9458784423d520d3c10b231604e416c82d30c96196426d841f04163a1c0d345438a12163205cc5e10171069e18a85870a86151429181a705b51dce28084ac8b2314242c846178ca6185a3b6c145027e00aa3b2c4bb17891d6e71487599f8636aa137c7d904dd1d560e680ad0bc51a6634c8a7e8e9b2a944d3841915591cfe3138a7088d311bc234869f807e345a0b2c1650d3d1ce62b1917c8e6f284c50282e1140d049e087812707dd1cd64cd8a9105ca29da399c37d08760e3a398cd791b8202646e2451f869e00aa1c9c41d0ee5026628f809907261cd487147258b4a00ac08781948dfb16746e946e994d22a141708ab28dcb143412446d38a460b5a35cc1d5195d1ad60ea854104f51ace15781968d63000480d83fc8d5f114c7d446ad87160e3c354c45321311a8e29984ac8d3f0f1c20745b3a202256c2d946999332106453d4697897e130c5138de283b307640ee83ee8d2b09cc120468d853a0aa40974685973a113c2248a408ce71964326861a8ccb049404a81268cbf1374893465b8cba075c20946178a661c022f3c6ef0c2d08de2f382368caf0dbc375464f8a4602e2322c05b0469120e00e84828c830b6414e82da8c27184c46e461985da3ec2309c2df121117c668d8fc31a610b360fe82ff059a02da241c013090517862f085f1095917ce2d286ac8ba341a480e8b0e890b12145a345bd91fe25244b2917712d516c64a4896905c224da26acaed09aa2d022d7c955075a259219fc4a3067d16b621b9098825304a41c5459b965a279c16f8afc8b0b2e045c4844f147516064b4841d12c9148e2f985ef09590dee4b7837a89ef04bc22f44d585c62742269c0a301cd12ce55c82df1365123e0e38fd6890b2bcc17189d68907007c37a44719506105c53d446f896a444a235c18f031202da234c4b52229119e175909c88cb2c9457482e31395116e091802a885b067c312837483b71be422041c98392076c086442781820e340558262883f192c32c858e87ef087c25643f1960e421446043e7964a0b7c57b42518afe03ec7bb82510775072e2bf915a837f1684207400f837e003a052c0a9014a072a1cec27f14a50c8e28c83230972166c7688eca806b00d43228bb2870b1a2427a438388f611e40e2905e86cf38840bd8d6486c7058c0974341827e051422f433f9e72149c1c5433d80be016c05b433b875a23ba19cc0e51e350cbe20e867322d63aa41ce40a7814e02da192c27323e90c0e181832502fe05e46a5432599ca05ec67043039dd233aa156c4bd041d0176545844915250046008805c854f00447f3424d80221f7a119c01109ed0806008921683bf00442d8409b8022026a0eec0110b5907660088c8283a7004429141cb80223afa0d6c01121f9069e00885ae824f004409340538022014a0c9c0111ce5047e0088eac821f004408f40b98022199205bc01103bd02d60ce862706e9024e4ce8a9708322a52007c6ef0c3500160078005016900be33f920a802302e4320802f016e06b40088193015e00e44bd8355034e024c29a8be31832436c2418f05183a043c39390b702721cf45ab8c048127069c61f81a7005e00440c9897b06aa02dc0d68039017219041bf8c19185e195c60e832f07ee024c1c987270d0e1ccc19f848906cd064e0c981a7016e072c25d80b90c820e1461f41cb816e072c61c8011065a1ca4344872d0f4e195c6588bf9185e25cc60782ad188a166c84841cb805e0d541198041002206b405b865f03960ff409c82b3183230745f18657065a0e4c39381110e6622c48558c09180a048c04f86f4839700bc1aa8c01183208cc0d680b7183a0cb476990e28327069c5e8401180221c9405b40118022064c2fb81cb0e521a240d680b7187232c425a8bfa83271ca434480b7032630e46588f20832700440c981cb8e621ae43938687034e02dc01e8131017219046228eb3184e074c0b68c2f005e0d5460c846508d2267c12f823d1801064e00887310d72069c05b803d017219046228eb30c26309c6178bf5181d00460ec81a70e521a240e58011016e12fc393831f005e16040ee8c3f0e7e064c11e8c0104020c0a0c9c0b7034e160474085f70b7211942348193185e309c4cf89fb02da0fc20eec0b7034e160474085f702221a1c0d6802f01721904232846908d60dfc2628c1d0726438c600820707fa08f426f8f4505662a245468545221e105c14a8c7083b31ca434481cb002202dc25f81ad0f2230e20e5c0b7097e06b401790c100b20a9c2668bfb187100465d680b70b721cb43d387310e4e044401e8cc50326330c4fd8c6d0b3a263c00890a91d01069e7e180b6832704c405c864108ca119c1de83ef08b104e602b823d1f3502fe1d98a8c816f328c05f8cbd0fce00bc05b81a702da01dc09c8c8b054e30e425985fd0b7e1d34211413983ba069c0b680b7017e32f43f3864f0cb6064c211876d0eca1ae43d785bd244a05b409c80b903b2119423481cb08ce2e4c5cd814907ee2fbc0ca82dd026e134c5a0419382da04e405f8cbd005e02e4320860118ea) (ReplayFast.packedGroup 6 0x22c33980f3237e01cc03d918b186e1e5403885e5235a186c1fe866717b20174049825d01d231443c9405d811606d412e8f79231646b404580e90a6a035c1b8837f0262164c1a887930e620eb402e45939ef226348ed874d089e455c59b8aef0c4a29c206bd18b235a035c0a1837081e70a041fc8009008603cc158455f8b8e00220dac4550eba002204cc2a1000206d404c445d94ae15ac1fcc1a70e461bd452b40998552026403d807300020a8404781c923160d5c0e9807108ba0a84000918b00e246fc16e809307f1117612e855f0f321e0204cc2a1011e0004177835707fa0262079c45d075502662a3828106ae1e0430a854f0dde295c16e829d04ba09d413b81c70caa164c2db83bd0756295c13a81d500e2299c4c2853507e603cc22a84470132197c34c8a670fbe2724142874112291f7e3a68741154d197e32f8a07050a23da3ccc3f307de0f341bf80d68f2b13ec00447939c96381469d8a3f1be50d4672b8fc31ba908164cf80bf068904861a88121040a24241418a488f0b440479e80088e7f28c448183af14851cc65088ab11552125c53943459c963f0c6e54181977a2aba05fd13f030244fc1a280be8e4b0f7c1f446b18d7e0ea2342c2e5155d197e5238a4314522c5c34287948ba7279c5c287251659136e33a86b08543023c15087ab09b61f4c2e984c523823cdc26f8bd92316197c5a189ad17161e6489c45d389b61f4c1508b43011e1eac79b84df098a47042e98a5704f6071c80883aa8ba7023c3d58f3709be13148e08a5704f6267c0ea865e89b7023c3d58f3709be136c26291c105420b640ea918b0e610f767428356845b08b425642cf85aa17bc2e942a1811e0bfc3d58f3709b6137c150918b0c810a8604787ab05fe131479b84df062a074c16784db093a4704391805514ae1ad482382a10a960eaa137ceb707ba09ba398c27b14ad1c963588b728e47005c79746d5a26a13a418345198a321d9202acf4300a91b3661e8dd680ab069c02180890b0e0a7c02a468588da1a12358c2e50f251a8e11e86b08d4341ac391421f8926087a0b5c5f502d51176251845c8cfb19c435046298ce218a22a2c1e91dd5057633e854480cb0574032467d8daa0a02338d1a7050117160408079010a0a04015446188c2403a101c0330b89025e101809683bf0c5c0ef45f386221b3221ec4bb08790b3e167901a8b7719c42dd41d38a42074a199d1c30cf9026604c8fc30be5023e2a6808e834f0054786409d89760cb4395879f1d923b2c70140999bfa39146f58e410132392a047c58d0a0213e4047807f00ee069c3c2809d031a063c0c483328be7360c3988dca8667035414080af012a026c01583330a6703542c4409f813e396a199d1e7055646ac1f78381079a096c1ba409d8f0a16340d38139011e01dc03f80d505020ccc0c58187027e00ac04e809b0ca2163a199c25b233a163428084f90a121ae4060833286e317241b8437581aa0a043514371856242241f74333815e025420f8f9f02da479c06a82810ae200ac392811303c2070c2f98633095a163c28985330cce0e041b8873f056216e41ba875b06661eb65ff8d9a86eb1ba4531873722ae113c1ba473f854a10b68d5858886673f0c25d83331a950dd6216873f06e91e1613181a712691cce1768f9e834f16341aa841f011e01dc03f850109f20354140856306721a94012815b034e0634399821f1dc63a8c25681cf052e04bc1ea837d0e73096c1c54733811e163420f81a705da0ff20d3c56300ee01fc35280d50502069c369c3fd093f3a8c0ebc3410d71069e012867c813f36d46f58e4b12b237f2047c1a701aa023c34091750b11023e2c68355013e142417f87d316860354140808f0082107c044801d234a267a047c09f04c6023c34092111d4e163c2ae838b0156127a047c58d0a120bfc3e98b43133e16341aa841f01aa104c20681cd038a07540eb82a71e3600541c5808f071d027e2c681a702720d54280841f01aa0a04369809f0d0211fc2c781c5116a18ca04fd01b05021ccc49a8041013e02242f1801f00aa22d4150829f0a961622399c31504c607f43208041039a0a9a369c58d062a04e428084f9083e035416c81cd038a09341538263067e27f20d3c58d06aa140427c8509083e479c06a828109de158c241833901120054020826304aa12b40d38ea303aa104c32082ff0fa62d0c166c10900c1069e24180890082098c12a8043002a0c5c1fe8271034e406c14a82b10b9201843ec8b42834f069c166458994f2244413f8a50834f1ccc1c5410987160df422a838e81ab153406281a71f0a1a0475381092176035459f845321e5069e06281a685a71b4c10382d281af00ac06b8588834f3ecc8f6854d034e1e148c587df083e0b6c16b84df22123e747c582530f5a47ac154873906c60d542809029095a0f541be8b3e8e731f7c8c58785083e069c16d84df0e723e747c5825300f61bd23efc0c5053a153410587852316042c20f858d05b204e402b8f8b04a601ec33e47d9953629e4172899c8f2329fc55582e513411b866d08fc31c41069e2a6858d0f2215340d34587a3861b820d3c0c50f0a16342c381a68f0b3eb43c247cf85ca0b844e244d592e213523d9ca9b14c229e23d7c34f226d1e16062878523d91eb612a8f8a8f0b1e142f091468f0b15347d98785232a))) (q (q (ReplayFast.packedGroup 6 0xeb447e45a1815a1682351ca39144a0a1447f46998bc60b6a346cb31170e0a144b543b780260eda345c2fb00a51a1601c8d1a8ccf376c7e18e5c8cbf1cfc48083b1145d197632986590cba02e2327c2ed00a50f761fe83dc8c3703542b88a0b108624444208a97153a3f44537461384fe280a100cb2b15f60b845c0416182c20802053c3811885028e05180a688e70e3c239838a8bfb0b8c57245d39a463f0c69c45ad95fe0b7c59745938c2624320fbc1f303ed161e28d834e8abf031c19945339a0203d469941fb83f62432297c987143626241718a2a8a5b146c63d452b83aa1d52123c033007e3392114c54d048e08a21fdc27f05c22922114c2290b190f5e3409174873b0e7453d422984520f3e0a9868108f2115c299434f897a2fc410842a7952a267420d8a9a84fb07741eb42298a0208a413e8413069e46f415380d50502035c7c0434f9d2208a6284834f045209f40cb813101aa107c7cf873714c61ba41fd844f0a8a1df43618f510f410d3e1148cf91bce012c295422984fa065c0a4813f028a035414082290cb21fe428083591e2a0d3c319802b079e1164213422984fa065c0a4813f028a035414087f90b1e192c45190191e2a0d3c015822904b603ca13ec50904f914ae7118e370eae38b2285ca8304fe296213ec0d50a560fe413e841f19ba1f4c28583588a5709f467c80d51c5a100e07f83e5922e24341f2891c84fb43c413e87d30806267a285c0c701820ccc03185868807142c2fa8563028e100c294c14b067b031c023427da1e213e428080d5050209f44cf8205078a12b4289833c853f406c14f440386660094352427d81aa09f44cf8403133e050c0a5828106b20d3c01580c109cf0e2c166c2cd071d0f2e2b186a084fb13e428080d50502267c13e84e70ac609ec10f83ca84fb267c27c850101aa0a042b884d9095a144c13e44e79332237413f8994867b15c419e44d98b92126e1e283ee88e70dac22c433d8eb61d943d6427d84fa1d9467d4329803e0cf2174c2e90652084222ec52f0c5d08d60b0901b224e08d2209c1c71ef9103e654891a881b35cc6ce825f1b45102e66c86f087f3237448d82e512190f8e26f8b3c879707543cd437d87de0fcc22a8bde803b007400f919300210cf600e81a906790dc629182d485eb0bd4210434982ce3c8a19fc4c70a21047e295852f023d0a9e89a8358853f44f4209427d9dfa33d2118c2311e6d09360a587c8846313741ac422f9dc235ca102ceb71d0a103420784e7227905a6285822f226a08c40b49126837f1afc1d1412788ae0e3a087c96111d2106c4b44107896e32aa082c2550a4503661b880d912fa0ec45b340d9875a0ecc4af40bd964e2cbc20d89cc811f1bf46c7407384fa01c62b68ae280bb273c20b89d480ab0d241e5405380a6017404780c5062e295a029c05d00a60314140405380ba0314029833f098e0174047804100aa171c22e405580ba010419f84c7011e01c422e405380ba014c08381c700ba01040448057011e295c12d827480a70174062805d067e014c28180bd011e010439182a700aa3cc41fc845d0cb2195433981a9053e46e202ac08f0756017402082a70e4602f41f9919307dd014e02e80bd067e023c1aa80410ea2014c0e281c7020e1c8c02a8f31037e01cc02e808f008245d432683f880e7017419f8355011e01c40e381070e460934102405580ba014c083808f075601740208053020e1c8c0e3833f011e01c405e835500ce0fcc1c083a50a961e9480d91a50cb20362029c33f00ba023c3a880bd06aa01040828127021e01cc02981cd1e6206fc02e80731e6240444cf808f00aa069e3e982ff1685049e02e80c5024e023c1d540d98dea0362093c05d020a02f4020812707e60fbc0399193054d02f605e81a6849b0e944fa83810e4906fe7c881bf07861e141f190f4818706441d989de80e701cc0614105839e0414126437193022e841d78b6a867f0174062833e86c700f47b7418188160d5a06cc0d903010cfe02e8041011201641ab433b8cfe22ca169c5290a5a064c3a842cd86fe115484c826285271154810422d9ca63f0c6e9419191e20cec4734121874a0e8c81481c703aa254a086c3150c9d03a63e28fc31c4e17f471540558086015432c83f881b302fc090836281af095411640998bd60cca045c49b09260cfa03dc9a30d0a2a0202ec08f00ba022c06b87ab0002196404c918b0826193482284d909d601ec03991eb0cb2098c4a5852b04a615b419980d90fb619ca06cc2cd0fa62e3a04cc08f034e295c2b685670131035e04780d7000230dc8c5807300f60d5c045805d00ce098c4a5824b04aa094c06c8bd90d4a043485d83fd0d460a4c0f0819105a60b34263821305621e440a1838f0aa2111c239877b0e1e03a47e190311cb615fc72540e99b9637642bf85d281af000402e808f034e035c52b408b80ba023c074826301160bbc4a5825504a61eac1fe9015013201ec8df80732212462c01581290d190d8e5328aa91ee6268a094c38f021204a2150c75106f903a6074805d129503a600080e905fe01ec039867105520a7402e91092052098c5c8802b06c603ce1c585ad071d03a600081a700ba023c06bc26304aa40a404cc1090755024e357838e80e31274345405d811e0a84045800106ae13ec2af82a100020d5c27d808f0132) (ReplayFast.packedGroup 6 0x2a4a011c013003e0d2a004c4c50046143c12e82810a9a151c2a780470dde09240408009044a1b1c5e6835720021e3c3914009898a008c287854d008e092404080790486098412e828101d2002430e8357093a16a484e8eb708560b040548f9481d31314011850f0a9a011c12480810486098412e8281001218741ab85ab0a56427206cd0ed131102b64dc89ca80471f9c26280ad010e1acc01140ad81b2008c2dc87e70a9a098429a80ad0c1e1d343ca898501f61a344a48797128102b601187e70159036601184c90fce153415786e1068a02b484680d91f860d9c3a640d99a9e36c46468dc8815b131414085c90013151c3f4800880471f9c2a684c504c209741408023010e065c788841323a609041ac813f028a018c01580ad06fe0dcc7ca921b0b5e1a8c28b40238fce15342628261050203b401186c50cce174c07d85470a9e24f4086816b00e1008e2a687e701da008c262826104ba0a0431480d90d8e089408681b50296135206cc54f0a8e1314130825d0502286446f86010bfe0b8c17286cd0c121cfc2f78523052a089c0e681c506e20ac41269011047a3e5466e80e080471f9c5a180ed03421534130879501f6008c47489691292259c4b581751281008e0768261098a1f9c3ca80fb1686153412e828101d21b1c11281b50012052c01180d88297115c8ba8e7f111d008e140865f06f61bd424d91c70046052c1bf85a082eb19a42fc8985061e189c584857720d903a62628b4305022864038879b01d213fc22b873081db1f9c2a684c504c2097414083450dc217c411686010e922864363810d0a9214842b783f1127a0f9c4c28175061e067431382850cd603b4231855503822bc478f87150572412a232c3f1127a0a141d884648c531f9c2a6860f898a0a043a087b70e9a04343df44c58fd6131427d87e704ba0a042a3800909f6142414086290fb619cc30746298fb619cc3f644c58fd6131412e854d0c511fb63f685ef07c51fb63f683e304f207548d647eda3ae3c8a3f5c7ab06bd1e5e31387968a5717ac295422589fe089412147e98e7e090c27483568fcf153402347a188660f923abc7a10ead134e13884d28fcb19fc30f47e18dde187c27d800e8fbf34cc7e18d1c8f93143c30e46af96a225a41d88b8487cf1abc1f3409985de026210fc671043d199604191ec8c9f0bac327445b8416116a2d9c28101aa22a2013c0270cc9125624a85b28c2f196430b4461862211823d6c5c506b116be5fb87ad0b5d1cfe26287fe8e6f193439146af85ca2882259c4b315950d2e1a580848b4307340ea85a0825b04b42da87368c533d14314465f8e7e197c1d9873f0d5e197a3d6c3b30fc1135626a893d07660fc23d0c0ff01f6337a295c52b05ad1e566948fc31a2d1e16110915c82cf12742f781668e6f117c2b582788dd70a0c49f46c59b5a3f0c715465d80fe1fc2293c64b0cb90b660f99196821b0b647fb9185200e194c32c85270a0e04322f1ca1d14760b8451245238a461b1216ccff70442094c12082d90102178a351c6a30dea1a32374c28512a11a2e5078a13082e2832071ce9f226a038a32bc6bf0dd515be5898b19050a2512290c90514560a1452243a7874e1baa247c2230f09060e11186a480b311e4247847a808f01642628047047e06048e08ef701060974307405980b20d5a0c0c2f90d15021637483a880e3286439b88de80b3011c0c080850a42196402380530472153c02c856f0f1e16f202cc085008e0164038804700a60be40c145bd81021714253c2530f250216023808301090f1610481d3213108c660989ed0821074e01586e90cad021604280470303021c0004085808e014c17c808481c303844a740858556011c029823905020cdc03382dd0552097413b88df14321edc4c283ef18221d8c0c083c481070214041805280d300c4034413d88c640e206ec92d094d011e8f682ab05020d7c118850f14ae0974130835f09f6143c06e84c5062e074c0048359027a47fc15483070386071c1bf8047015a16f2392c2ef1d0908c6130835f01ba08c411d825d0a8e1c9423c864d04ee0aa43d287b68e4b0d6411884ff0476131422b82a9008e1edc13b8793060e19643c747018e02406237ec0ff01f6336a06ec26101b918a68e0860f84ee295a2dec7010b650486858812088eb1e5427b40e18dfa253206ec10b08ea0d7c070860f01ba0974154804705020d7c2628a57043e18a4392835888eb038417780dd1d21038606e823106bd037615591ed06be143c12e835f0476131416e82f705520a7406e8683050213fc00487b709b226b440f818303b10376023827704ea18a427b879301ba038423a83d300c233742de479b880a286420e88de8e4b09d439280dd0b651e6668380f51a711e5631483cd0f27117c13a478584e61a923aecab31556113c509401b8036340a3abcd3d01ea342a3aad0ed15a51d364f388e9050a27323a4cba3168e0a144c1474192d22cbc1428b848e6f106c3b145e78cfe179a019c033007a3382101c00b04051cc68cf800888cf119c89a40e3874a0e8c07184e28e4b1b54314849d060d0f1679e83c5001113de13a81cf03aa13da32ac2770c5209d432c865508be048c56e472388be09e237ec3ad0766251a37ac44f089a2e6459d828512e91bc61d88b20832306444ee83b113ed1ba606f87488d5f)) (q (ReplayFast.packedGroup 6 0x7860f0864b04a109ce2708fc3095d094632482728407042c205879508ce2d0c1018fc31c52388425e857f04a23cd420e897e8407366c6d584bb04063be2235c4bd09b5119e67a8fc319c9117e332828108be094c2d280b6875719941d5446188c23eb452844618cca2b045688285124d0a4622782908863029409241db80560f440ed43c38a6a0a42178c4bd0a7d09161228467049105ce0b9817705e1001e003846a814b001c05240a3800e028a05cc007017109f6003827c8653001c194411f800e047a169c00705a5076600381d88023001c008409b800e026a0d6c0070359064e0038192816f001c05b4273a0460f0c8b64233800e09cc1194407989e40fc5be844f16ed0fee22781e91f9e3bbc7e94259800e028c12c43e7802a00940c14363802a0d8a1cac2e515a50b1e38f871b0e0e1c3c32182c6827b177409e42918efa1b0c3bd870f05223f4a007c61f0a0a003a1b1c025094d060e0c186a080fb30ec1108659048209ec07c807c8647113c7c442c58a1a4662148cfa31f9906ce02a8656834300742c4411d8a160fec23840efa33a06cc20480ef14720a1451240ef836610240778b31050a2e1a077c1b303ca478c2048665023a03bc5c28b2d0cd20c741d58199229103be0d9840907620a1458d840903660a140d0844d0c4a067c1b181f91d3e0d847cc87770ede1b2c3e39201164e19ac0f280ef036218fc09885750e8e0f9a0d0c1b308120e541d8843121ca0a14594411d836607941b186650502478c0fc840903421c7c390871b0ec21c1c3648323072a0ec4218902921ca3a7c2b6833716522dec1b7921b2402008c186844716de03bc2ed876d0e8e2be41708159058a1a4c20385a3135204740ce8290886310242188b4a872b10242188b7886471c743d887210e321c6c8f186650342067c312844d1f2e2c2c1b08e9f0d5e19a423088a7165a2d3c1868029072a40743c485d9064511861d88285163506ce204866502da23fc4b5843112c6252401a866512d606cc47f443188a6486a0d9c6651292079c8f187d1075606642d84035889a18940cf81e70e421b2438c829b03663e5c218811b00690f9e2308aea86c710241a4c6650f6d0c5e15c8d091b490c561118792856b0ad43df89bb05c2273215ac5ad13d107264f880e6815b0f9c05689e081b312f426440958a56261406c402d8cca00241314007800e025405781c90012025405783171295001e154800703920a8c34d86610ca20c5418b802d180e303415a8b1f0c110c7e26f8348842f081436a41e38b1a24620d5c4172351023601e831f0b3a046424383311faa0d8c31a86310e4e1cb40f181ab02221e9c887911720e605547e685dd0e261c54388870703821e34163808d0a2a085a25fc04d09ae3caa255c6390f8245aa1e5c3ab0796162224ac41b131d02260418088890f12e42e08f6506610c6e89a8f9b06b50b660eb827a8417128c105416184120c6a010c02102c107d63408ea680b7016c269412983ea199416c4093812604a21a5c4bf090d08c66168230841712ac24a412d841604b20b0c0130695035e10480d682bb15847a9922d068e3ff4451865b06da0584293815d0a02162a11bc67f0c3e0cec11b45778c0218f22b9c44f0adf3f3c0d189970efa14d412586c30dc6098a2a7c41f2031151e28387fe8a57078c0f281e711c914960e2841e8a47071475344c38b96140c30e44b7896e373c25a8db0896f12dc2618e4e8a434224158451f8c9e0ac226dc04d1d4113260bf81dc85af075416b864485ab3d6416a44c580ee1db224eca290dd223ea003c0af000e00b67e1802c88c708fc02944338452295a208c66514ad059e14a816687d7246c48b8433083a406446e43df8472014a1cdc64f21b10dfe132828886eb12dc1f590ae86e712dc82843718d4e3b521b3c6650011068e31381a2863715ac8fa4145828a147a160c24300a503be0dd80ef03650ae63e286050c023782116c97912fd089e113822c803b035400e41ef8fca07bc3774267858e085480a407d80fa117a116c347114614941d44227868e089632686591cf5087626084c31c5505d626b8174840f19bc31f41fb8a060c6a0f0c45107861cec23e865322f1077601890528173077405c83de838b035400441b589b6294a0c2c64b030905d613380510439056e0ad8cd482971a5c6de40e7840e018c015409fa36a447435f409d9b02099c6bb40478ae6458a013c55907350076154802704b600741768027050200242c6850109f20fbc04e807700fe011c1c5409d801216342868fa106b23a147518934803b00242c6850d050214042c882ff062a014c1ac802709f20fbc1f983d7067a07f400e8739008f3ce4055814a804f0a04004858d0a0214341f783f304c602bc04a817505da011c1ee8355031e062403b80411dc6026c0158027079a0e040df80e6808f0024140858d0a02098c057809502ea0bb48ce84f90a1a16448f383f3088e15c416e8fa106b23e0474280c7018211541c0878b06ea310c0f084d9008e10cc345915703661b0c38e81d10eea11c2023c34503f6027c0e8809d008d05d62c6850109f214348f383ef07e60a04029835907ae031c060838103fa0dd400e814b879a00aa0a2c025078e1042086c221202903860708b2307661bc2076c391076903a60c0835e808f0ebc5048a6d092e) (ReplayFast.packedGroup 6 0x14f4539407b834e01ec55041a795620b140eb8aa7089a284203dc2c5088e486c4d1855700f6035c540841b0bb6069c5a1864f1db6110a162ca110822115c3328919093202bc16244998cca24640f28499049640c43e68a728933115c37642c5a436014c3ab42b5849640c209dc1e7089604ea148c57104020a440cc83aa8523020c2b8820105ba1f6414882b501f217141b190c6856b08843db429192d223a4172894884030b143d982b50cca16c41488201143d0b1615a80870f650a46286919a8403178c15a86650b621ecc1628009229212641008291089e161459882e116010a460f28f07050a2cc41488b0c89331ecc16e82b5010e090411186650502013c3b68e7f1ec10db61b6849c892322845d290631ad10db61b686ba8883248455e827f128504167fa81051fed0ea634a8ff6832b01fc03b8665050216940928194872b067431384e0815302a41c543799bc63f0c7324337897a39da150c061168506a60d48010840f0acc74241b383661ac20b2c1650f59070e6e88fc31ca1008e0218022824f070c00483b3024e0d844e98298824f0ecc0938298828b11548964127801215c414080ef202245d42ab812713a6071c325864d01ae0304063820706f20a8419b814514ce0e548b78f66872b1d7c3b88285140e3e6454242a187520a841ab4379850a29f2103d0e506f1070e2b888f7121a24742488361040e115c077901122ea155c46e81c30c92035c1ca871f0e421d8438c8f99122a075c22090fb1225081e1b088f7123a15c405f891706d6113c1038914892300244e98491017d081e48688f7123a18947cc876f0f8e15fc10344919d3e295a241c5eb0b9e0bbc826442b8a9226ca1b7c36f0715104e17e87c883f712640fd431580260c52105c5ed0415071633c81c4807f00fc295439583da0e52010c01f00410d2e01e834a881712d45f440478af2011a201c4c30fc10fde33887e281c70dac07140d79506017c06b8a9a8407005c2c640d78a9a035448d850b07ae2aac33d81f10b1a284c00b8ab30eba29d416e801d0646189c0ce85b91969017e5578a83050a199448d40458b8e173433e401984f208a200ac043008a006400a80130eda0934154805f04920d9c131850f0dca080c120808b1f4a088415a405f808a0aa40098019002a093402186650012098c1d582290b1a4854280805f01ae3e6a1e3c90b14d60a1453943c5844209021d3c4f90ee500de1d3803f006e34c21d3c6851b61008e0418281004602240a083a68153415c05480b6839345740e491a487870f0c2a24385a40a18841e3808486f7071c90c4339870a1e7215ec17b20f506461fa84e2828302940a040d7a35a035a061c0c30321084e332874c8217042c109405f80be15042868279802e3e6a10dc23d00a5085e2bf8288842714342878009040502ee05d8278840b0dac916407da2922cb45c28a9905ba0b944f3807d143e259a019c03f0065078601e803b19cd075e22881e0839f033c25341c58cea19bc5d1412fa0ea1ef2096c4af0921017602e89af050a0dea090d029024103de2b1850d00a6120c29a801701aa0a0428084f901ee0efc14b83f681ef14341aa8563002e1ad40e2833900a613e4012818d073609ec771821f039e096c049812e802f005c772864b0ac6127c26f80f7028e04b47d840f78a1a005c07b8b63040a065c0a487b281ef03dc00b8ee50d02192c2868b6301aa075c1028413032e3a8c7c08e852032096c20581491cf90816369801683af005c772864b0ac6051c7d88f9f09be04b609681d70d723e04129825500fe158c0a380d5050210ac3b941d7808614fa096c563028e035414080170826065c7c082530ed903de2868ee501ee38b410980170d02158c06a828105b2075c26f82bd1f02095425691ad07fa100c67c40f7802e127c00b81d70ac603dc24180171dca192c7c0825307fa01fc19940f7802e14345b1856301aa104c7c0825304b633740cb8281081e051c3b6401781ee031c2b180f721f2005c2868ee50c962d8c0968b4281ef005c2868053038a2d8c06a8cdd07f233e46968e371c5a03dc6d2412d8fa6051c19940178a1a014c772864b04520d647428063025a094c2af850d00a608a4096827104a62d8c772868106b2018c74281c50ac60354140838f0716081433180610a0206cc21580170a51081610289f11d8a16d410d8437067a0f12096c50d00a608a41ac81c5042e3184280812d018e098a184c19d03821c54184431186220c341878ae489c7152c79244b39ac23f0c6a5437181fe3cd207bc0f7097a3b0c75086df00160dc216acec506a6139416a44af936a0b942fe44918e122c4a1ecc4b30f6a423a1c4cfe5095d07ee248849303f509f60e1838883a3074448b416387b22f7c13e801f02c6138c16d41db9eb2018c0ed453f82461a9229ac07f0d4908ae11580988a5314a4352452b806233da293cf5d08b1145625e81dc88d711ac68e8ceb1b6a37646e080f5223d11ae7e18d011cb614cc2358e408a0b1ab4131436d8dd22ad20dfc36d037d09ce06a82810c6502ee13280bb0ad5017659a805d0832107459c417384e605ca255c27309550236139808c808f09cc02344e184e63c7a26dc2730be512a613984a889a709cc83844af84e61b3a0e0c2730381129e1398692890f09cc368447184e6191a128c2730f11)))) (q (q (q (ReplayFast.packedGroup 6 0x36c41328e3f06ce394425e80031c4201a41ef823f1bd2393c686916080d338fc67f835b1e0608ec36b915f1bd1000e16e8db106ce394425e8057000e099471f825b1bf63fdc28d843500d233fc04b823d1bd2135c028817500060d9204bc3671ca2096c6fd851b2106393a034c3671ca2096c6fd851b05ba36c425e80af1c7e0c8464980670062013478181dd1d42092436b81eb01e2143c04b81730a5d015e06281571b6212f4003806904ca38fc3328281018213140208665050205b46b290630dae3a3c60f8de900ae00ac089907a80d30d9c728816d1c7e36c467f804d0a2900de15982cb221e383a003cdb1205234c401b806906ce0e3c1c58263213210ec1b38e512052099471f86651eee1b5c36f8e8f0d3a307c6f4805b000e08ec11c8e4f1a1a0dd467f40079c7e001c85f8cfe800f001c02940699b6234c471f806919fe013407a81991d4101a60be806901ae40a40298367071e0e2c13186a9213203cc22a84a118b6392a034c17d1b62388401b8d311c7e01a472784b70ef206be36c86891792069e1b38d0c80d30994332819904221b5c36f8e8f0d3a307c6f4823d044233fc02680f500d205b449e417d9b6200dc8148e3f0bee05f46d880370cca0a040d3836709f6140c24084d70716098c02280f3042237a484c8f390dde392436b8233084a18ac3a98e530b6e169c1518d64834f36c469881ff06421994287836709f62d8c2818e510716098c059807b097a3ddc79c85370c75066625e815682fb38fc2678e4e82d7052479a415982fa05ca0abc3671ca105260bf8e4a821b099433282811b6237a4710824106aa38fc60f86e71d1e1bfc36b90631aca005408681251c1e160c724413b88f20dec23d412383d2085208fc44115761bac2208b10821b048c22d80a30f2503ae4ae80c305c610745818af5076224e2067c47908f6192c736400f89fa183430882ab0412047c00740c580a60d62054c1bf0a8d027e0f08d4c80fb432416740458116098a017c5eb1e4500a607581ae801301ec5968029001219944b389e70b36031450f4029801205c403e40098cca259c0048b73005e2e142ed809f0e3e1c843838783008a00a406680cf08c101163328967147207945bf84170356111c0864029805e2e1404f872100122dcc014830d0cca259c51c81e503322bf40ac82b5038100be0b8802980522e1417c8029170a00245b98a390cca16cc5c3804522a62dfc38f87070a1e0cec0f787b715fa410c10f402993ce00245b9830d1472199433a809f0e3e1c843dd802f0c1613ac0ab4009861a19944b38a3903ca02a44f38029170a19d404f871f0e421c6c3dd86c90e1e2e1c15a802f02ae052409d8131036206bc22380af00120e3a0a4c4eb170a16e41b484c70c0e05ac57e413b947206ec158402f8cca259c51c81e5056a0bac57e8155036e0702014cb871472454c022871d16fe1ec433f850f005e16e4014917b16f102a605482fd0bd201141808b7e808b2e1c51c8045064502a651c8b85013e1c845b481f916fe02a45bc81a706462e1a054cb7f0f0619944b38a3903ca04ec225819f037a16ba04dc09b0151027e33a866512ce28e40f2831c808b2e1c332896708da16bc0f9809f0e4209fc3e8846107560b7407280450f91027e22787831eae199423685af0b6605248a2920900f6143c04f41498cca259c23685af0b660bec2b2820500422de40a480df0eda1ae2102c6c901f63bb20dec7830e3206ac5b98347245a12841b083bd085d069e33282050b5d04365bf866508ee16bc004810d225a2de2086c66512ce069c5c3407d8cca01f2067c66512ce06f4067810d169e2bf41008266844706741848fa3071108561e1849683770a348258b14836f2cb40db81bb12ce033423080cf169e2c5480a82150d8e092c111856d07ce032415985b305860b7403e859b008a1db41588521051a2f045c3904916e60b2438942c3858e1f445c341578e42259c0f8830d056a0b0c57e810d0382055c5b987850f6d043606680cf08c204345a742c38e3e1c1c8c7903c856b067458a41498cca3a0c15a40c58b660b74172807b170a0cac7fb91b704aa1c2a041c0830082014c14080c5027e062c0a4818701360b441e540c5818a014c041825b085a020c140805300820b0c06082d08587014c7718275068209861f983aa818b031c06080c50502014c168835504c2096c057838105860ccc771827504ee02cc32c864d1ec21ae480c834505ba06041e3807b0d161e8414283fb14fd0b0e223828100a60b441aa8a570586107c1cb873314ae019c1a983a1150a150c1cd866901ad0e8613f81f10c26293c5258fd3019e1aaa1cdc311140e2a142a18a4d14ee297c53581e51fa6035c2ad86270d821774128435394ae014c1a9827f14ee46741d781d086a7014c52783af233a2952161c28100a60b4452b841f0e660c441aa8397088e243447b8909120e242c48e890f03ce189c74d819d0cde034c2ad86c107121c3c16182508667014c3638ee304ee19347b080be85a3015c3b684df07fa015c1cd833305a2147a162c8f7122e113c48e42b5a3c616ba0fbc7af02c9004600883a106a501ee03d8a98834f11240fb407b9562199403d8aa9034e02fc004814514222a9c162871514ae0ad436342c58d921c647768f99015e10e20d3ca11156201ec554884f1096) (ReplayFast.packedGroup 6 0x1c6332807081bb199406e4361809a1c02042c04d0109074e02681d28187199406143538cca1d521a0c04d0bcd0936026824c867f19941f24055809a015219dc665081d0cde3328592821f199408743338cca0fe2198c04d0c2d0c8633285ae863f19942c440bf8cca02fa184c04d0fb50c1e026878085e719945334125809a0492173c66513910b8e026862c85af013437c42d18cca47ea167c6650c110b2e332893c859319943b142c78cca237a161c66508090af60268620856b199450c42a7809a1af2140c66512b907f633281fc84f3199447442678cca23c2015c04d00550976332891284b31994483424f8cca2422119c66511ed08c6332890c843319944a142158cca242a104c66511c5081e02684ac840b199449541ff8cca23e20f7c665123d07a6332892283c3199448741dd8cca24920dec66511e906ee3328910836f19944b541b18cca24da0d7c66512d1069e3328948834319944a741998cca245a0c1c66511b905f6332892882eb199449841738cca23ba0b5c66511c1055e33288f28293199448e41398cca240a08ec66511b50436332897e8203199449d40d98cca260206ac665125d031633288e48177199448a40b38cca23b2026c665050100be187804c801b00bc26f800c805f00bc18f409d9f6601ea023c0470ef61dfa04bc48917fd024e8ce80918a9a3eac029408b9f6615342b88093013a022c04880971ba237346748dd31d2e1d9c3d1872f2206000a04ec0970006096c2a685711ba2360428d87648127025c2a6809d012624d42a68262813b000c2a68dd1013a096c6c0851b0ae21054674409d9f6615342b8808b04b6000c04b8dd11b020e0407b8dc30272027421e408b8116025e7e1800281173ecc001854d0122066c28485710be237446e983310e561e7c764808b1b963684286860101ad022e6c08fb30a1a024c029818f0312022c12c40939f6602442a680d50502479c20f869104c601141c784ef04a60e9c00b801d012603942934093808a024c14e81848123153413182ab002e24d203ac5531d7101b622785770a8901ae54b8a87075e2442034c4c1066d0196179806a80a3007c03a81830d2a0c52026c19d0381012617c90ac808340547d240378cca02ca009c4df04f21442006c60d0b8e08cc16b80ba801702443479104800701040268003002e0aac00e81530016186a001c0410006392c1b3800b000233fc026826509ba003419f8db11ca6066c018821101ae1b5c3008e8f1c42004c6f4804b09e608640b682b305fd004e02080031c96002c26e800d067e394c0008cff1b62035c3008e2106ce066c01882110dae044439e804d00c63a1477982b3006e383c6b28599002a044c35280e700d20402006c04d001a012480a400d8bee0104001804d0cca0a040068663002600540248363043e082c3c040498bee36c4005800300f601243928e208093000c005800119fe0d9c72884bd0062084436e870d0dbe1a74725817f02d62d741428de9040e0b9a009c3f50006392c1b38e510016000467f8d6502f236c425e910d0dbe1dac210400d8092000c72583671ca2002c0008cff001a394c1558e2101b236c2006c0030016000467f8063009a004c00f879300920d9c72884b9001a36c2005c05100060104026835519fe002c71083670556066c6d88f030dbe1a7411d821f06c637a433282810a8e01b4725820b02f200546b24051809a01040058e21047637a41b382ab033636c4001835519fe012c26e8307001b0034750400b80060104026835519fe36c40cc800b0d8e05ac006c0f504b634c2005c003008201341aa8cff05ba01446d881991e061b5c39e8f590a0e05ac72580f5099234c4005800d00d201941058015057a3592032c003008201341aa8cff1b62066478186d70e7a099426e8665050219f425682710a26093c6fd4051800601041aa8240809b000c020835500821994001804d05ba0144286806511be474c3db4065809a052467f4051800244d4219404d9c9636c4710836700820aac0cd804d047e33fc78186df0d3a08ec6f4804b0e060aa46b2404d9c4201040018665000233fc026816d1c9605e46b2801514ae0aac1b3841f003a142411882a6809b36c41b382ab0336000c0008cff226a13cc6f440419f66069c0208d31009a393c25b807b1b62099486786db0db21bdc3448289222213c427a80f51bd213342fb8cff04424364710808707e101361b3894b00830d9c728825b1bf6146c6d88d0d17fd000e0208367000e000c332804114ae01040018665009a0aac0d0404d9c42000c1ac813906ce107c02080531f3e19947259019233a0744620811d07d5010671f8db1009a36c402080031c7e04e40cc8de9041e135c02886d71d1e3cac6fd825d00af096c49a404d9c9e12dc0d788a080830d9c7288e3f19fe01346d884bd008203d4750404186ce39446d884bd19fe00c410886df0d3a1b5c747835b1c7e34c412d8dfb097e37a411d8e2116be392a003cfb31a1a01ea001ce3f1b62015c001816d000e393c1b9808719fd001e02b8db104ca38fc0cc80071c4208ec11f8de919fe012c29840079b62015c0cc800300ca05b40038e3f05ba01048288cfe80d3099412980a100d101066d8819904ca19941408041047a37a41b184d700a216941b2810d0076062c6b240699bf61bec721400380ae)) (q (ReplayFast.packedGroup 6 0x22007c4670196000c0498d9b01b608f46f2811b06ce38a45a189591bee003c1a4901500b2072c3548e1e801f08f422b800f0812016403883550705046e08d845701b604ac1b3807907d2109c092412b8f4a046e06d80930692366c10e823d1bca09941aa8e1d183e3a3c87540db8126014c20483aa8197389c6cd83671c52000c3dc8c7281630994008409d84920272011c0db0019002e2278f070efa1ec4361877b0e1e1e1c1d9866d061e41a4825819d1fa6189c4cb80b10c7a16740a88023094e032c005410b85f20032079c347070901b6249806c803f007c18a405f801a017a071c3671b2d037e1b3847281a7042c124408d8972023204cc2eb078901868bf8060811f05dc83d40898bea0722036c4a3037d009e14082e5018500460088411004e29545268259001a035c8ce8995011603fc06f81b4804f004404782d1082220d44188259013202247e883af0026293a008c0890132009c008827f1509009e008828300f609fc41e8839004e07447e883af002629da013c011050601ec8ce8011001a035c141807b04fe20f441c8999063e009c1eb81d08023003406b80990462022404786750c4e00440cc806d01a6060c199841d067d01b60f386750ef61c6c3e3806d15a5004604c823103ce003406b8675011e0224208801101a61c6c56982dd0376024c8e240d3801a035c38780a7209617542ee828d0c32093a008c4110a9a07d40f080d30ab60b440f184eb013202240ce808f0c4e08c40f3800d01ae19d40c1833306a612a438f87210e36093c3dd90a5014e182c0a785d50022190489a84df053d037e340854d001a16348f3919d0b1e06b42ae82250a02006489a828705fd029e31383130e1e0944052c26b1f9902665018a0704fe08ca047ca8514b609fc0a4408994d6292c13f821480230e7412e400d8bc2104400682ab0bc200dc04c85e1011209842238011001a0d9c17782fb0302098c265809506ba09541a08e85202a01ec047839b017e15bc01640998bc2022413083ab07de003430a801101120d9c2f0838b05a610dc04c856d03260764317409986ce03cc1314011811200340c082ef053a096c06383591d0a087c27b879304ea09dc1af84fb060e0f4c09581c700210226154800d801a173c2f083aa808b023c03d400d801a1872012d029017d003600682a3004a096c00682a5004a19cc87c827707c6031c115402d85320662012c0250bc2489c000836704c60114814825302120eaa012c025012a178401b800d00f6023c044824b005902262f0839b0c4e01ec14683050e1e1c6c03283ab011208c40cc87d109060cda044c5e100f60a1453f848321120fb2012c2a5001b178400682b10b9e0eaa006c5e1002a009426385c7001a02941fb40258112005412d8025027e19cc39140258112096c00a80a7004a007c04c92150a061952053c0150e460534326856706d102261b38088814b050c1d5408984c6094c0448053027e0132044c2af002a178404483ab028619cc3504089855e098c12980150bc208ac04487dd0755023e1198285140d022690a826304aa0edc04481fd0cfe0da2044d2150652100418385e52371021604282ab0112000c3708fc3068a353c6538d8e81130a94042c089010a08fc0004089800602141b3819b22d20cd439386871f86374c6a78dbf011e02241fa8ee11aed023e001808506ce066c8b483350e5a1e9c39386871ba6353c6e58dbf011235dc12f8ee11b92023c1be83da811f374c0478d8f092a16fa044c003077e0ff46c782b3069502160018fc300061b848b48dd31a9e372c0bd8fd50c02044c08d8f0905ea37242ca819080470c4c06684868033143400c80530a1a005c0b4822880430e9c13c40198a0214342a6801702d20064114807706aa062c250901906c206541cb8257066100662a6819706aa153a009cfb3010a004c00c8197055602140108501002600647d081b280431584010808500320cf40e98033003a0b74009815d0a9a3eac8ce843f01160a5c2398ea704b606141ea840708b2008c3fc80ff067d02162a68fab0026467400c8fb306aa3c6c35c82ab003a020c23940139f66004c155801d0a9a10fc28682ff22fe0214044806108c60d6428084f9014a0e1c1b5840706a1029600e854d08b2149c17180e303aa0e7c75383db13fd0226908847f038e029a042c54d03ea004c2a682ab003a11ca009c5010a1a153421f85610042014c28680130451008e2a685711a1e33b42c38cf080330054044856100420dec06f8c430a9a1584010852301123eac00c837b004a1cdc04291350552029411440198a9a158401085231f560aa4340825b0b1a0064011847281130aa42b080210a9a3eac044854d1f561584010822904060c6a044c0430111027e14e82a6807f09c433e4033806600fc04f404d809a1972035c66500d508b6332822c874f19942c040eb8cca03aa054c04d0151047e332811e80bb199402e41f7809a07da162c66505890e863328464824f19940934105809a04120e4c04d03910e6e33283c6837f01340df4385809a0e120a0c04d02810e5e026843083b701340ed41d18cca07420d9c04d03650256332809482bb01340ae41e38cca078a1b6c66506d90dee026876c86eb013434c40b9809a02e21b9c6650f35038633280e086d30134201405b8cca016a1b2c66509a9) (ReplayFast.packedGroup 6 0x39e13290b0816f039c09c80b706ee03da06dc3a5088a0e8a062c08b008a156404f40b3806a26dc14280da8133017c20e819a80eb18945858f17077a16e41f7406580ca29fc1e0807b00ea049c53c40758a2e019453f8a8500be01ec223921b1332281c2268a7d14f2049c0eb8a7b08360d12032c07b04620ecc0f9805f107a29ac5428a0703463f3c3bd877d0d861ec4141844f0a7201d403280eb07f5002e0ce866b0766113c005403584f200d42e7819b05f21f2201ac1bd02ae031404a81130166047401a874522a605940cd816b05ba088404c80f90b79044e0b281bd022605cc08e845323fe0314092915305ba0ccc16587c3200e11f2092c71b0e1e044c0b98453023a08247e6824b0dd9044e23681131f26030a089d1f9023a15cc10440f383d639e407884aa8017002c09984a481d717642eb8eb880173c1c3be86c303e6002c09a8f5080eb1c3c33b8fd30c4e412c83484d3132e16ec78b859d00e9037e313830f08e201a438b82b7209502ae6ec8fc31cb50226000846680d307941ca4047a412228c0fd82bc807b03041b7403b9a423f0c69b402384ca008a013c4850f9e10a2011c2cb07b20a0c0d0401d86ce06440b4801d01d64594079401d86ce3adc04483e1084d003e00783670f52003c18b861d0002035c043801c801f0d9c0348001041e1b6434486dd0f4e3f0c00780231cc60d9c0008069041e1b743d386d90d123f0c00786011cb1008e000836700d2187406b8087003a35c46b6803b02f60ba41428156803b177c0bb918502b9003e00785ff1d2a3342007c36706f215f427a86051cb9000603380011f860d9c6d58067000202ac259803d001e07546d4400f801e345c00e8067000202ac259803d06ce36ac25d83350e561e7c393868706aa08f40428d9d1ae603042bf859f06861714004853b1b3e0e4414987d4801f00740438067000202ac259803d06ce36ac25d83350e521d2c3938e8f015e003c6d48355047a02142878d9d1ae615fc07d83ff01aa050c19783ba801f36ac2be800e803b014c0558023004e02ac02986b90f56131c0a9814f0039009e6d6805302da019c00080ab096600f41b38dab09760cd439486890e5a1da43d38c0b16860aec0138da9057230942e184230916165c31b84ed0af6011a013c0ab0966019c000805302da36b44c78d8906ce36ac25d903b1b4616d4013811300ee00f419a87270d0e0d546ce84e307ea08d411740ab81be014c03380011f8636840338001028212ec196872b0f3e1c9c3438079168615fc28c8ec903be367c6be8da901560d5411e812508190506033800106ce1d6206fc06700020d9c3ac82af00ce000425d832d0e5a1e9c1018dad1686037c15c90730546362206fc077010e0d9c6d0808301de0e2c0a080df0359080e0338fc3000101ce1ab83dd00e507d607781ac83ab15f40ea41e7852200220efc7650912102a0eac1d518f50766060837a825f0ce4841409d9c66027208cc637007604bc24682f081c304643114013802603820dbd04b1ea20a347a3402f836e00241428b3080531b240ce8029005d0756244846e83a70a1403d41d185ba47140068200804f019c259830b0001004e0098026804b004c01240eb802603aa08fc013023d0176009805c8013004c004407b802601ea0e6c01307410726009839a838b004c0e241c78026084a0dfc01306d900de0098036836b004c1b940e1802603820d9c01306c901c6009807081bb004c06e40c38026030a0d6c013064106a600983aa817f004c05f41a180260fc202fc01300bd066e00982f2832b004c3a84193802615420c8c013225d061600982ce8307004c1a4417780262c1a0b4c013135d059e00982c882cb004c163416380260b0a0aec0130569054e00991c082a3004c140414f80263d120a3c0130d05050e00982668273004c10c412b80262b2208dc013136104360098ace8203004c56a40f780260682073c0130271036e00989c081b3004c56f40d580260432065c013020102de00980d88147004c06a409f80262af2049c01315b5022e0098a1680d7004c55b405b80262182022c01310b900ae0098ae08043004c56c401d84f6004200dc1a9005500660098044802f060430e40139f66036c1558013003a467401040138a1214047d6801905560bfc00e80130d0248440a9845304de2ccc2928163013d004e0fe801905563eb4284801d00a6153417f801704c60a74154833d002607340ea81df0021004e2928013002e153416d80a300b60c9405b801b071a4264858814705ad006e7d6845905ae051c00840198026005c2a6838b00360b3428480930031006e28485010116004c7d687d30196054c0b382731665005e7d980db1f66005c7d682ab0105005e00d919d002e0aac00e80218026022c7d6806a8037005c7d68fb30a120a741ac82ff05560074009808b0a4a0304063825b06ea039c28e86d5226a0f440a98459080e0d4400d80ff0041032e1998791075e1cd200cc0190541005e7d68011002e3eca049cfad079d00e6287800c801f36ac0078469091231ea007c0390d3d000623380cb001e024404380030022000407b80248123024c5a1800306ce38a4029857f0e86143c048822c812702440608b4306aa000c04983671c52014c2bf850f02ca26ba049c09301b7143400b801081270d9c71480030afe))) (q (q (ReplayFast.packedGroup 6 0xc4233803b00721bcc0018d0519e6336c2bf86fd069e001406a828b091a0b84147403186ce01140188021041a1b7c34e8fc3015638a40bf804100dd011602282650062331c36d86f71f86000c07f8216808b3f0c0018021000e09040188cc70dbe1d3c01d835900c6427416a839101fe15fc1dc404181fe070a019c021000e0922010cfc30066000c1558367000e0084682823b1bde012c0a58804806700841b380071a0a00c4022820c80430aa40038033198e1b7c39786f300060aac01d8041000e33cc0108033198e1b743d38d070b3a1f5c6818381039633f2020c041000e00cc66386df0e5e12f43e540418082011c0bc84bd06e2000a023c2eb05ee0be400180ff0afe00d407b80d50ad2032a022c6db0dee0d9c003835b0006343412280ff06fd010625e80410476355c84580ff000501060208d6880433f0c1b382630496001c00186fd0afe0082020c0070066331c36c8689000615ec04b8bb880770a8c152803a807b131c01c814e80770a747e18007032e00ec01e800d04b601047fb8164808342241f781c6807b00f42338d0102f6338a01dc29d1f860d9c0a580070066084436f86b7032e010401e80350a6603d407e879901e200ec6888bd71a5204640478137022a045c1c440418296001c0198211000e341466d86db0dee1b7c353800307163c0484d86fd19de039c144403d9dfa3b7a007c6050afa04ba003c007001e004e0c5813f030e0d9c04d804c801f0034003807906ce3f0c012800f047e3434004400f80ce02240038043001a0d9c03c8013004a333c0a6846d1f86000c007803d04360d5407c81cd2052060a01ecfc3000612c41ab8d0d041e068436f82d50e9e03b2007c039001e08dc1214013800e0aa4003800d00f200947e18003000e003400e806701123f0c1b3802b002606cc11e80610962396c6398e58804b0d9c12680c1007a139a00ec2af0f91001e7e18007003a0bdc03d8367004a343200ecfc3001a001c1b3802509221b7c3a7823903023434001801d008211b41da83910a0a03042e2804500b2115c004404580e21c140c14041804a001c1b38fc3001a08e4001801d1a1a0d5c0c0819102d2459426c8347069a030c0a88207083a087c0b1401d803a3962007c35706ce040c1808399001e312a00ecad71cb637ac2bd8106801f015474f4007800e009400781f90372013c03f807704fa1ae40ad87470022117c039400f804a124436c86890dbe1d3c00380670112003c160846d06ce3f0c0208357000634340d083b5072206947ac40079f8600941b3801d010e001a00ec02509223f0c0338089001e0034040804506ce000c686801d1cb230cc72d4045804a0b0424886d90d12003c020c5f71f860d9c1ab84e91a1a0c2427a85131acd00ae1b380670112004c0d9803d01f21712012c025001a08fc01c802b056200b611f806701120d54042802d0f4a079a016c507002606cc14a80a880570094015802d0072003411e823f010a010407c8355002643fc2e24041810a0094015802d007206ca016c00d047e3f0c048402b804a00341b384c7007208f411f8067010a0d5404480298052073406d813b21fe01b41c080408053033c22b807c804b021c0428355002203bc012402185ba02da006c00d002200ac0a4819b00ca035c172802103da01ec1b38053046606a43e887210e3a1b2438c87b10052115c4e9917506b202ec1c780590142192487280c703b500ae0e980648043019403d800d03a600b404c8333067d002e0108461001600ac56181d7158a115c566812b03d2285422682270a2e0ec455f402b8016118422b8021159a04ac0f483670aae486c5658a151356106c1a88345089a0ec45628145157d002e0058ac700430084022802b00690116092818280430374022812302c600841428461008a05d4172802103fe454c390871d0d921c643d88049083600a40234049808a05d417280110ad22d0c17581ee808f05f40eb8204808b0044287804908c100ae14280208053113414d813100e90086015808b023a046c051804500d60b7c0108093018a0c8c0239176804300a408e811b008a01ac16f91530e36055405181f1061a004417c80d908c20084080841b0ad1008605181d7044e0084086819f039d00a608e811b008a01ac16f91530e42055405181f10112028c5a181790052027a022c0b5023a046c008805b008a019c90680d905ca1b8205ac2eb002101160058093023a046c022801080b7002c049811d0236028c00880ff008b0bac008808905ca0c9c06c400b81ba048c0c9811f002204a400580a3008a016c045853d033a113c089850f1fc203ec08084d1016a10642dc84130235002e094811f0c4e004408283b3050a214c42b8a150016113c7e789ab0ef61df417e870f0d861ec40db85b91e2d0416094811f06ce00440ff8573026600d428781051ae104ce0b88010808f118402384190201011e0238112824b474c008412381ba03140ba81e9023a00d4172841d22ee07fa08ec11d0021031606286e9011504768e98460818b113c2368011018a0b7417b81b5024645dc55d40c582ba113c0f9811d0766044c07f805b02560224170806b22fe059c06281aa823b113c2b7811e82270ecc08941058146047420c810502f904761d683b303b9044e1d7810c80eb113403a4105808e1182075c3a90209) (ReplayFast.packedGroup 5 0x674079400f80120a140d781b1021e2ec2003c36700060aac00282eb06220bdc04a850f04760b7427583f3088e001c039808f00ee01f404c80a302aa177400786690c4e0e4c053822300ea1b043e3826d01a203342288fd30ba22f94033400f838a0c74053871a800f000c15583ef06ce001414e82f70a0e13fc287823b014201fc10384d9079a0f243d2833d03fa0174048801b04b611aa002c00d1f420b7400380b1000a01aa003c2ed1d21000e0548003000e03a400e800c800f000c00c90ad015201141b3809d0962040c006920d002e171c1528007006e096c01f803300aa012428d800e807f071c004817b1ae100de1b3826300f600fa00cc10b000700dc16e8019009a000c039404d806e0064026836700ee01cc17280a300b235c402a86cd01ee05bc30185fb019a0c4c04a8099033a070438a808f014a01a202cc17b0c0a00ca026c019233202c200cc03706ce013400c803705ba466402f8003855e000a00cc03706ce0064026c00d010234bc0d04019806e0b741b3919900ca074c18c80190676078c0af82e71e760b1410a81990376049c2b7403786ce00dc04e40458486003201bc2a9006e0d9c6978008806f0aac1b3804500b20fcc0268d71015614641c0803680b301141f780a906be1e9406380c100a607dc02e404586ce4594054826300b602ac054836722ca098c02d824b053a013402c87df00aa0114046866680b70fbc1f987a508aa051c02e809709362a7c030805b02c2117405c403b812603fc07d803a815346643f5409d80020272005c0eb0015015e1328056807f00fc005405180a2002a051c265023d000e0018316803f007c00540a186c6002a04fc2d90015026613281be812f09940da409380064492038c26500e1024623a800a811f099406e408b891e002a044c00306050206195800a80ff087c005407d84ca061203dc265030501de132816480eb09940b1407384ca0572037c67d001501b6814800a80d709d40054067800635d2031c0031b35018612a800a80b7094c0054059800630a202ac0031aa101360018db48097000c6be40498006351a023c00319d501160018d928083000c6c1403b8006335a01bc0031b8900ce0018d528063039400540118442002a003c0031bb2038c6dd80e11aa9000e1b38007000600440068021a38a06a2008c003001a0b74010825b05da0bec06b807b00ca19e40088037003207240e986c722a6093c0f0813d0e35008600182dd04c600161258065006e00641bb81c880070d9c003800300623f0c68284bd055a1b6c3cf825b19de3c04764400386ce001c01982bf041a1b6c37b86df0e5e1a9c36b81110042)) (q (ReplayFast.packedGroup 4 0x1c004800b8086001400080030072004c10d805300f200940a680f90401002600380050562000c01c8009010e00b2004c007000602141aa836700a6020c0778263024202fa003c007000a0a8c0058009001e09047a481d08017005c00a825b015e000c008800d0a0e001c15180050072002c762831300ee02640518071033a011c020826902b1005e00a825b0022003400380030072008c060801f049a080200ac011000600e400a836704c6000c0068507000a015c005401580760b2a008c00506ce1d6c0318247001a034c12d804b0dc215fc296400f800a4714010800f00f60014003801500a20762007c005000e008409f91c5002a0d9c131807b0115002600291c5000e005403d81a900a2076406940078006001401c8007032e02240cd80770856090400880b3038e177401a80950006131c002803906ce172403780c90062002429781a1004e04b4056866b0aaa037a004c4b30eb6018c26d8b82800f00140038241009e0ac404481c700ee0fbc0089088800f065c044819a800b00140c08003000a118c155818d010a06241b3818f013608fc1aa8195016201b40fa8083021100161548003000a141c27f850f04760b7427582f705d60254003800900f6071c050807f005e081c335833d0416003c5128b0d165e069c57580bd164e) (ReplayFast.packedGroup 1 0x70016001c00180850012131c002800106aa00e41b3800d010e08f4014802a801b001c0018009098e001401c803d00a6054c058809e8013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27337 : (runProg 6 (evenMask 217) (s27337,get4 s27337 0) p27337).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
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
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h24 h42 h82 h86 h88 h90 h94 h98 h100 h102 h104 h108
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u94 (R u90 (R u86 Z1531 86) 90) 94)
  have u96 := (R u94 (R u90 (R u86 Z1537 86) 90) 94)
  have u78 := (R u94 (R u90 (R u86 Z1543 86) 90) 94)
  have u126 := (R u94 (R u90 (R u86 Z1544 86) 90) 94)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27337 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4040,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5056 u126 126),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2205,(R Z6172 u82 82),Z2205,Z2205⟩,⟨Z3087,(R Z7451 u98 98),Z3087,Z3087⟩⟩,⟨⟨(R u100 Z183 100),(R Z4538 u96 96),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u24 Z1191 24),(R (R Z5265 u20 20) u96 96),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u49 Z2509 49),(R Z6474 u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u24 Z373 24),(R Z4764 u78 78),(R u24 Z373 24),(R u24 Z373 24)⟩,⟨Z1464,(R (R Z5637 u42 42) u126 126),Z1464,Z1464⟩,⟨(R u100 Z2685 100),(R (R Z6843 u98 98) u108 108),(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3560⟩,⟨⟨Z586,(R Z4902 u126 126),Z586,Z586⟩,⟨(R u102 Z1959 102),(R Z5848 u42 42),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u24 Z2878 24),(R (R Z7195 u82 82) u104 104),(R u24 Z2878 24),(R u24 Z2878 24)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4115,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z948,(R Z5125 u78 78),Z948,Z948⟩,⟨(R (R Z2266 u36 36) u42 42),(R (R Z6207 u82 82) u104 104),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R Z3123 u108 108),(R (R Z7645 u98 98) u104 104),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4654 u42 42),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1318 90),(R Z5300 u20 20),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u113 Z2533 113),(R (R Z6551 u98 98) u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3372⟩,⟨⟨(R u65 Z437 65),(R Z4801 u93 93),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5728 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2727 113),(R Z6915 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3618⟩,⟨⟨(R u15 Z630 15),(R Z4933 u20 20),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z2022,(R Z5870 u126 126),Z2022,Z2022⟩,⟨(R u49 Z2930 49),(R (R Z7231 u82 82) u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3814⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4225 u20 20) u42 42),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5184 u78 78),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2344,(R Z6230 u82 82),Z2344,Z2344⟩,⟨(R u63 Z3235 63),(R (R Z7736 u98 98) u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z4694,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1356,(R (R Z5457 u42 42) u96 96),Z1356,Z1356⟩,⟨(R u49 Z2550 49),(R Z6576 u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3451⟩,⟨⟨Z489,(R (R Z4842 u42 42) u93 93),Z489,Z489⟩,⟨(R Z1787 u36 36),(R Z5748 u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7021 u104 104),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3668⟩,⟨⟨(R u15 Z741 15),Z4988,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z2108 u42 42),(R Z5990 u98 98),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R (R Z2990 u26 26) u42 42),(R (R Z7260 u82 82) u108 108),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4359,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u94 (R u86 Z1122 86) 94),(R (R Z5240 u20 20) u42 42),(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6310 u98 98),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3261 127),(R Z7766 u98 98),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4738,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1401,(R Z5507 u126 126),Z1401,Z1401⟩,⟨(R u113 Z2632 113),(R Z6731 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3496⟩,⟨⟨(R u79 Z545 79),(R Z4883 u42 42),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1871,Z5830,Z1871,Z1871⟩,⟨(R u127 Z2840 127),(R Z7108 u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3719⟩,⟨⟨Z758,Z5034,Z758,Z758⟩,⟨Z2168,(R Z6102 u82 82),Z2168,Z2168⟩,⟨(R u63 Z3036 63),(R Z7291 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩,(R Z3984 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4052 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5065 u20 20) u78 78),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2229,(R Z6184 u82 82),Z2229,Z2229⟩,⟨Z3094,(R Z7568 u98 98),Z3094,Z3094⟩⟩,⟨⟨Z188,(R Z4546 u96 96),Z188,Z188⟩,⟨(R u24 (R (R Z1205 u20 20) u22 22) 24),(R Z5286 u20 20),(R u24 (R (R Z1205 u20 20) u22 22) 24),(R u24 (R (R Z1205 u20 20) u22 22) 24)⟩,⟨(R u49 Z2514 49),(R Z6534 u98 98),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3320⟩,⟨⟨(R Z400 u88 88),(R Z4771 u20 20),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1471 u30 30),(R Z5651 u126 126),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u100 Z2690 100),(R (R Z6864 u104 104) u108 108),(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3578⟩,⟨⟨Z599,(R (R Z4910 u78 78) u96 96),Z599,Z599⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u104 104),(R (R Z5852 u42 42) u126 126),(R (R u102 (R Z1972 u98 98) 102) u104 104),(R (R u102 (R Z1972 u98 98) 102) u104 104)⟩,⟨(R Z2906 u104 104),(R Z7215 u82 82),(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4168 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z952,(R (R Z5145 u78 78) u96 96),Z952,Z952⟩,⟨Z2301,(R (R Z6213 u82 82) u108 108),Z2301,Z2301⟩,⟨(R u63 Z3140 63),(R Z7650 u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4662 u42 42),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R Z5307 u20 20),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u113 Z2537 113),(R Z6556 u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3380⟩,⟨⟨(R u65 Z449 65),Z4807,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5733 u42 42) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2738 113),(R Z6972 u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3633⟩,⟨⟨(R (R Z669 u78 78) u93 93),Z4953,(R (R Z669 u78 78) u93 93),(R (R Z669 u78 78) u93 93)⟩,⟨(R Z2028 u104 104),(R Z5914 u98 98),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2946 113),(R Z7235 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3829⟩⟩,⟨⟨⟨Z88,(R Z4240 u20 20),Z88,Z88⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z5209 u20 20),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2351,Z6248,Z2351,Z2351⟩,⟨(R u127 Z3248 127),(R (R Z7748 u98 98) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z300,Z4704,Z300,Z300⟩,⟨Z1367,(R Z5461 u96 96),Z1367,Z1367⟩,⟨(R u113 Z2572 113),Z6600,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3456⟩,⟨⟨(R u90 Z501 90),(R (R Z4852 u42 42) u96 96),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u100 Z1797 100),(R Z5817 u42 42),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u102 Z2791 102),(R Z7040 u82 82),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3689⟩,⟨⟨(R u79 Z745 79),(R Z5000 u93 93),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2115,(R Z6002 u104 104),Z2115,Z2115⟩,⟨(R u90 Z3001 90),(R (R Z7272 u82 82) u104 104),(R u90 Z3001 90),(R u90 Z3001 90)⟩,Z3874⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4428 u96 96),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u24 Z1132 24),(R (R Z5246 u20 20) u126 126),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6410 u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3265 63),(R (R Z7823 u104 104) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z353,(R Z4744 u42 42),Z353,Z353⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z5600 u96 96),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u113 Z2636 113),(R (R Z6757 u82 82) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3505⟩,⟨⟨(R u79 Z556 79),(R Z4887 u42 42),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1896 u38 38),Z5835,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2849 127),(R Z7134 u98 98),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3729⟩,⟨⟨(R u15 Z762 15),(R Z5040 u42 42),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z2183 u98 98) u108 108),Z6122,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨(R u127 Z3050 127),(R (R Z7355 u98 98) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4092,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z5070 u20 20) u78 78),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R Z2238 u108 108),(R (R Z6194 u82 82) u98 98),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3108,(R Z7591 u98 98),Z3108,Z3108⟩⟩,⟨⟨(R u1 Z200 1),Z4626,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1260 u26 26),(R Z5290 u20 20),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u113 Z2525 113),(R Z6540 u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3326⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4777 u20 20) u42 42),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5660 u93 93) u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2695,(R Z6891 u98 98),Z2695,Z2695⟩,Z3591⟩,⟨⟨Z612,(R Z4919 u78 78),Z612,Z612⟩,⟨Z1977,Z5857,Z1977,Z1977⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z7221 u82 82),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4193 u20 20),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z965,(R Z5169 u78 78),Z965,Z965⟩,⟨Z2318,(R Z6218 u82 82),Z2318,Z2318⟩,⟨Z3182,(R Z7670 u104 104),Z3182,Z3182⟩⟩,⟨⟨Z249,Z4674,Z249,Z249⟩,⟨(R u90 (R Z1338 u82 82) 90),(R (R Z5311 u20 20) u126 126),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u49 Z2542 49),(R Z6560 u98 98),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3413⟩,⟨⟨Z459,Z4811,Z459,Z459⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R Z5737 u42 42) u96 96) u126 126),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2745 113),(R (R Z6994 u98 98) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3641⟩,⟨⟨(R Z694 u30 30),Z4963,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z2040,Z5958,Z2040,Z2040⟩,⟨(R u113 Z2955 113),(R (R (R Z7250 u82 82) u98 98) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4248 u20 20),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1048 u22 22),(R (R Z5215 u20 20) u42 42),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2375,Z6264,Z2375,Z2375⟩,⟨(R u127 Z3252 127),(R (R Z7752 u98 98) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z314 15),Z4716,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1382,(R Z5491 u42 42),Z1382,Z1382⟩,⟨(R u49 Z2598 49),Z6670,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3463⟩,⟨⟨(R u15 Z513 15),(R Z4857 u96 96),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1808,(R Z5821 u42 42),Z1808,Z1808⟩,⟨Z2806,(R (R Z7048 u82 82) u108 108),Z2806,Z2806⟩,Z3696⟩,⟨⟨(R u79 Z749 79),(R Z5008 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2122,(R Z6036 u82 82),Z2122,Z2122⟩,⟨(R u90 Z3011 90),(R (R Z7276 u82 82) u104 104),(R u90 Z3011 90),(R u90 Z3011 90)⟩,Z3881⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z4460,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1167,(R (R Z5253 u20 20) u93 93),Z1167,Z1167⟩,⟨Z2471,(R Z6432 u108 108),Z2471,Z2471⟩,⟨(R u63 Z3269 63),(R Z7829 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u24 Z359 24),Z4748,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1428,(R Z5606 u96 96),Z1428,Z1428⟩,⟨(R (R Z2670 u20 20) u36 36),Z6789,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3524⟩,⟨⟨Z569,Z4891,Z569,Z569⟩,⟨(R u102 Z1905 102),(R Z5839 u42 42),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2859,Z7170,Z2859,Z2859⟩,Z3735⟩,⟨⟨(R u15 Z766 15),Z5048,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2187 u98 98),Z6134,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u127 Z3061 127),(R Z7361 u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4108,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z938 u20 20),(R Z5100 u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2249,(R Z6200 u82 82),Z2249,Z2249⟩,⟨Z3119,Z7604,Z3119,Z3119⟩⟩,⟨⟨(R u1 Z213 1),Z4638,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1277,(R (R Z5295 u20 20) u42 42),Z1277,Z1277⟩,⟨(R u113 Z2529 113),(R (R Z6544 u98 98) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3352⟩,⟨⟨(R u1 Z414 1),(R Z4781 u20 20),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u24 Z1623 24),(R Z5705 u93 93),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u49 Z2706 49),(R (R Z6907 u82 82) u98 98),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3613⟩,⟨⟨(R Z616 u108 108),(R (R Z4926 u20 20) u96 96),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z2001,Z5863,Z2001,Z2001⟩,⟨(R u49 Z2917 49),(R Z7226 u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4209 u20 20) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1004,(R (R Z5175 u42 42) u78 78),Z1004,Z1004⟩,⟨Z2328,(R Z6224 u82 82),Z2328,Z2328⟩,⟨Z3198,Z7682,Z3198,Z3198⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4682,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1345,Z5441,Z1345,Z1345⟩,⟨(R u49 Z2546 49),(R Z6566 u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3420⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4834,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1782,(R Z5741 u96 96),Z1782,Z1782⟩,⟨Z2764,(R Z7000 u98 98),Z2764,Z2764⟩,Z3651⟩,⟨⟨(R u15 Z730 15),Z4983,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5978,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2965,(R (R Z7254 u82 82) u98 98),Z2965,Z2965⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4328 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1075 u93 93),(R Z5220 u20 20),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R (R Z2397 u78 78) u126 126),Z6284,(R (R Z2397 u78 78) u126 126),(R (R Z2397 u78 78) u126 126)⟩,⟨(R u127 Z3257 127),(R (R Z7760 u98 98) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4732 u126 126),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1392,Z5500,Z1392,Z1392⟩,⟨(R u113 Z2621 113),Z6719,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3489⟩,⟨⟨(R u15 Z531 15),Z4878,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R (R u100 (R Z1866 u98 98) 100) u104 104) u108 108),Z5826,(R (R (R u100 (R Z1866 u98 98) 100) u104 104) u108 108),(R (R (R u100 (R Z1866 u98 98) 100) u104 104) u108 108)⟩,⟨(R u63 Z2824 63),(R Z7075 u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3704⟩,⟨⟨(R u79 Z753 79),(R Z5029 u42 42),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2131,(R Z6062 u98 98),Z2131,Z2131⟩,⟨(R u63 Z3023 63),(R (R Z7285 u82 82) u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z3976⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4524 u96 96),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R Z1179 u88 88),(R (R (R Z5261 u20 20) u42 42) u96 96),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R Z2501 u104 104) u108 108),Z6464,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u24 Z367 24),(R Z4753 u78 78),(R u24 Z367 24),(R u24 Z367 24)⟩,⟨(R u90 Z1435 90),(R Z5633 u42 42),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u100 Z2679 100),(R Z6824 u108 108),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3551⟩,⟨⟨Z580,Z4898,Z580,Z580⟩,⟨Z1913,(R Z5844 u42 42),Z1913,Z1913⟩,⟨Z2870,(R (R Z7183 u82 82) u108 108),Z2870,Z2870⟩,Z3756⟩,⟨⟨(R u79 Z791 79),Z5052,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2192,Z6148,Z2192,Z2192⟩,⟨Z3074,(R Z7445 u98 98),Z3074,Z3074⟩,Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4044,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5058 u20 20) u78 78),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2212,(R Z6174 u82 82),Z2212,Z2212⟩,⟨Z3089,(R Z7463 u108 108),Z3089,Z3089⟩⟩,⟨⟨(R u100 Z185 100),(R Z4540 u96 96),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u24 Z1192 24),(R (R Z5266 u20 20) u96 96),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u49 Z2510 49),(R Z6476 u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R (R Z3316 u96 96) u126 126)⟩,⟨⟨Z375,(R Z4765 u78 78),Z375,Z375⟩,⟨Z1465,Z5647,Z1465,Z1465⟩,⟨(R u100 Z2687 100),(R Z6844 u98 98),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3561⟩,⟨⟨Z588,(R Z4903 u126 126),Z588,Z588⟩,⟨(R u102 Z1960 102),(R (R Z5849 u42 42) u126 126),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2880,(R (R Z7197 u82 82) u108 108),Z2880,Z2880⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4116,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z949,(R (R Z5140 u78 78) u96 96),Z949,Z949⟩,⟨(R (R Z2268 u36 36) u42 42),(R (R Z6208 u82 82) u104 104),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R u63 Z3125 63),(R (R Z7647 u98 98) u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4658 u42 42),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z5301 u20 20),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u113 Z2534 113),(R (R Z6552 u98 98) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3375⟩,⟨⟨(R u65 Z440 65),(R Z4802 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5729 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2731 113),(R Z6916 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3619⟩,⟨⟨(R u15 Z634 15),(R Z4934 u20 20),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z2024 u104 104),(R Z5872 u126 126),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2932 49),(R Z7232 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4227 u20 20) u42 42),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z5187 u78 78),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2345,(R Z6231 u82 82),Z2345,Z2345⟩,⟨(R u63 Z3237 63),(R (R Z7741 u98 98) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u86 Z285 86),Z4696,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1357,(R Z5458 u96 96),Z1357,Z1357⟩,⟨(R u49 Z2551 49),Z6580,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3452⟩,⟨⟨(R u90 Z495 90),(R Z4846 u93 93),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R Z1788 u36 36),(R Z5750 u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u102 Z2782 102),(R Z7028 u108 108),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3682⟩,⟨⟨(R u79 Z742 79),Z4989,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2110,(R Z5992 u98 98),Z2110,Z2110⟩,⟨(R (R Z2991 u26 26) u42 42),(R (R Z7265 u82 82) u104 104),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4360,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z5243 u20 20),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6312 u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3262 127),(R Z7767 u98 98),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4739 u93 93),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1404,(R Z5508 u126 126),Z1404,Z1404⟩,⟨(R u113 Z2633 113),(R Z6738 u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3498⟩,⟨⟨(R u79 Z550 79),(R Z4884 u42 42),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1885,Z5832,Z1885,Z1885⟩,⟨(R u127 Z2841 127),Z7116,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3722⟩,⟨⟨(R u15 Z759 15),(R Z5036 u42 42),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2169,(R Z6104 u82 82),Z2169,Z2169⟩,⟨(R u63 Z3037 63),(R Z7292 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4072,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5066 u20 20) u42 42) u78 78),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2230,(R Z6185 u82 82),Z2230,Z2230⟩,⟨Z3096,Z7569,Z3096,Z3096⟩⟩,⟨⟨Z194,(R Z4548 u96 96),Z194,Z194⟩,⟨(R u24 (R (R Z1208 u20 20) u22 22) 24),(R Z5287 u20 20),(R u24 (R (R Z1208 u20 20) u22 22) 24),(R u24 (R (R Z1208 u20 20) u22 22) 24)⟩,⟨(R u49 Z2515 49),(R Z6536 u98 98),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3323⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4772 u20 20) u93 93),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1553,(R Z5652 u126 126),Z1553,Z1553⟩,⟨Z2691,(R Z6865 u104 104),Z2691,Z2691⟩,Z3582⟩,⟨⟨Z602,(R Z4916 u78 78),Z602,Z602⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u104 104),Z5853,(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R u102 (R Z1973 u98 98) 102) u104 104)⟩,⟨(R Z2907 u88 88),(R (R Z7217 u82 82) u98 98),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4176 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z960,(R (R Z5146 u78 78) u96 96),Z960,Z960⟩,⟨Z2303,(R (R Z6214 u82 82) u108 108),Z2303,Z2303⟩,⟨(R u127 Z3162 127),(R Z7651 u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4664 u42 42),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u94 (R u90 Z1327 90) 94),(R Z5308 u20 20),(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨(R u113 Z2538 113),(R Z6557 u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3395⟩,⟨⟨(R u65 Z450 65),Z4808,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5734 u42 42) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2739 113),(R Z6975 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3635⟩,⟨⟨Z676,(R Z4955 u96 96),Z676,Z676⟩,⟨Z2029,(R Z5915 u98 98),Z2029,Z2029⟩,⟨(R u113 Z2947 113),(R Z7236 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4241 u20 20),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1023,(R (R Z5210 u20 20) u93 93),Z1023,Z1023⟩,⟨Z2352,(R Z6254 u98 98),Z2352,Z2352⟩,⟨(R u127 Z3249 127),(R (R (R Z7749 u98 98) u104 104) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4710,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1369,(R Z5462 u96 96),Z1369,Z1369⟩,⟨(R (R Z2593 u82 82) u98 98),Z6628,(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,Z3458⟩,⟨⟨(R u90 Z505 90),(R Z4853 u96 96),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u100 Z1798 100),(R Z5818 u42 42),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u86 Z2792 86),(R Z7041 u82 82),(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3690⟩,⟨⟨(R u79 Z746 79),(R Z5004 u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2116,Z6008,Z2116,Z2116⟩,⟨Z3005,(R (R (R Z7273 u82 82) u104 104) u108 108),Z3005,Z3005⟩,Z3875⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4444 u42 42),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u24 Z1133 24),(R (R (R Z5247 u20 20) u93 93) u96 96),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6412 u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3266 63),(R (R Z7824 u104 104) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z354,Z4745,Z354,Z354⟩,⟨(R u90 Z1422 90),(R (R Z5601 u42 42) u96 96),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2647,(R (R Z6759 u82 82) u108 108),Z2647,Z2647⟩,Z3506⟩,⟨⟨(R u79 Z557 79),(R (R Z4888 u42 42) u126 126),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u102 Z1899 102),(R Z5836 u126 126),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2850 127),(R Z7135 u98 98),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3730⟩,⟨⟨(R u15 Z763 15),Z5043,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z2184 u98 98) u108 108),Z6124,(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨(R u127 Z3051 127),(R (R Z7357 u98 98) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4002 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4096 u42 42),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z5071 u20 20) u78 78),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z2240 u108 108),(R (R Z6195 u82 82) u98 98),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3112,(R (R Z7592 u98 98) u108 108),Z3112,Z3112⟩⟩,⟨⟨(R u1 Z201 1),Z4628,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u90 Z1264 90),(R (R Z5291 u20 20) u126 126),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u113 Z2526 113),(R (R Z6541 u98 98) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3327⟩,⟨⟨Z406,(R Z4778 u20 20),Z406,Z406⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5661 u93 93) u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2700,(R Z6894 u104 104),Z2700,Z2700⟩,Z3593⟩,⟨⟨(R Z613 u108 108),(R (R Z4920 u78 78) u126 126),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1978,Z5858,Z1978,Z1978⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R Z7222 u82 82) u108 108),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4194 u20 20),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z966,(R Z5170 u78 78),Z966,Z966⟩,⟨Z2319,(R Z6220 u82 82),Z2319,Z2319⟩,⟨Z3183,(R Z7671 u104 104),Z3183,Z3183⟩⟩,⟨⟨(R Z268 u22 22),Z4676,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1341,(R (R Z5312 u20 20) u126 126),Z1341,Z1341⟩,⟨(R u49 Z2543 49),(R Z6562 u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3415⟩,⟨⟨Z460,(R Z4812 u126 126),Z460,Z460⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5738 u96 96),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2750,(R (R Z6996 u98 98) u108 108),Z2750,Z2750⟩,Z3642⟩,⟨⟨(R Z695 u30 30),Z4964,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z2050,(R Z5962 u82 82),Z2050,Z2050⟩,⟨(R u113 Z2956 113),(R (R Z7251 u82 82) u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4325 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1052 86),(R Z5216 u20 20),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u102 Z2376 102),(R Z6268 u104 104),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3253 127),(R (R Z7753 u98 98) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4720 u126 126),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1388,Z5495,Z1388,Z1388⟩,⟨(R u49 Z2606 49),(R Z6688 u108 108),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3465⟩,⟨⟨(R u15 Z517 15),(R (R Z4858 u96 96) u126 126),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1817,Z5823,Z1817,Z1817⟩,⟨(R u63 Z2811 63),(R Z7050 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3697⟩,⟨⟨(R u79 Z750 79),(R Z5009 u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2125,Z6040,Z2125,Z2125⟩,⟨(R Z3012 u126 126),(R (R Z7277 u82 82) u104 104),(R Z3012 u126 126),(R Z3012 u126 126)⟩,Z3882⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4464,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1168,(R (R Z5255 u20 20) u93 93),Z1168,Z1168⟩,⟨Z2477,(R Z6454 u98 98),Z2477,Z2477⟩,⟨(R u63 Z3270 63),(R Z7832 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u24 Z363 24),Z4749,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1429,(R (R Z5607 u96 96) u126 126),Z1429,Z1429⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6808 u98 98),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3525⟩,⟨⟨Z573,Z4892,Z573,Z573⟩,⟨(R u102 Z1906 102),(R Z5840 u42 42),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2860,(R Z7176 u82 82),Z2860,Z2860⟩,Z3737⟩,⟨⟨(R u15 Z767 15),Z5049,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z2188 u98 98) u108 108),Z6136,(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨(R u127 Z3062 127),(R (R Z7378 u104 104) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4110,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z939 u20 20),(R (R Z5116 u78 78) u96 96),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2252,(R Z6202 u82 82),Z2252,Z2252⟩,⟨(R Z3120 u108 108),(R Z7614 u104 104),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z221 65),Z4640,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1287 u93 93),(R (R Z5296 u20 20) u42 42),(R Z1287 u93 93),(R Z1287 u93 93)⟩,⟨(R u113 Z2530 113),(R Z6546 u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3355⟩,⟨⟨(R u1 Z415 1),(R Z4782 u20 20),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u24 Z1624 24),(R (R Z5725 u42 42) u96 96),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u49 Z2707 49),(R (R Z6910 u82 82) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3614⟩,⟨⟨(R Z617 u108 108),(R Z4929 u20 20),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z2002,Z5864,Z2002,Z2002⟩,⟨(R u49 Z2920 49),(R (R Z7228 u82 82) u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4210 u20 20) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1005,(R (R Z5176 u42 42) u78 78),Z1005,Z1005⟩,⟨Z2330,(R Z6226 u82 82),Z2330,Z2330⟩,⟨(R Z3199 u30 30),Z7684,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4684,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1349,(R (R Z5443 u93 93) u96 96),Z1349,Z1349⟩,⟨(R u49 Z2547 49),(R Z6567 u98 98),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3432⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4835,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1783,(R Z5743 u96 96),Z1783,Z1783⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z7017 u104 104) u108 108),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3661⟩,⟨⟨(R u15 Z732 15),(R Z4984 u42 42),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z2056 u36 36) u38 38),Z5980,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2976,(R (R Z7255 u82 82) u98 98),Z2976,Z2976⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4356,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u94 (R u86 Z1110 86) 94),(R (R Z5221 u20 20) u126 126),(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,⟨Z2401,Z6288,Z2401,Z2401⟩,⟨(R u127 Z3258 127),(R (R Z7761 u98 98) u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4733 u78 78),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1393,Z5503,Z1393,Z1393⟩,⟨(R u113 Z2622 113),(R Z6721 u98 98),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3491⟩,⟨⟨(R u79 Z539 79),Z4880,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R u100 (R Z1867 u98 98) 100) u104 104),(R Z5827 u126 126),(R (R u100 (R Z1867 u98 98) 100) u104 104),(R (R u100 (R Z1867 u98 98) 100) u104 104)⟩,⟨(R u63 Z2826 63),Z7079,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3706⟩,⟨⟨(R u79 Z754 79),Z5030,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2133,(R Z6063 u98 98),Z2133,Z2133⟩,⟨(R u63 Z3024 63),(R (R Z7286 u82 82) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z3978 u78 78)⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R Z4528 u42 42) u96 96),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R Z1180 u88 88),(R (R Z5262 u20 20) u96 96),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6466 u104 104),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u24 Z369 24),(R (R Z4757 u78 78) u96 96),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u90 Z1436 90),(R Z5634 u42 42),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u100 Z2681 100),Z6827,(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3553⟩,⟨⟨Z581,Z4899,Z581,Z581⟩,⟨Z1917,(R Z5845 u42 42),Z1917,Z1917⟩,⟨Z2871,(R Z7186 u82 82),Z2871,Z2871⟩,Z3758⟩,⟨⟨(R u79 Z793 79),(R Z5053 u126 126),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2193,(R Z6150 u108 108),Z2193,Z2193⟩,⟨Z3080,(R (R Z7446 u98 98) u104 104),Z3080,Z3080⟩,Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4046 u126 126),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5060 u20 20) u78 78),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2214,(R Z6176 u82 82),Z2214,Z2214⟩,⟨Z3091,(R (R Z7469 u104 104) u108 108),Z3091,Z3091⟩⟩,⟨⟨(R u100 Z186 100),(R Z4542 u96 96),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u24 Z1202 24),(R (R (R Z5267 u20 20) u96 96) u126 126),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u49 Z2511 49),Z6488,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3317⟩,⟨⟨Z380,(R Z4766 u78 78),Z380,Z380⟩,⟨(R Z1469 u30 30),Z5648,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2688,(R Z6846 u98 98),Z2688,Z2688⟩,Z3572⟩,⟨⟨Z590,(R Z4906 u78 78),Z590,Z590⟩,⟨(R u102 Z1970 102),(R Z5850 u42 42),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2886,(R Z7199 u82 82),Z2886,Z2886⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4148 u78 78) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z950,(R (R (R Z5141 u42 42) u78 78) u96 96),Z950,Z950⟩,⟨Z2295,(R Z6210 u82 82),Z2295,Z2295⟩,⟨(R u63 Z3127 63),(R Z7648 u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4660 u42 42),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R (R Z5302 u20 20) u126 126),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u113 Z2535 113),(R Z6554 u98 98),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3376⟩,⟨⟨(R u65 Z441 65),Z4805,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5730 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2732 113),(R Z6961 u98 98),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3620⟩,⟨⟨(R u79 Z657 79),(R Z4935 u20 20),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z2025 u104 104),(R Z5887 u82 82),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2940 113),(R (R Z7233 u82 82) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4232 u20 20),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z5190 u78 78),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2347,(R Z6232 u82 82),Z2347,Z2347⟩,⟨(R u63 Z3239 63),(R (R Z7743 u98 98) u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z4698,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1364,(R Z5459 u96 96),Z1364,Z1364⟩,⟨(R u113 Z2568 113),(R Z6584 u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3454⟩,⟨⟨(R u90 Z499 90),(R Z4847 u93 93),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R Z1789 u36 36),(R (R Z5751 u96 96) u126 126),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u86 Z2783 86),Z7031,(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3684⟩,⟨⟨(R u79 Z743 79),(R Z4990 u126 126),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2112,Z5994,Z2112,Z2112⟩,⟨Z2994,(R (R Z7267 u82 82) u108 108),Z2994,Z2994⟩,Z3868⟩⟩,⟨⟨⟨Z139,Z4364,Z139,Z139⟩,⟨Z1129,(R Z5244 u20 20),Z1129,Z1129⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6316,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3263 127),(R Z7768 u98 98),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4740 u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1413,(R (R Z5587 u93 93) u96 96),Z1413,Z1413⟩,⟨(R u113 Z2634 113),(R Z6752 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3500⟩,⟨⟨(R u79 Z551 79),(R Z4885 u42 42),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1892 u38 38),Z5833,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2846 127),(R (R Z7130 u98 98) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3726⟩,⟨⟨(R u15 Z760 15),(R Z5038 u42 42),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2172,Z6108,Z2172,Z2172⟩,⟨(R u127 Z3045 127),(R Z7333 u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4078 u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R Z5067 u20 20) u78 78),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R Z2236 u108 108),(R Z6186 u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3099,(R Z7588 u98 98),Z3099,Z3099⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4552 u96 96) u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1235,(R Z5288 u20 20),Z1235,Z1235⟩,⟨(R u49 Z2518 49),(R Z6538 u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3324⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4773 u20 20) u96 96),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5656 u42 42) u93 93) u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u100 Z2692 100),(R Z6876 u108 108),(R u100 Z2692 100),(R u100 Z2692 100)⟩,Z3585⟩,⟨⟨Z605,(R Z4917 u78 78),Z605,Z605⟩,⟨(R (R u102 Z1974 102) u104 104),Z5854,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z7218 u82 82),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4180 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z961,(R Z5166 u78 78),Z961,Z961⟩,⟨Z2304,(R (R Z6215 u82 82) u108 108),Z2304,Z2304⟩,⟨(R u127 Z3164 127),(R (R Z7668 u104 104) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z244,(R Z4668 u42 42),Z244,Z244⟩,⟨(R u90 Z1330 90),(R (R Z5309 u20 20) u126 126),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u113 Z2540 113),(R Z6558 u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3397⟩,⟨⟨(R u65 Z452 65),Z4809,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z5735 u42 42) u96 96),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2743 113),(R Z6977 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3637⟩,⟨⟨Z689,Z4960,Z689,Z689⟩,⟨Z2038,Z5918,Z2038,Z2038⟩,⟨(R u113 Z2952 113),(R Z7237 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4242 u20 20),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1045 u22 22),(R (R Z5211 u20 20) u96 96),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2358,(R Z6256 u98 98),Z2358,Z2358⟩,⟨(R u127 Z3250 127),(R (R Z7750 u98 98) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4712,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1375,(R (R Z5463 u96 96) u126 126),Z1375,Z1375⟩,⟨Z2594,(R (R Z6634 u104 104) u108 108),Z2594,Z2594⟩,Z3460⟩,⟨⟨(R Z507 u78 78),(R Z4855 u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u100 Z1799 100),(R Z5819 u42 42),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u102 (R u86 Z2795 86) 102),(R (R Z7043 u82 82) u98 98),(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩,Z3691⟩,⟨⟨(R u79 Z747 79),(R (R Z5005 u42 42) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2119,(R Z6010 u108 108),Z2119,Z2119⟩,⟨(R u90 Z3006 90),(R (R Z7274 u82 82) u104 104),(R u90 Z3006 90),(R u90 Z3006 90)⟩,Z3879⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4456,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u24 Z1135 24),(R (R Z5250 u20 20) u93 93),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2454,Z6416,Z2454,Z2454⟩,⟨(R u63 Z3267 63),(R (R Z7825 u104 104) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u24 Z356 24),Z4746,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u90 Z1423 90),(R Z5604 u96 96),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R Z2668 u36 36),(R Z6760 u82 82),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3517⟩,⟨⟨Z565,Z4889,Z565,Z565⟩,⟨(R u102 Z1900 102),(R Z5837 u126 126),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2852 127),(R Z7155 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3732⟩,⟨⟨(R u15 Z764 15),Z5044,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z2185 u108 108),(R Z6130 u98 98),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3056 127),(R Z7359 u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4006 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4098,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,(R (R Z5091 u78 78) u96 96),Z917,Z917⟩,⟨Z2241,(R (R Z6196 u82 82) u98 98),Z2241,Z2241⟩,⟨Z3115,(R Z7594 u98 98),Z3115,Z3115⟩⟩,⟨⟨(R u1 Z206 1),Z4634,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 Z1265 90),(R (R Z5292 u20 20) u42 42),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u113 Z2527 113),(R (R Z6542 u98 98) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3328⟩,⟨⟨(R u1 Z408 1),(R Z4779 u20 20),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5690 u42 42) u93 93),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2701 49),Z6898,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3595⟩,⟨⟨(R Z614 u108 108),(R Z4922 u20 20),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1980,Z5860,Z1980,Z1980⟩,⟨Z2912,(R Z7224 u82 82),Z2912,Z2912⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4195 u20 20),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z967,(R (R Z5173 u42 42) u78 78),Z967,Z967⟩,⟨Z2321,(R Z6222 u82 82),Z2321,Z2321⟩,⟨Z3188,(R Z7679 u108 108),Z3188,Z3188⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4678,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1343,(R Z5432 u96 96),Z1343,Z1343⟩,⟨(R u49 Z2544 49),(R Z6563 u98 98),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3417⟩,⟨⟨Z470,(R Z4827 u96 96),Z470,Z470⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5739 u96 96),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2753,(R Z6998 u98 98),Z2753,Z2753⟩,Z3644⟩,⟨⟨(R Z697 u30 30),(R Z4979 u93 93),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z5964 u82 82),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u113 Z2958 113),(R (R (R Z7252 u82 82) u98 98) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4326 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 Z1053 86),(R Z5218 u20 20),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u102 Z2379 102),Z6272,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3254 127),(R (R Z7754 u98 98) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4724,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1389,Z5496,Z1389,Z1389⟩,⟨(R u49 Z2608 49),Z6703,(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3467⟩,⟨⟨(R u15 Z518 15),(R Z4876 u42 42),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u100 Z1854 100),Z5824,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u63 Z2814 63),(R Z7051 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3701⟩,⟨⟨(R u79 Z751 79),(R Z5010 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2128,Z6056,Z2128,Z2128⟩,⟨Z3018,(R (R Z7283 u82 82) u108 108),Z3018,Z3018⟩,Z3885⟩⟩,⟨⟨⟨Z175,(R (R Z4472 u93 93) u96 96),Z175,Z175⟩,⟨(R Z1176 u88 88),(R (R Z5256 u20 20) u93 93),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2478,(R Z6456 u98 98),Z2478,Z2478⟩,⟨(R u63 Z3271 63),(R Z7846 u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4750 u126 126),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1430,Z5628,Z1430,Z1430⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6819 u98 98),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,Z3546⟩,⟨⟨Z575,Z4894,Z575,Z575⟩,⟨Z1911,(R Z5841 u42 42),Z1911,Z1911⟩,⟨Z2862,(R (R Z7178 u82 82) u98 98),Z2862,Z2862⟩,Z3739⟩,⟨⟨(R u15 Z768 15),(R Z5050 u126 126),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2189,(R Z6142 u104 104),Z2189,Z2189⟩,⟨(R u127 Z3063 127),(R Z7390 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4024 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4112,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z940 u20 20),(R (R Z5120 u42 42) u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2261,(R Z6204 u82 82),Z2261,Z2261⟩,⟨(R Z3121 u108 108),(R Z7643 u98 98),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u65 Z225 65),Z4644,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R (R (R Z5297 u20 20) u42 42) u126 126),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u113 Z2531 113),(R Z6548 u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3357⟩,⟨⟨(R u1 Z426 1),(R (R Z4783 u20 20) u126 126),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1629 u30 30),(R Z5726 u96 96),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2713 49),(R (R Z6912 u82 82) u108 108),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3615⟩,⟨⟨(R u15 Z621 15),(R (R Z4930 u20 20) u42 42),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z2003,(R Z5867 u126 126),Z2003,Z2003⟩,⟨(R u49 Z2921 49),(R Z7229 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4211 u20 20) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1006,(R (R (R Z5177 u42 42) u78 78) u126 126),Z1006,Z1006⟩,⟨Z2339,(R Z6227 u82 82),Z2339,Z2339⟩,⟨(R Z3200 u30 30),Z7685,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u86 Z276 86),Z4688,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1350,(R Z5451 u93 93),Z1350,Z1350⟩,⟨(R u49 Z2548 49),(R Z6568 u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3434⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z4836,(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1784,(R Z5744 u96 96),Z1784,Z1784⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7018 u104 104),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3663⟩,⟨⟨(R u15 Z735 15),Z4985,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2083,Z5982,Z2083,Z2083⟩,⟨(R (R Z2988 u26 26) u42 42),(R (R Z7256 u82 82) u98 98),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4357,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u94 (R u86 Z1111 86) 94),(R (R Z5235 u20 20) u93 93),(R u94 (R u86 Z1111 86) 94),(R u94 (R u86 Z1111 86) 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6292,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3259 127),(R (R Z7762 u98 98) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4734 u20 20),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1394,Z5504,Z1394,Z1394⟩,⟨(R u113 Z2623 113),(R Z6726 u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3493⟩,⟨⟨(R u79 Z543 79),Z4881,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u108 108),Z5828,(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108)⟩,⟨(R u127 Z2834 127),(R Z7097 u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3716⟩,⟨⟨(R u79 Z755 79),Z5032,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2134,(R Z6064 u98 98),Z2134,Z2134⟩,⟨(R u63 Z3025 63),(R Z7287 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z3980 u78 78)⟩⟩,⟨⟨⟨Z181,(R Z4532 u96 96),Z181,Z181⟩,⟨Z1181,(R (R Z5263 u20 20) u96 96),Z1181,Z1181⟩,⟨(R Z2504 u104 104),(R Z6468 u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u24 Z370 24),(R Z4760 u78 78),(R u24 Z370 24),(R u24 Z370 24)⟩,⟨Z1440,(R Z5635 u42 42),Z1440,Z1440⟩,⟨Z2682,(R Z6840 u98 98),Z2682,Z2682⟩,Z3555⟩,⟨⟨Z582,(R Z4900 u126 126),Z582,Z582⟩,⟨Z1923,(R (R Z5846 u42 42) u126 126),Z1923,Z1923⟩,⟨(R u24 Z2872 24),(R Z7190 u82 82),(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3759⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z5054,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z2199,Z6168,Z2199,Z2199⟩,⟨Z3085,(R (R Z7448 u98 98) u108 108),Z3085,Z3085⟩,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4048 u126 126),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5062 u20 20) u78 78) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2215,(R Z6182 u82 82),Z2215,Z2215⟩,⟨Z3093,Z7483,Z3093,Z3093⟩⟩,⟨⟨(R u100 Z187 100),(R Z4544 u96 96),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u24 (R (R Z1204 u20 20) u22 22) 24),(R (R Z5285 u20 20) u42 42),(R u24 (R (R Z1204 u20 20) u22 22) 24),(R u24 (R (R Z1204 u20 20) u22 22) 24)⟩,⟨(R u49 Z2512 49),Z6492,(R u49 Z2512 49),(R u49 Z2512 49)⟩,Z3318⟩,⟨⟨Z390,(R Z4769 u20 20),Z390,Z390⟩,⟨(R Z1470 u30 30),Z5650,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u100 Z2689 100),(R Z6847 u98 98),(R u100 Z2689 100),(R u100 Z2689 100)⟩,Z3575⟩,⟨⟨Z593,(R Z4908 u78 78),Z593,Z593⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u104 104),(R (R Z5851 u42 42) u126 126),(R (R u102 (R Z1971 u98 98) 102) u104 104),(R (R u102 (R Z1971 u98 98) 102) u104 104)⟩,⟨Z2896,(R Z7200 u82 82),Z2896,Z2896⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4164 u42 42) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z951,(R (R Z5144 u78 78) u96 96),Z951,Z951⟩,⟨Z2300,(R Z6212 u82 82),Z2300,Z2300⟩,⟨(R u63 Z3128 63),(R Z7649 u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4661 u42 42),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1324 90),(R Z5304 u20 20),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u113 Z2536 113),(R Z6555 u98 98),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3378⟩,⟨⟨(R u65 Z447 65),(R Z4806 u42 42),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5732 u42 42) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2733 113),(R Z6964 u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3632⟩,⟨⟨(R u79 Z659 79),(R (R Z4936 u20 20) u126 126),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z2027 u104 104),Z5907,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2943 113),(R Z7234 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),(R Z4234 u20 20),(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨(R Z1021 u88 88),(R (R Z5191 u78 78) u126 126),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2348,Z6244,Z2348,Z2348⟩,⟨(R u63 Z3247 63),(R Z7745 u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z4700,(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1366,(R Z5460 u96 96),Z1366,Z1366⟩,⟨(R u113 Z2569 113),Z6596,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3455⟩,⟨⟨Z500,(R Z4851 u96 96),Z500,Z500⟩,⟨(R u100 Z1796 100),(R (R Z5752 u96 96) u126 126),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u102 (R u86 Z2789 86) 102),(R Z7038 u82 82),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,Z3686⟩,⟨⟨(R u79 Z744 79),(R (R Z4991 u93 93) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2113,Z5996,Z2113,Z2113⟩,⟨(R u90 Z2995 90),(R Z7269 u82 82),(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z3873⟩⟩,⟨⟨⟨Z141,(R Z4426 u96 96),Z141,Z141⟩,⟨(R u24 Z1130 24),(R Z5245 u20 20),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6404,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3264,(R Z7787 u108 108),Z3264,Z3264⟩⟩,⟨⟨Z349,Z4743,Z349,Z349⟩,⟨(R Z1419 u20 20),(R Z5596 u93 93),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R u113 Z2635 113),(R (R Z6754 u82 82) u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3503⟩,⟨⟨(R u79 Z555 79),(R Z4886 u42 42),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1894 u38 38),(R Z5834 u126 126),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2847 127),(R (R Z7132 u98 98) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3727⟩,⟨⟨(R u15 Z761 15),(R Z5039 u42 42),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2181,Z6120,Z2181,Z2181⟩,⟨(R u127 Z3049 127),(R Z7338 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4080 u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R (R Z5069 u20 20) u78 78),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R Z2237 u108 108),(R Z6188 u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3106,(R (R Z7590 u98 98) u104 104),Z3106,Z3106⟩⟩,⟨⟨(R u1 Z199 1),(R Z4622 u42 42),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1259 u26 26),(R Z5289 u20 20),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u49 Z2524 49),(R Z6539 u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3325⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4776 u20 20),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5658 u93 93) u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u100 Z2693 100),Z6879,(R u100 Z2693 100),(R u100 Z2693 100)⟩,Z3589⟩,⟨⟨Z608,(R Z4918 u78 78),Z608,Z608⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u104 104),Z5855,(R (R u102 (R Z1976 u98 98) 102) u104 104),(R (R u102 (R Z1976 u98 98) 102) u104 104)⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z7220 u82 82) u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4184 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z964,(R Z5168 u78 78),Z964,Z964⟩,⟨Z2317,(R (R Z6216 u82 82) u108 108),Z2317,Z2317⟩,⟨(R (R Z3175 u93 93) u126 126),(R Z7669 u104 104),(R (R Z3175 u93 93) u126 126),(R (R Z3175 u93 93) u126 126)⟩⟩,⟨⟨Z247,(R (R Z4672 u42 42) u126 126),Z247,Z247⟩,⟨(R u94 (R u90 Z1333 90) 94),(R Z5310 u20 20),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨Z2541,(R Z6559 u98 98),Z2541,Z2541⟩,Z3412⟩,⟨⟨Z455,Z4810,Z455,Z455⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z5736 u42 42) u96 96),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2744 113),Z6978,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3639⟩,⟨⟨(R Z692 u30 30),Z4962,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z2039,Z5954,Z2039,Z2039⟩,⟨(R u113 Z2953 113),(R (R Z7249 u82 82) u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3843⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4243 u20 20),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1046 u22 22),(R Z5214 u20 20),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2364,Z6260,Z2364,Z2364⟩,⟨(R u127 Z3251 127),(R (R Z7751 u98 98) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4715,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1376,Z5485,Z1376,Z1376⟩,⟨(R u49 Z2597 49),(R Z6652 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3462⟩,⟨⟨Z512,(R Z4856 u96 96),Z512,Z512⟩,⟨(R u100 Z1800 100),(R Z5820 u42 42),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u102 (R u86 Z2798 86) 102),(R (R Z7046 u82 82) u104 104),(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,Z3694⟩,⟨⟨(R u79 Z748 79),(R Z5006 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2121,(R Z6034 u82 82),Z2121,Z2121⟩,⟨(R u90 Z3007 90),(R (R Z7275 u82 82) u104 104),(R u90 Z3007 90),(R u90 Z3007 90)⟩,Z3880⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4458,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u24 Z1136 24),(R (R (R Z5251 u20 20) u42 42) u93 93),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2465,Z6428,Z2465,Z2465⟩,⟨(R u63 Z3268 63),(R Z7827 u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z357,Z4747,Z357,Z357⟩,⟨(R u90 Z1424 90),(R Z5605 u96 96),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2669 u20 20),(R Z6783 u98 98),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3519⟩,⟨⟨Z568,Z4890,Z568,Z568⟩,⟨(R u102 Z1901 102),(R Z5838 u42 42),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2855,(R Z7156 u104 104),Z2855,Z2855⟩,Z3733⟩,⟨⟨(R u15 Z765 15),Z5047,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z2186 u98 98) u108 108),(R Z6132 u98 98),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨(R u127 Z3057 127),(R Z7360 u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4008 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4100,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z937,(R Z5099 u78 78),Z937,Z937⟩,⟨Z2248,(R Z6198 u82 82),Z2248,Z2248⟩,⟨(R Z3118 u108 108),(R Z7596 u98 98),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u1 Z211 1),Z4636,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u90 Z1271 90),(R (R Z5294 u20 20) u42 42),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u113 Z2528 113),(R (R Z6543 u98 98) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3351⟩,⟨⟨(R u1 Z411 1),(R Z4780 u20 20),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5699 u93 93),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2705 49),(R Z6905 u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3596⟩,⟨⟨(R Z615 u108 108),(R Z4924 u20 20),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1999,(R Z5861 u126 126),Z1999,Z1999⟩,⟨(R u49 Z2914 49),(R Z7225 u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4196 u20 20),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z969,(R (R Z5174 u42 42) u78 78),Z969,Z969⟩,⟨Z2326,(R Z6223 u82 82),Z2326,Z2326⟩,⟨Z3194,(R Z7680 u108 108),Z3194,Z3194⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4680,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1344,Z5440,Z1344,Z1344⟩,⟨(R u49 Z2545 49),(R Z6564 u98 98),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3418⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R Z4831 u42 42),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨Z1765,(R Z5740 u96 96),Z1765,Z1765⟩,⟨Z2755,(R Z6999 u98 98),Z2755,Z2755⟩,Z3647⟩,⟨⟨(R u15 Z728 15),(R Z4980 u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5968,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2961,(R (R Z7253 u82 82) u98 98),Z2961,Z2961⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4327 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1059 86),(R Z5219 u20 20),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u102 Z2385 102),(R Z6276 u108 108),(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨(R u127 Z3255 127),(R (R Z7759 u98 98) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4728 u126 126),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1390,Z5497,Z1390,Z1390⟩,⟨(R u49 Z2610 49),(R Z6714 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3488⟩,⟨⟨(R u15 Z519 15),Z4877,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u108 108),Z5825,(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u108 108),(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u108 108)⟩,⟨(R u63 Z2815 63),(R Z7058 u98 98),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3703⟩,⟨⟨(R u79 Z752 79),(R (R Z5011 u96 96) u126 126),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2130,(R Z6061 u98 98),Z2130,Z2130⟩,⟨(R u63 Z3019 63),(R (R Z7284 u82 82) u108 108),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3886⟩⟩,⟨⟨⟨(R u100 Z176 100),(R (R Z4488 u42 42) u93 93),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R Z1177 u88 88),(R (R Z5260 u20 20) u96 96),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2479,Z6460,Z2479,Z2479⟩,⟨(R u63 Z3272 63),Z7852,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z366,(R (R Z4751 u20 20) u78 78),Z366,Z366⟩,⟨(R u90 Z1434 90),Z5630,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6822 u104 104),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,Z3547⟩,⟨⟨Z579,Z4895,Z579,Z579⟩,⟨Z1912,(R Z5843 u42 42),Z1912,Z1912⟩,⟨(R u24 Z2869 24),(R (R Z7181 u82 82) u104 104),(R u24 Z2869 24),(R u24 Z2869 24)⟩,Z3741⟩,⟨⟨(R u79 Z789 79),Z5051,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2191,(R Z6144 u104 104),Z2191,Z2191⟩,⟨Z3071,(R Z7424 u98 98),Z3071,Z3071⟩,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4114,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z941 u20 20),(R Z5124 u78 78),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z2263 u36 36) u42 42),(R (R Z6206 u82 82) u104 104),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R Z3122 u108 108),(R Z7644 u98 98),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4652 u42 42),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1317 90),(R Z5299 u20 20),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u113 Z2532 113),(R (R Z6550 u98 98) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3359⟩,⟨⟨(R u65 Z434 65),Z4800,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5727 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2719 49),(R Z6914 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3616⟩,⟨⟨(R u15 Z622 15),(R Z4931 u20 20),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z2016,Z5869,Z2016,Z2016⟩,⟨(R u49 Z2929 49),(R Z7230 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4224 u20 20),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1016,(R Z5180 u78 78),Z1016,Z1016⟩,⟨Z2342,(R Z6228 u82 82),Z2342,Z2342⟩,⟨(R Z3201 u30 30),(R (R Z7734 u98 98) u104 104),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4692 u126 126),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1355,(R Z5456 u96 96),Z1355,Z1355⟩,⟨(R u49 Z2549 49),Z6572,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3437⟩,⟨⟨(R u90 Z488 90),(R (R Z4838 u93 93) u96 96),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R Z1786 u36 36),(R Z5747 u96 96),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7019 u104 104),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3665⟩,⟨⟨(R u15 Z737 15),Z4987,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z2107 u42 42),Z5984,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R (R Z2989 u26 26) u42 42),(R (R Z7258 u82 82) u104 104),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4358,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u86 Z1112 86),(R (R Z5236 u20 20) u96 96),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6304,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3260 127),(R Z7763 u98 98),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4736,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1400,Z5506,Z1400,Z1400⟩,⟨(R u113 Z2624 113),Z6727,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3495⟩,⟨⟨(R u79 Z544 79),(R Z4882 u126 126),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u108 108),Z5829,(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u108 108),(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u108 108)⟩,⟨(R u127 Z2837 127),Z7098,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3718⟩,⟨⟨(R u79 Z757 79),Z5033,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2135,Z6068,Z2135,Z2135⟩,⟨(R u63 Z3031 63),(R Z7290 u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩,(R Z3982 u20 20)⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z4536 u96 96),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u24 Z1190 24),(R (R Z5264 u20 20) u96 96),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R (R Z2505 u104 104) u108 108),Z6472,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u24 Z372 24),(R (R Z4761 u42 42) u78 78),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R Z1445 u96 96),(R Z5636 u42 42),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u100 Z2683 100),(R (R Z6841 u98 98) u104 104),(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3559⟩,⟨⟨Z585,Z4901,Z585,Z585⟩,⟨(R u102 Z1958 102),(R Z5847 u42 42),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u24 Z2875 24),(R (R Z7192 u82 82) u98 98),(R u24 Z2875 24),(R u24 Z2875 24)⟩,Z3760⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5055 u126 126),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2204,(R Z6170 u82 82),Z2204,Z2204⟩,⟨Z3086,(R Z7450 u98 98),Z3086,Z3086⟩,Z4038⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27337 ok27337)
