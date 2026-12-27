import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s23874 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408249) (lf 57349) (lf 57349)) (node (lf 10920940896786378440712) (lf 864790088797028392) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 131405532717255) (lf 122608834625572) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727597867093) (lf 990868891083964428) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13624254603) (lf 107215269134376) (lf 13624254603) (lf 13624254603)) (node (lf 33538661834789) (lf 927840484922605620) (lf 33538661834789) (lf 33538661834789)) (node (lf 12691900407449987498068) (lf 1044940129259290680) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 9445854496202495295672) (lf 7231952430489609371686) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 12282159251) (lf 105564055699520) (lf 12282159251) (lf 12282159251)) (node (lf 67623924949035) (lf 14362001492) (lf 67623924949035) (lf 67623924949035)) (node (lf 141302345474265) (lf 1004421478253002834) (lf 141302345474265) (lf 141302345474265)) (node (lf 8658034753) (lf 9003002001051137835064) (lf 8658034753) (lf 8658034753))) (node (node (lf 1319055) (lf 9664364560) (lf 1319055) (lf 1319055)) (node (lf 1597507) (lf 12818677855) (lf 1597507) (lf 1597507)) (node (lf 13282196226605860044900) (lf 8117396129536604045320) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3391803))) (node (node (node (lf 1597575) (lf 3506559) (lf 1597575) (lf 1597575)) (node (lf 1548459) (lf 1080969471201902632) (lf 1548459) (lf 1548459)) (node (lf 794641) (lf 1004406082137194534) (lf 794641) (lf 794641)) (node (lf 9298276040563618513076) (lf 846774590507466788) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5301739535) (lf 1080971124630487086) (lf 5301739535) (lf 5301739535)) (node (lf 16443220149) (lf 131953610063926) (lf 16443220149) (lf 16443220149)) (node (lf 138003407855819) (lf 1098983325056270396) (lf 138003407855819) (lf 138003407855819)) (node (lf 70926889558077) (lf 9002983976757023670310) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1269787) (lf 16107724912) (lf 1269787) (lf 1269787)) (node (lf 33539064504349) (lf 136354475212896) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925349) (lf 122610042896472) (lf 1925349) (lf 1925349)) (node (lf 3219847) (lf 1044938474891575356) (lf 3219847) (lf 3219847))) (node (node (lf 4362346513) (lf 8265123208911926280208) (lf 4362346513) (lf 4362346513)) (node (lf 125357547602052) (lf 909832137216704520) (lf 125357547602052) (lf 125357547602052)) (node (lf 8255266859) (lf 7969939270536971042824) (lf 8255266859) (lf 8255266859)) (lf 3211591))) (node (node (node (lf 13221601413) (lf 981874338628845584) (lf 13221601413) (lf 13221601413)) (node (lf 1433745) (lf 138546787287080) (lf 1433745) (lf 1433745)) (node (lf 1089988771729391762) (lf 972882534281707562) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577781975) (lf 1098981670956531748) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731956873) (lf 1135006070465912884) (lf 9731956873) (lf 9731956873)) (node (lf 7010591510958326464662) (lf 138550948364346) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241869853) (lf 1044942878508122180) (lf 6241869853) (lf 6241869853)) (node (lf 1153060609204125884) (lf 7969876243231931924530) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 33537319477261) (lf 123158389325908) (lf 33537319477261) (lf 33537319477261)) (node (lf 12685107357) (lf 9298276019115222040654) (lf 12685107357) (lf 12685107357)) (node (lf 7315726437) (lf 134155384815724) (lf 7315726437) (lf 7315726437)) (node (lf 3522845) (lf 9003002007648207601732) (lf 3522845) (lf 3522845))) (node (node (lf 1368227) (lf 8264979100320919928860) (lf 1368227) (lf 1368227)) (node (lf 50033081278475) (lf 860288693293219852) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175194347) (lf 7231871351402665394188) (lf 16175194347) (lf 16175194347)) (lf 3359067))) (node (node (node (lf 1122313) (lf 13087506460) (lf 1122313) (lf 1122313)) (node (lf 92487031301390908245950482) (lf 7084369478396991160372) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 103367511432038939215151126) (lf 1044940128856637490) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775554745) (lf 6567806593440074252326) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12013756563) (lf 864793393975787578) (lf 12013756563) (lf 12013756563)) (node (lf 11511056563710617616424) (lf 7896134310629814681664) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 138553499295962) (lf 122608834936902) (lf 138553499295962) (lf 138553499295962)) (node (lf 2056431) (lf 7748515317645549535288) (lf 2056431) (lf 2056431))) (node (node (lf 14832345229) (lf 1135030262339436640) (lf 14832345229) (lf 14832345229)) (node (lf 516151) (lf 9298140915524447191126) (lf 516151) (lf 516151)) (node (lf 7047274535) (lf 74774038741000) (lf 7047274535) (lf 7047274535)) (node (lf 3440943) (lf 9003002015344788996178) (lf 3440943) (lf 3440943))) (node (node (lf 127005338427527) (lf 927827290783072284) (lf 127005338427527) (lf 127005338427527)) (node (lf 7315628107) (lf 76973062479884) (lf 7315628107) (lf 7315628107)) (node (lf 1990771) (lf 9002857861673805905932) (lf 1990771) (lf 1990771)) (lf 3342691)))) (node (node (node (node (lf 286727) (lf 3539321) (lf 286727) (lf 286727)) (node (lf 10994520702000933650442) (lf 1135006070465789992) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1071978770998051014) (lf 122609640030244) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 112434676557187077582389332) (lf 801731996492808228) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 13624369291) (lf 13086916648) (lf 13624369291) (lf 13624369291)) (node (lf 64325524332597) (lf 1008905279020630068) (lf 64325524332597) (lf 64325524332597)) (node (lf 16711885015) (lf 1099000916973879352) (lf 16711885015) (lf 16711885015)) (node (lf 8255135803) (lf 828753598149492774) (lf 8255135803) (lf 8255135803))) (node (node (lf 1237129) (lf 1080969474624847936) (lf 1237129) (lf 1237129)) (node (lf 138001394393267) (lf 16643981396) (lf 138001394393267) (lf 138001394393267)) (node (lf 1013431976714764448) (lf 115461539594322) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 17249050873) (lf 7453367414664683094076) (lf 17249050873) (lf 17249050873))) (node (node (lf 1269903) (lf 131951059927056) (lf 1269903) (lf 1269903)) (node (lf 680003) (lf 1004393985495842824) (lf 680003) (lf 680003)) (node (lf 13282196226605860028456) (lf 7453331357280361742344) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3375425))) (node (node (node (lf 1335443) (lf 89619861667856) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 688168) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 1004411579695415334) (lf 1728595) (lf 1728595)) (node (lf 1135043461982748852) (lf 846777889042399268) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 9731956871) (lf 864790095440904244) (lf 9731956871) (lf 9731956871)) (node (lf 31339772698647) (lf 963870381587464246) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956933029675162) (lf 1004411581708681284) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658419804) (lf 1098969576329019430) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10537361555) (lf 113262784577614) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311925) (lf 138555109113976) (lf 68723839311925) (lf 68723839311925)) (node (lf 1925351) (lf 1044957723861254236) (lf 1925351) (lf 1925351)) (node (lf 3318163) (lf 8117477227315245695044) (lf 3318163) (lf 3318163))) (node (node (lf 12953329821) (lf 864776894657396764) (lf 12953329821) (lf 12953329821)) (node (lf 12027736550504384708614) (lf 1004421473286946824) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846250187) (lf 9002983960264349253640) (lf 16846250187) (lf 16846250187)) (lf 3244369))) (node (node (node (lf 4764803079) (lf 1116982327450206224) (lf 4764803079) (lf 4764803079)) (node (lf 1974465) (lf 1080987063388209192) (lf 1974465) (lf 1974465)) (node (lf 48933972369477) (lf 860290894866645042) (lf 48933972369477) (lf 48933972369477)) (node (lf 2039929) (lf 1098986069003108388) (lf 2039929) (lf 2039929))) (node (node (lf 720655664502898824) (lf 12215148598) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9076653868811560468630) (lf 8043744288718243676218) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555767837) (lf 107759388057668) (lf 53332555767837) (lf 53332555767837)) (node (lf 1007727) (lf 7969903264829696196658) (lf 1007727) (lf 1007727))) (node (node (lf 85837127663781805736280076) (lf 981902379597906006) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 106115557138589) (lf 1117010363385823316) (lf 106115557138589) (lf 106115557138589)) (node (lf 7852630117) (lf 7231754255613330292744) (lf 7852630117) (lf 7852630117)) (node (lf 3178789) (lf 9003002008747719229510) (lf 3178789) (lf 3178789))) (node (node (lf 10773348927599102173218) (lf 864776895999770652) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1053962173398212802) (lf 882782499154460684) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040943823) (lf 6936777489418304241676) (lf 16040943823) (lf 16040943823)) (lf 3539291))) (node (node (node (lf 1188972292462395396) (lf 963877533110681628) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 133602945179827) (lf 9297996781644673400884) (lf 133602945179827) (lf 133602945179827)) (node (lf 119311441649815) (lf 860290895269298232) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303956283609) (lf 7748398214159633039398) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1482899) (lf 107214866645050) (lf 1482899) (lf 1482899)) (node (lf 12416639157) (lf 1116998268757901376) (lf 12416639157) (lf 12416639157)) (node (lf 138553499295900) (lf 1004421477716131914) (lf 138553499295900) (lf 138553499295900)) (node (lf 2023647) (lf 882806689282687032) (lf 2023647) (lf 2023647))) (node (node (lf 270363) (lf 1135043456478969976) (lf 270363) (lf 270363)) (node (lf 1564855) (lf 9150666042126304673878) (lf 1564855) (lf 1564855)) (node (lf 16040927463) (lf 6936723444023752441864) (lf 16040927463) (lf 16040927463)) (node (lf 3162419) (lf 1098997064119713880) (lf 3162419) (lf 3162419))) (node (node (lf 1035927981061849222) (lf 981870486714220572) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 892997) (lf 122606686879780) (lf 892997) (lf 892997)) (node (lf 7718199347) (lf 8560172032700990390284) (lf 7718199347) (lf 7718199347)) (lf 3309929)))) (node (node (node (node (lf 1106053) (lf 3391869) (lf 1106053) (lf 1106053)) (node (lf 12550791339) (lf 1116992771199516712) (lf 12550791339) (lf 12550791339)) (node (lf 8781650092016033906830) (lf 122610311200804) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104933028083) (lf 909818389160312868) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9887580933094851559428) (lf 123158389325864) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11363716799950966136868) (lf 9298140896832749518900) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 51133398278219) (lf 1004411581171810364) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980598971) (lf 8117414160427787976742) (lf 16980598971) (lf 16980598971))) (node (node (lf 1319049) (lf 13825761358) (lf 1319049) (lf 1319049)) (node (lf 9224227824150620029098) (lf 131955757547606) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 843877) (lf 1099000918718709842) (lf 843877) (lf 843877)) (node (lf 17249018097) (lf 9002893916859104002108) (lf 17249018097) (lf 17249018097))) (node (node (lf 1564823) (lf 981863889644453904) (lf 1564823) (lf 1564823)) (node (lf 1728707) (lf 860288693024784392) (lf 1728707) (lf 1728707)) (node (lf 1117024664621465828) (lf 846751503984590856) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3522881))) (node (node (node (lf 2483101701) (lf 837759150552727568) (lf 2483101701) (lf 2483101701)) (node (lf 11142328850567594852366) (lf 16107044904) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 50033618214931) (lf 1004423674323501094) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986798647) (lf 1044936275599491108) (lf 7986798647) (lf 7986798647))) (node (node (lf 11745222791) (lf 107214463991860) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407855638) (lf 8265006138411358617658) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555817045) (lf 945863686705791044) (lf 53332555817045) (lf 53332555817045)) (node (lf 139105067245757) (lf 882798992701292586) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12550627475) (lf 1080977173353726030) (lf 12550627475) (lf 12550627475)) (node (lf 11658900736126696767540) (lf 1080977167783460942) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1990891) (lf 1098999268176199772) (lf 1990891) (lf 1990891)) (node (lf 3293449) (lf 7969939303522319876164) (lf 3293449) (lf 3293449))) (node (node (lf 1843361) (lf 6862999529118679597084) (lf 1843361) (lf 1843361)) (node (lf 1035945575865442498) (lf 74774039224328) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7584194667) (lf 828739301008506892) (lf 7584194667) (lf 7584194667)) (lf 3342675))) (node (node (node (lf 11208302727) (lf 107212853018652) (lf 11208302727) (lf 11208302727)) (node (lf 1466419) (lf 9297969756748374245422) (lf 1466419) (lf 1466419)) (node (lf 64327135158341) (lf 1004410480989077554) (lf 64327135158341) (lf 64327135158341)) (node (lf 66527500640313) (lf 972892974139195428) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5570256915) (lf 963877534855512118) (lf 5570256915) (lf 5570256915)) (node (lf 66524279136309) (lf 12885590080) (lf 66524279136309) (lf 66524279136309)) (node (lf 8389369941) (lf 1099000917779185732) (lf 8389369941) (lf 8389369941)) (node (lf 909407) (lf 9003056040948131495986) (lf 909407) (lf 909407))) (node (node (lf 12684861595) (lf 1008926176385433690) (lf 12684861595) (lf 12684861595)) (node (lf 139101174472861) (lf 1117012562409111636) (lf 139101174472861) (lf 139101174472861)) (node (lf 7852564517) (lf 747672307484622856) (lf 7852564517) (lf 7852564517)) (node (lf 3309861) (lf 8117540281008563880010) (lf 3309861) (lf 3309861))) (node (node (lf 1368103) (lf 9298023790048298139676) (lf 1368103) (lf 1368103)) (node (lf 8634058124478159274122) (lf 1004418175020449804) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040714415) (lf 7969822179145682452492) (lf 16040714415) (lf 16040714415)) (lf 3440993))) (node (node (node (lf 1138699) (lf 1080953531236483100) (lf 1138699) (lf 1138699)) (node (lf 8929061901273753084066) (lf 113261777895476) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9076798002144061571222) (lf 1004411580903374904) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303956185305) (lf 6936777503711955402790) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 98966516678788) (lf 1008913531397734458) (lf 98966516678788) (lf 98966516678788)) (node (lf 16711622839) (lf 9298167925027583557696) (lf 16711622839) (lf 16711622839)) (node (lf 778327) (lf 1044957722653294666) (lf 778327) (lf 778327)) (node (lf 9445859000902036996286) (lf 909828287046959160) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 221207) (lf 927820693310341136) (lf 221207) (lf 221207)) (node (lf 11806208975238779568160) (lf 9298167939321234718810) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040911047) (lf 8560036922513145774088) (lf 16040911047) (lf 16040911047)) (lf 3326259)) (node (node (lf 57727112241189) (lf 8043744272225569259548) (lf 57727112241189) (lf 57727112241189)) (node (lf 892941) (lf 105015708942372) (lf 892941) (lf 892941)) (node (lf 16443662515) (lf 7969903243938975268876) (lf 16443662515) (lf 16443662515)) (lf 3285391)))) (node (node (node (node (lf 1597573) (lf 3539325) (lf 1597573) (lf 1597573)) (node (lf 15772115115) (lf 12885426216) (lf 15772115115) (lf 15772115115)) (node (lf 7584096335) (lf 14966161444) (lf 7584096335) (lf 7584096335)) (node (lf 139104933028021) (lf 91266713174052) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10537279629) (lf 13087653934) (lf 10537279629) (lf 10537279629)) (node (lf 16443154611) (lf 9298023804341949300790) (lf 16443154611) (lf 16443154611)) (node (lf 138003542139091) (lf 1004421476776607804) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846250171) (lf 7969876236634862157862) (lf 16846250171) (lf 16846250171))) (node (node (lf 1777801) (lf 14631329882) (lf 1777801) (lf 1777801)) (node (lf 1548349) (lf 131956025983066) (lf 1548349) (lf 1548349)) (node (lf 942183) (lf 1044953867785855064) (lf 942183) (lf 942183)) (node (lf 17248952513) (lf 9002920938456868274236) (lf 17248952513) (lf 17248952513))) (node (node (lf 8191210140627507527822) (lf 8265105194513416765456) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 11953940565910645915652) (lf 882780300131205128) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136355549880548) (lf 882780301003620360) (lf 136355549880548) (lf 136355549880548)) (lf 3260741))) (node (node (node (lf 9463472261) (lf 10939924496) (lf 9463472261) (lf 9463472261)) (node (lf 96218744414351) (lf 1080977167783411752) (lf 96218744414351) (lf 96218744414351)) (node (lf 102158438020456222074355730) (lf 882810541734133802) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130775) (lf 972880879511109668) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187857) (lf 1008905283517022260) (lf 1187857) (lf 1187857)) (node (lf 135802102669491) (lf 12482936890) (lf 135802102669491) (lf 135802102669491)) (node (lf 6241869909) (lf 1004421477313478724) (lf 6241869909) (lf 6241869909)) (node (lf 1153060609606975676) (lf 9002839868166017318962) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14698373275) (lf 117660831105108) (lf 14698373275) (lf 14698373275)) (node (lf 106115557187741) (lf 9150548944137946316878) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990819) (lf 1099005865245966440) (lf 1990819) (lf 1990819)) (node (lf 3375389) (lf 8560262135479863541828) (lf 3375389) (lf 3375389))) (node (node (lf 303139) (lf 7084369465202851627036) (lf 303139) (lf 303139)) (node (lf 8486466157489704943750) (lf 105012755988492) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211023) (lf 1044912086343516172) (lf 7584211023) (lf 7584211023)) (lf 3359063))) (node (node (node (lf 11208417415) (lf 878301993364799516) (lf 11208417415) (lf 11208417415)) (node (lf 63225878470707) (lf 131953073193006) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327672045637) (lf 1004418177570586674) (lf 64327672045637) (lf 64327672045637)) (node (lf 113643749955258445145505848) (lf 1044956066809085988) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1466515) (lf 1008913531129298998) (lf 1466515) (lf 1466515)) (node (lf 35737953542185) (lf 131954281152576) (lf 35737953542185) (lf 35737953542185)) (node (lf 139103322218715) (lf 1004423676470984774) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105583) (lf 8560136028093227171896) (lf 2105583) (lf 2105583))) (node (node (lf 12684894365) (lf 1080987066810892384) (lf 12684894365) (lf 12684894365)) (node (lf 9298023808194401697948) (lf 1135030259721961556) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 16443547845) (lf 882780298319003656) (lf 16443547845) (lf 16443547845)) (node (lf 3424553) (lf 1098989367538319434) (lf 3424553) (lf 3424553))) (node (node (lf 30239724199943) (lf 123155772080156) (lf 30239724199943) (lf 30239724199943)) (node (lf 614413) (lf 1004423672578670604) (lf 614413) (lf 614413)) (node (lf 13577380161132323242088) (lf 7231970430594467725324) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3162467))) (node (node (node (lf 5033517067) (lf 98960543219752) (lf 5033517067) (lf 5033517067)) (node (lf 1482805) (lf 123157382692916) (lf 1482805) (lf 1482805)) (node (lf 53332287348821) (lf 972882535221231672) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445854497302812360888) (lf 8560090982201348735014) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1237139) (lf 1135014320964337722) (lf 1237139) (lf 1237139)) (node (lf 1116998273120780468) (lf 119860592590926) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1827031) (lf 1098989372571549770) (lf 1827031) (lf 1827031)) (node (lf 8658067553) (lf 972878681830260792) (lf 8658067553) (lf 8658067553))) (node (node (lf 778255) (lf 100065222246416) (lf 778255) (lf 778255)) (node (lf 11806492703664705568800) (lf 107764958093380) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15503777959) (lf 9002812823478508863496) (lf 15503777959) (lf 15503777959)) (lf 3424567)) (node (node (lf 31338833158153) (lf 9298275991627431346204) (lf 31338833158153) (lf 31338833158153)) (node (lf 7315628045) (lf 107764957872164) (lf 7315628045) (lf 7315628045)) (node (lf 16846315699) (lf 9002920912068589207564) (lf 16846315699) (lf 16846315699)) (lf 3309941))))) (node (node (node (node (node (lf 90117) (lf 3424633) (lf 90117) (lf 90117)) (node (lf 1400875) (lf 12080021544) (lf 1400875) (lf 1400875)) (node (lf 113813078204559) (lf 111063492804644) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867061) (lf 1044912086612508684) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11476787339) (lf 1335336) (lf 11476787339) (lf 11476787339)) (node (lf 64325524299827) (lf 7896134304032744914996) (lf 64325524299827) (lf 64325524299827)) (node (lf 1549304248486510676) (lf 105015709368376) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 2056315) (lf 7969822193439333613606) (lf 2056315) (lf 2056315))) (node (node (lf 12282159239) (lf 107215269298240) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550665754) (lf 14630469716) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890961569) (lf 1004423677276291154) (lf 123709890961569) (lf 123709890961569)) (node (lf 8657969249) (lf 1044936275868319800) (lf 8657969249) (lf 8657969249))) (node (node (lf 1564833) (lf 117657408552976) (lf 1564833) (lf 1564833)) (node (lf 565315) (lf 1004379691844468744) (lf 565315) (lf 565315)) (node (lf 108807751488355205487820840) (lf 8560117987306438590472) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3506491))) (node (node (node (lf 1204363) (lf 1597475) (lf 1204363) (lf 1204363)) (node (lf 1400973) (lf 1116998268757737512) (lf 1400973) (lf 1400973)) (node (lf 925713) (lf 882810541465698342) (lf 925713) (lf 925713)) (node (lf 1135043461982863540) (lf 972875381952888868) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 3154239495) (lf 819754099167117364) (lf 3154239495) (lf 3154239495)) (node (lf 1098981675520925874) (lf 136351656640566) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 120410684874907) (lf 1099000917242314812) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329366109) (lf 8560280133385698639910) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3959660571) (lf 16644595832) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860085) (lf 138553498501216) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990885) (lf 1098997069152944216) (lf 1990885) (lf 1990885)) (node (lf 3252619) (lf 7969885260326791331908) (lf 3252619) (lf 3252619))) (node (node (lf 6509830161) (lf 9150593946049359642640) (lf 6509830161) (lf 6509830161)) (node (lf 12027736550504854511682) (lf 1004413776705437704) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7181262891) (lf 9002956938666584981512) (lf 7181262891) (lf 7181262891)) (lf 3227975))) (node (node (node (lf 1613957) (lf 981891930814890000) (lf 1613957) (lf 1613957)) (node (lf 1974447) (lf 981902372551442472) (lf 1974447) (lf 1974447)) (node (lf 1089990970752647314) (lf 122606955888682) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577781943) (lf 909834881834975268) (lf 16577781943) (lf 16577781943))) (node (node (lf 88520417976457) (lf 1135014320561684532) (lf 88520417976457) (lf 88520417976457)) (node (lf 9076653869361651925158) (lf 9298086856935755857978) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718605853) (lf 1044942872669577284) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056887) (lf 882803390747803698) (lf 1056887) (lf 1056887))) (node (node (lf 10478020867438799962124) (lf 131954482479188) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 16980091067) (lf 981902372551442516) (lf 16980091067) (lf 16980091067)) (node (lf 7852597349) (lf 630578717038575624) (lf 7852597349) (lf 7852597349)) (node (lf 3359007) (lf 1044942872938086468) (lf 3359007) (lf 3359007))) (node (node (lf 1400995) (lf 9150422815860589019164) (lf 1400995) (lf 1400995)) (node (lf 129207314800843) (lf 1004403881369075724) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194343) (lf 8560036924712169029644) (lf 16175194343) (lf 16175194343)) (lf 3391835))) (node (node (node (lf 9740061023700435124228) (lf 927848736091652124) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 92487031319405306755432466) (lf 9297978767246163886132) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 119311441748167) (lf 122607492759602) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775456473) (lf 6936741474914936373286) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14161240211) (lf 12483584058) (lf 14161240211) (lf 14161240211)) (node (lf 94300641436780481776877608) (lf 9150512907644345892928) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 123160135155868) (lf 1099000917913403462) (lf 123160135155868) (lf 123160135155868)) (node (lf 2056415) (lf 7969876246530466807864) (lf 2056415) (lf 2056415))) (node (node (lf 14832607389) (lf 1135030264486920288) (lf 14832607389) (lf 14832607389)) (node (lf 516143) (lf 8855446079352376918102) (lf 516143) (lf 516143)) (node (lf 7986798631) (lf 1098953083654012936) (lf 7986798631) (lf 7986798631)) (node (lf 3457327) (lf 9003002018643323879512) (lf 3457327) (lf 3457327))) (node (node (lf 819750800901554310) (lf 7896134290838605381660) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6241738765) (lf 122604942622732) (lf 6241738765) (lf 6241738765)) (node (lf 7852679251) (lf 7453367388276404027404) (lf 7852679251) (lf 7852679251)) (lf 3539303)))) (node (node (node (node (lf 155659) (lf 3187075) (lf 155659) (lf 155659)) (node (lf 10994736881380318601250) (lf 837769590141796392) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 999912930287337614) (lf 118760074313764) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 112434676557187077582389300) (lf 828753594659684388) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 13624500363) (lf 117658683621416) (lf 13624500363) (lf 13624500363)) (node (lf 64325255864357) (lf 1135006070466052148) (lf 64325255864357) (lf 64325255864357)) (node (lf 16711950553) (lf 882810542942093372) (lf 16711950553) (lf 16711950553)) (node (lf 16980599027) (lf 9002839861568947552294) (lf 16980599027) (lf 16980599027))) (node (node (lf 1515671) (lf 1080971125838446656) (lf 1515671) (lf 1515671)) (node (lf 102816351084699) (lf 16912449620) (lf 102816351084699) (lf 102816351084699)) (node (lf 9445746397716005191840) (lf 115455969452114) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 17249050865) (lf 8117450201319434911804) (lf 17249050865) (lf 17249050865))) (node (node (lf 1564827) (lf 136349106503696) (lf 1564827) (lf 1564827)) (node (lf 1614019) (lf 860280996443275272) (lf 1614019) (lf 1614019)) (node (lf 136905372803303) (lf 7969840191345168711688) (lf 136905372803303) (lf 136905372803303)) (lf 3408193))) (node (node (node (lf 1597587) (lf 810737552788455440) (lf 1597587) (lf 1597587)) (node (lf 25841409253391) (lf 14362001448) (lf 25841409253391) (lf 25841409253391)) (node (lf 50033618231379) (lf 1004413778718703654) (lf 50033618231379) (lf 50033618231379)) (node (lf 2023543) (lf 882806686598234148) (lf 2023543) (lf 2023543))) (node (node (lf 13892722831) (lf 12080930868) (lf 13892722831) (lf 13892722831)) (node (lf 65424767508519) (lf 8043744286519220420662) (lf 65424767508519) (lf 65424767508519)) (node (lf 9224371956933029609626) (lf 909834889686761540) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658288700) (lf 9002812842170206535722) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10537361547) (lf 963883583041880142) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311901) (lf 963883575726997582) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990887) (lf 120959097733212) (lf 1990887) (lf 1990887)) (node (lf 3350935) (lf 8560199085085080240196) (lf 3350935) (lf 3350935))) (node (node (lf 15100813469) (lf 10469310492) (lf 15100813469) (lf 15100813469)) (node (lf 127008023109831) (lf 990896930509520904) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250155) (lf 8560280116893024223240) (lf 16846250155) (lf 16846250155)) (lf 3162451))) (node (node (node (lf 4765048839) (lf 1134996725959720976) (lf 4765048839) (lf 4765048839)) (node (lf 1974417) (lf 1135043453861691432) (lf 1974417) (lf 1974417)) (node (lf 64327403610195) (lf 1004406082942500914) (lf 64327403610195) (lf 64327403610195)) (node (lf 66528306077785) (lf 972886377069330468) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1204243) (lf 13087719478) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 9298167921729048674362) (lf 1515577) (lf 1515577)) (node (lf 8389402717) (lf 122608700719172) (lf 8389402717) (lf 8389402717)) (node (lf 1007711) (lf 9002920932959310135346) (lf 1007711) (lf 1007711))) (node (node (lf 10478164998020038606860) (lf 1008923977362178134) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 139101174472885) (lf 1135024762163740756) (lf 139101174472885) (lf 139101174472885)) (node (lf 7315693637) (lf 7453115184498247565320) (lf 7315693637) (lf 7315693637)) (node (lf 3195173) (lf 7969939306820854759498) (lf 3195173) (lf 3195173))) (node (node (lf 10773348921001831055364) (lf 8043645193033766928412) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 981897982089117834) (lf 1004410478438940684) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943791) (lf 9002812825677532119052) (lf 16040943791) (lf 16040943791)) (lf 3318163))) (node (node (node (lf 9731907719) (lf 981874339434151964) (lf 9731907719) (lf 9731907719)) (node (lf 102816619585683) (lf 105565196386356) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804116164807) (lf 1004406083345154104) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956283577) (lf 765703203366191142) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1286277) (lf 963877535123947578) (lf 1286277) (lf 1286277)) (node (lf 136901614297269) (lf 1135012667535818816) (lf 136901614297269) (lf 136901614297269)) (node (lf 1826911) (lf 1004423676739420234) (lf 1826911) (lf 1826911)) (node (lf 2023615) (lf 9002893914660080746552) (lf 2023615) (lf 2023615))) (node (node (lf 270359) (lf 1135043458626453624) (lf 270359) (lf 270359)) (node (lf 1564847) (lf 9298239994716249522262) (lf 1564847) (lf 1564847)) (node (lf 16577798375) (lf 7231871349203642138632) (lf 16577798375) (lf 16577798375)) (node (lf 3227955) (lf 1098999263142969436) (lf 3227955) (lf 3227955))) (node (node (lf 8486322024707295297670) (lf 1008892084881096732) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 565261) (lf 105014769303588) (lf 565261) (lf 565261)) (node (lf 16577896691) (lf 882782500026875916) (lf 16577896691) (lf 16577896691)) (lf 3342697)))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 1138821) (lf 1138821)) (node (lf 11745452171) (lf 864793387331960872) (lf 11745452171) (lf 11745452171)) (node (lf 794703) (lf 127556167467044) (lf 794703) (lf 794703)) (node (lf 136905641320629) (lf 972868784883023908) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 9731940491) (lf 131952334995496) (lf 9731940491) (lf 9731940491)) (node (lf 12416622771) (lf 9298167918430513791028) (lf 12416622771) (lf 12416622771)) (node (lf 104576584825608357357961242) (lf 1004413780195098684) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315739) (lf 8560136018197622521894) (lf 16846315739) (lf 16846315739))) (node (node (lf 1515681) (lf 13826023502) (lf 1515681) (lf 1515681)) (node (lf 9224227824150620029082) (lf 136353804124246) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 876645) (lf 990910678095855704) (lf 876645) (lf 876645)) (node (lf 17249018081) (lf 7969885255928744820796) (lf 17249018081) (lf 17249018081))) (node (node (lf 1826967) (lf 1008885487811330064) (lf 1826967) (lf 1826967)) (node (lf 1613893) (lf 1004403881100640264) (lf 1613893) (lf 1613893)) (node (lf 131957033582820) (lf 7453367386077380771848) (lf 131957033582820) (lf 131957033582820)) (lf 3547567))) (node (node (node (lf 4630585349) (lf 878304191582781456) (lf 4630585349) (lf 4630585349)) (node (lf 11142328850567594819598) (lf 16643981352) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102158438020456222141603906) (lf 105014501408806) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7986667575) (lf 101162317971492) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892706439) (lf 963869287243235380) (lf 13892706439) (lf 13892706439)) (node (lf 93696104730989123407757334) (lf 9150449853951027707962) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510321755) (lf 945863680263340100) (lf 6510321755) (lf 6510321755)) (node (lf 141304224719069) (lf 9003001993354556440618) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14698111123) (lf 1135020366734786638) (lf 14698111123) (lf 14698111123)) (node (lf 11658900734477227950108) (lf 1117005965339295822) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1925315) (lf 127556167499880) (lf 1925315) (lf 1925315)) (node (lf 3326217) (lf 8117513256112264724548) (lf 3326217) (lf 3326217))) (node (node (lf 15100813457) (lf 7084360458003596869660) (lf 15100813457) (lf 15100813457)) (node (lf 963883583311200390) (lf 122604674187272) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8389533805) (lf 846753699786424332) (lf 8389533805) (lf 8389533805)) (lf 3375445))) (node (node (node (lf 13355786375) (lf 878297595318222876) (lf 13355786375) (lf 13355786375)) (node (lf 32439284441139) (lf 105564793733166) (lf 32439284441139) (lf 32439284441139)) (node (lf 51133264076869) (lf 891817741525762098) (lf 51133264076869) (lf 51133264076869)) (node (lf 113643749955258445950943288) (lf 990910671452045348) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5570453523) (lf 981884785264377910) (lf 5570453523) (lf 5570453523)) (node (lf 35737953558569) (lf 117660629778496) (lf 35737953558569) (lf 35737953558569)) (node (lf 6241820701) (lf 1004413780866187334) (lf 6241820701) (lf 6241820701)) (node (lf 115457138689183988937637950) (lf 1098976173398786098) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14832345243) (lf 1080983770423492698) (lf 14832345243) (lf 14832345243)) (node (lf 12685058205) (lf 1135026961187029076) (lf 12685058205) (lf 12685058205)) (node (lf 6778560549) (lf 801715503818375176) (lf 6778560549) (lf 6778560549)) (node (lf 3326245) (lf 972888577434910794) (lf 3326245) (lf 3326245))) (node (node (lf 30239724216359) (lf 113260167282716) (lf 30239724216359) (lf 30239724216359)) (node (lf 614469) (lf 972882532268441612) (lf 614469) (lf 614469)) (node (lf 8855513644349823500462) (lf 8117396131735627300876) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3490145))) (node (node (node (lf 1812045835) (lf 1080971123422527516) (lf 1812045835) (lf 1812045835)) (node (lf 8929043885775664726162) (lf 12080283700) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798002144061472918) (lf 1004413779926663224) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303956185273) (lf 7231925408891845099558) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1237015) (lf 1080966176089964602) (lf 1237015) (lf 1237015)) (node (lf 12953526453) (lf 9298276011418640646208) (lf 12953526453) (lf 12953526453)) (node (lf 778319) (lf 111063493083210) (lf 778319) (lf 778319)) (node (lf 2105473) (lf 7969939296925250109496) (lf 2105473) (lf 2105473))) (node (node (lf 221199) (lf 1008885487810969616) (lf 221199) (lf 221199)) (node (lf 11806492703664705601592) (lf 9150666047623862812768) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040911015) (lf 747672312182259720) (lf 16040911015) (lf 16040911015)) (lf 3375413)) (node (node (lf 31338833174537) (lf 8855401011470265925660) (lf 31338833174537) (lf 31338833174537)) (node (lf 7315628101) (lf 122607894986788) (lf 7315628101) (lf 7315628101)) (node (lf 16577880275) (lf 8117477196528920117260) (lf 16577880275) (lf 16577880275)) (lf 3482023)))) (node (node (node (node (lf 1138823) (lf 3359103) (lf 1138823) (lf 1138823)) (node (lf 15771984011) (lf 105558753935400) (lf 15771984011) (lf 15771984011)) (node (lf 6510206993) (lf 134155384815652) (lf 6510206993) (lf 6510206993)) (node (lf 136905641205941) (lf 1098969576328445988) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10537246853) (lf 927848737299611694) (lf 10537246853) (lf 10537246853)) (node (lf 12685090997) (lf 12214501430) (lf 12685090997) (lf 12685090997)) (node (lf 138003542139083) (lf 1004423675799896124) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846119099) (lf 882796793678037030) (lf 16846119099) (lf 16846119099))) (node (node (lf 1777849) (lf 15033720928) (lf 1777849) (lf 1777849)) (node (lf 35738222026805) (lf 136354072559706) (lf 35738222026805) (lf 35738222026805)) (node (lf 942187) (lf 1044957723592818776) (lf 942187) (lf 942187)) (node (lf 17248821441) (lf 8560262131081817030716) (lf 17248821441) (lf 17248821441))) (node (node (lf 2214830097) (lf 8855401004873196158992) (lf 2214830097) (lf 2214830097)) (node (lf 15302435010) (lf 1004410478170505224) (lf 15302435010) (lf 15302435010)) (node (lf 1925227) (lf 7969885227341442498568) (lf 1925227) (lf 1925227)) (lf 3293509))) (node (node (node (lf 1122437) (lf 13087408144) (lf 1122437) (lf 1122437)) (node (lf 131403384938639) (lf 1135020364117164072) (lf 131403384938639) (lf 131403384938639)) (node (lf 133605361377491) (lf 882798991828877354) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130743) (lf 990895278289027108) (lf 16712130743) (lf 16712130743))) (node (node (lf 1140957193) (lf 1008913530995081268) (lf 1140957193) (lf 1140957193)) (node (lf 101717107859607) (lf 123157785346106) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718605909) (lf 990899682979577924) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445872513900345000124) (lf 7453331380370105925682) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8043618171440365453450) (lf 119857706909780) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139101174472891) (lf 9298122896727891165262) (lf 139101174472891) (lf 139101174472891)) (node (lf 1597603) (lf 1099005867393450088) (lf 1597603) (lf 1597603)) (node (lf 3391773) (lf 972885278900027460) (lf 3391773) (lf 3391773))) (node (node (lf 319523) (lf 7084387479601361141788) (lf 319523) (lf 319523)) (node (lf 1663051) (lf 122604942032908) (lf 1663051) (lf 1663051)) (node (lf 7584210991) (lf 76973061996556) (lf 7584210991) (lf 7584210991)) (lf 3408215))) (node (node (node (lf 13355901063) (lf 837759151358033948) (lf 13355901063) (lf 13355901063)) (node (lf 63225878437907) (lf 136351119769646) (lf 63225878437907) (lf 63225878437907)) (node (lf 12544308438262711230546) (lf 972882534818578482) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 113643749955257345633878072) (lf 127550597431332) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1728659) (lf 1080963977066709046) (lf 1728659) (lf 1728659)) (node (lf 66524816023605) (lf 136352327729216) (lf 66524816023605) (lf 66524816023605)) (node (lf 123709890977949) (lf 1044957722384859206) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105567) (lf 846777892263657528) (lf 2105567) (lf 2105567))) (node (node (lf 14832378013) (lf 1080987068958376032) (lf 14832378013) (lf 14832378013)) (node (lf 1564735) (lf 8265123247394833252438) (lf 1564735) (lf 1564735)) (node (lf 134155989721284) (lf 972852292208590856) (lf 134155989721284) (lf 134155989721284)) (node (lf 3162411) (lf 8117540285406610391122) (lf 3162411) (lf 3162411))) (node (node (lf 56628540203047) (lf 131951865233436) (lf 56628540203047) (lf 56628540203047)) (node (lf 6241738821) (lf 1044940126306500620) (lf 6241738821) (lf 6241738821)) (node (lf 16175194345) (lf 7305757406889440149516) (lf 16175194345) (lf 16175194345)) (lf 3195235))) (node (node (node (lf 9597722763) (lf 102265520603176) (lf 9597722763) (lf 9597722763)) (node (lf 33538930286643) (lf 131953475846196) (lf 33538930286643) (lf 33538930286643)) (node (lf 66526426882133) (lf 1004421476508172344) (lf 66526426882133) (lf 66526426882133)) (node (lf 9445854497302812229816) (lf 801732000385220646) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1237127) (lf 12886237248) (lf 1237127) (lf 1237127)) (node (lf 1531963) (lf 123159127523406) (lf 1531963) (lf 1531963)) (node (lf 1827023) (lf 1099000918181838922) (lf 1827023) (lf 1827023)) (node (lf 8658067521) (lf 9002983986652628320312) (lf 8658067521) (lf 8658067521))) (node (node (lf 86441664369572614215221262) (lf 102264245534736) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12953559225) (lf 111063492976714) (lf 12953559225) (lf 12953559225)) (node (lf 9076870068535266164902) (lf 6936804508817045258248) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473719)) (node (node (lf 57728185999397) (lf 11677319208) (lf 57728185999397) (lf 57728185999397)) (node (lf 1695823) (lf 107758515421220) (lf 1695823) (lf 1695823)) (node (lf 16309182643) (lf 8560262104693537964044) (lf 16309182643) (lf 16309182643)) (lf 3342709))))) (node (node (node (node (node (lf 155653) (lf 3449251) (lf 155653) (lf 155653)) (node (lf 32438747488267) (lf 98961684070440) (lf 32438747488267) (lf 32438747488267)) (node (lf 131405532717199) (lf 122609103093796) (lf 131405532717199) (lf 131405532717199)) (node (lf 66528305913909) (lf 1098955282677858316) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 13624270987) (lf 1597480) (lf 13624270987) (lf 13624270987)) (node (lf 64324987412517) (lf 8043708256622689763380) (lf 64324987412517) (lf 64324987412517)) (node (lf 136904298930391) (lf 122607895412792) (lf 136904298930391) (lf 136904298930391)) (node (lf 8389615707) (lf 8117396146029278461990) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429642887) (lf 981890282822516800) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550600218) (lf 15033172052) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 141302345474209) (lf 1044950569250971730) (lf 141302345474209) (lf 141302345474209)) (node (lf 8657969217) (lf 9003056044246666379320) (lf 8657969217) (lf 8657969217))) (node (node (lf 1826977) (lf 119856431841296) (lf 1826977) (lf 1826977)) (node (lf 581699) (lf 105012487553032) (lf 581699) (lf 581699)) (node (lf 13282160193960349040680) (lf 828737105475076104) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3277117))) (node (node (node (lf 1335435) (lf 123156241842243) (lf 1335435) (lf 1335435)) (node (lf 1548429) (lf 1135012667535654952) (lf 1548429) (lf 1548429)) (node (lf 7584096273) (lf 882796792805621798) (lf 7584096273) (lf 7584096273)) (node (lf 1117027414004498612) (lf 1044932977064558628) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 5301985295) (lf 819754092724666420) (lf 5301985295) (lf 5301985295)) (node (lf 1499191) (lf 7896134305132256542774) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675210) (lf 891820491177246788) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329366077) (lf 9003001991155533185062) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6107144219) (lf 16912769148) (lf 6107144219) (lf 6107144219)) (node (lf 68723570860061) (lf 136355548954736) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876163) (lf 1099000919121363032) (lf 1876163) (lf 1876163)) (node (lf 3285391) (lf 9002902928456405270596) (lf 3285391) (lf 3285391))) (node (node (lf 6510092321) (lf 9150666003643397701648) (lf 6510092321) (lf 6510092321)) (node (lf 12027664488512300269574) (lf 945860934235734024) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040943819) (lf 8117540244724680163336) (lf 16040943819) (lf 16040943819)) (lf 3293511))) (node (node (node (lf 1105927) (lf 1008895936393117712) (lf 1105927) (lf 1105927)) (node (lf 16174669969) (lf 1008923970718318632) (lf 16174669969) (lf 16174669969)) (node (lf 8929206034056095482002) (lf 860288695843356722) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577650871) (lf 972885277557686308) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731940489) (lf 837769597188259894) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651925142) (lf 1116994970223018042) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321749) (lf 1044957722250641476) (lf 6510321749) (lf 6510321749)) (node (lf 1056863) (lf 9002893911361545863218) (lf 1056863) (lf 1056863))) (node (node (lf 10478164982626875817996) (lf 136352529055828) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 139100906021021) (lf 1008923970718318676) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047258181) (lf 6124949611188743929864) (lf 7047258181) (lf 7047258181)) (node (lf 3440927) (lf 1098986069003436100) (lf 3440927) (lf 3440927))) (node (node (lf 1466531) (lf 9297996768450533867548) (lf 1466531) (lf 1466531)) (node (lf 120410416439435) (lf 1004406080392364044) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194319) (lf 9002758782482003574796) (lf 16175194319) (lf 16175194319)) (lf 3440987))) (node (node (node (lf 1188959098322862084) (lf 89620667334684) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 102816619602099) (lf 7084387492795500675124) (lf 102816619602099) (lf 102816619602099)) (node (lf 135804250415315) (lf 1098983324385181746) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775456441) (lf 7231889380094826070054) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14161436819) (lf 13087752250) (lf 14161436819) (lf 14161436819)) (node (lf 11511308765289750364200) (lf 9298086860234290741312) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1135030266232520860) (lf 1004418179181199434) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056383) (lf 8117450199120411656248) (lf 2056383) (lf 2056383))) (node (node (lf 121508719730829) (lf 1117024662070427760) (lf 121508719730829) (lf 121508719730829)) (node (lf 1581247) (lf 9150593984532266614870) (lf 1581247) (lf 1581247)) (node (lf 6912794663) (lf 6567788562548890320904) (lf 6912794663) (lf 6912794663)) (node (lf 3506479) (lf 1044953868054364248) (lf 3506479) (lf 3506479))) (node (node (lf 1035927981531652258) (lf 9150512887853136592924) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7315480589) (lf 1098983321835044876) (lf 7315480589) (lf 7315480589)) (node (lf 7852679219) (lf 7969876222341210996748) (lf 7852679219) (lf 7852679219)) (lf 3178857)))) (node (node (node (node (lf 548883) (lf 3219847) (lf 548883) (lf 548883)) (node (lf 10994736874783047434250) (lf 864791188308672552) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1071978770998050958) (lf 122610042732580) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 112434528969722038816768052) (lf 846767993437601828) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1155085) (lf 119857706909736) (lf 1155085) (lf 1155085)) (node (lf 64325524299813) (lf 8043744285419708792884) (lf 64325524299813) (lf 64325524299813)) (node (lf 136354476007638) (lf 882808887433527356) (lf 136354476007638) (lf 136354476007638)) (node (lf 16980599019) (lf 7231970444888118886438) (lf 16980599019) (lf 16980599019))) (node (node (lf 1777815) (lf 1116998271643877440) (lf 1777815) (lf 1777815)) (node (lf 138001260109979) (lf 119861129461846) (lf 138001260109979) (lf 138001260109979)) (node (lf 1153045214564941984) (lf 122609640243282) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249050849) (lf 8560172059089269456956) (lf 17249050849) (lf 17249050849))) (node (node (lf 1826971) (lf 138548129792016) (lf 1826971) (lf 1826971)) (node (lf 1630403) (lf 860285394489851912) (lf 1630403) (lf 1630403)) (node (lf 136905372803301) (lf 8117414143935113560072) (lf 136905372803301) (lf 136905372803301)) (lf 3440961))) (node (node (node (lf 7158066364012550996100) (lf 878300893047848976) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026049810471) (lf 14630469672) (lf 61026049810471) (lf 61026049810471)) (node (lf 63227757764691) (lf 1004418176765280294) (lf 63227757764691) (lf 63227757764691)) (node (lf 8121147479) (lf 972878680487821348) (lf 8121147479) (lf 8121147479))) (node (node (lf 11745222795) (lf 13087703092) (lf 11745222795) (lf 11745222795)) (node (lf 65424633258023) (lf 105565599039546) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956382669815962) (lf 909834883244310596) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672121417788) (lf 8560136020396645777450) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550643867) (lf 981897981551394894) (lf 12550643867) (lf 12550643867)) (node (lf 68723570810909) (lf 981897974504915022) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892547) (lf 120953527591004) (lf 1892547) (lf 1892547)) (node (lf 3178761) (lf 909834884116725828) (lf 3178761) (lf 3178761))) (node (node (lf 1319057) (lf 1134992876326158364) (lf 1319057) (lf 1319057)) (node (lf 118211393151111) (lf 1044940126038065160) (lf 118211393151111) (lf 118211393151111)) (node (lf 15772246187) (lf 1044909887589253128) (lf 15772246187) (lf 15772246187)) (lf 3195219))) (node (node (node (lf 9597689991) (lf 1135014318145765392) (lf 9597689991) (lf 9597689991)) (node (lf 16174817425) (lf 6715425586424339398702) (lf 16174817425) (lf 16174817425)) (node (lf 51132995625029) (lf 882810542271004722) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528306077753) (lf 972888576092618788) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3422740499) (lf 927848737836482614) (lf 3422740499) (lf 3422740499)) (node (lf 35737953558581) (lf 9298276008120105762874) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321693) (lf 1098986074036666436) (lf 6510321693) (lf 6510321693)) (node (lf 974959) (lf 9002983983354093436978) (lf 974959) (lf 974959))) (node (node (lf 10478164998020239958028) (lf 1080981571400237142) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12953559197) (lf 1008926169741606996) (lf 12953559197) (lf 12953559197)) (node (lf 7315693605) (lf 8559919828922833928200) (lf 7315693605) (lf 7315693605)) (node (lf 3227941) (lf 8117513259410799607882) (lf 3227941) (lf 3227941))) (node (node (lf 88255274414891845003001860) (lf 8265006121918684200988) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1053955576127045770) (lf 1004411577950584844) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040911055) (lf 7231952416195958210572) (lf 16040911055) (lf 16040911055)) (lf 3375457))) (node (node (node (lf 9731907717) (lf 1008895937198424092) (lf 9731907717) (lf 9731907717)) (node (lf 133603213631667) (lf 864790090139303988) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798002144061571270) (lf 882810542673657912) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905641238745) (lf 9002776811174164250662) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1482909) (lf 981891933633462330) (lf 1482909) (lf 1482909)) (node (lf 12953526455) (lf 8043744292016778559552) (lf 12953526455) (lf 12953526455)) (node (lf 794719) (lf 1044946177043005514) (lf 794719) (lf 794719)) (node (lf 1958111) (lf 7969885253729721565240) (lf 1958111) (lf 1958111))) (node (node (lf 270351) (lf 85771570872336) (lf 270351) (lf 270351)) (node (lf 1581121) (lf 9298276023513268551766) (lf 1581121) (lf 1581121)) (node (lf 15638257863) (lf 7969741112153366380552) (lf 15638257863) (lf 15638257863)) (lf 3277107)) (node (node (lf 31338833174565) (lf 1116978477548601372) (lf 31338833174565) (lf 31338833174565)) (node (lf 893021) (lf 105015306240036) (lf 893021) (lf 893021)) (node (lf 16846332147) (lf 9002893890470824935436) (lf 16846332147) (lf 16846332147)) (lf 3178861)))) (node (node (node (node (lf 1204357) (lf 3441021) (lf 1204357) (lf 1204357)) (node (lf 15772016811) (lf 12482723880) (lf 15772016811) (lf 15772016811)) (node (lf 925775) (lf 12818677796) (lf 925775) (lf 925775)) (node (lf 139104664576181) (lf 990883183660941348) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10537246859) (lf 138549404860456) (lf 10537246859) (lf 10537246859)) (node (lf 134702591025331) (lf 105565330604086) (lf 134702591025331) (lf 134702591025331)) (node (lf 104576584825608357357895706) (lf 1004418178241675324) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315707) (lf 846767996659007526) (lf 16846315707) (lf 16846315707))) (node (node (lf 1777825) (lf 1597524) (lf 1777825) (lf 1777825)) (node (lf 9224227824150619963546) (lf 138552827412566) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942181) (lf 990910671653404760) (lf 942181) (lf 942181)) (node (lf 17249018049) (lf 8117477222917199183932) (lf 17249018049) (lf 17249018049))) (node (node (lf 1564815) (lf 1080943082922999824) (lf 1564815) (lf 1564815)) (node (lf 6778691653) (lf 1004406080123928584) (lf 6778691653) (lf 6778691653)) (node (lf 136355080093924) (lf 7969876220142187741192) (lf 136355080093924) (lf 136355080093924)) (lf 3178821))) (node (node (node (lf 2483134469) (lf 864780748316999696) (lf 2483134469) (lf 2483134469)) (node (lf 11745452199) (lf 16912449576) (lf 11745452199) (lf 11745452199)) (node (lf 102158438002440724053245970) (lf 122606687453222) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130803) (lf 1098979471933243428) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892968591) (lf 981883680853491747) (lf 13892968591) (lf 13892968591)) (node (lf 101717107957927) (lf 9298023806540972556346) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057755) (lf 1004418178778546244) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104664395965) (lf 6936804531906789441586) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12550627467) (lf 1135020368882270286) (lf 12550627467) (lf 12550627467)) (node (lf 106115557187765) (lf 1135020364117213262) (lf 106115557187765) (lf 106115557187765)) (node (lf 1925283) (lf 127550597431391) (lf 1925283) (lf 1925283)) (node (lf 3293453) (lf 9002956971651933814852) (lf 3293453) (lf 3293453))) (node (node (lf 15101075617) (lf 98966515908636) (lf 15101075617) (lf 15101075617)) (node (lf 1035941177349128326) (lf 1098983321566609416) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13429788193594314408036) (lf 882782497342259212) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3490133))) (node (node (node (lf 11208351879) (lf 810737553593761820) (lf 11208351879) (lf 11208351879)) (node (lf 30240126951443) (lf 11677630510) (lf 30240126951443) (lf 30240126951443)) (node (lf 64327672078421) (lf 1004411580500721714) (lf 64327672078421) (lf 64327672078421)) (node (lf 113643749955258445950812216) (lf 1044953867785797668) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1237139) (lf 981891933365026870) (lf 1237139) (lf 1237139)) (node (lf 66524816023607) (lf 119859653066816) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718556701) (lf 1004418178912763974) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105595) (lf 7231970454783723536440) (lf 2105595) (lf 2105595))) (node (node (lf 121506572230797) (lf 1135026963804553306) (lf 121506572230797) (lf 121506572230797)) (node (lf 16980091061) (lf 1080987063388209236) (lf 16980091061) (lf 16980091061)) (node (lf 16443580645) (lf 828737101985251336) (lf 16443580645) (lf 16443580645)) (node (lf 3162407) (lf 9002983996548232970314) (lf 3162407) (lf 3162407))) (node (node (lf 25841275035655) (lf 10469670940) (lf 25841275035655) (lf 25841275035655)) (node (lf 761931) (lf 1004421473555382284) (lf 761931) (lf 761931)) (node (lf 1974385) (lf 8560117989505461846028) (lf 1974385) (lf 1974385)) (lf 3514795))) (node (node (node (lf 2885787659) (lf 1134996726765027356) (lf 2885787659) (lf 2885787659)) (node (lf 8929061900174174208146) (lf 117659824472116) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9076798001593970114710) (lf 945860937456959544) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136904835801273) (lf 7453286337776762372134) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 3691175955) (lf 1135009371618508858) (lf 3691175955) (lf 3691175955)) (node (lf 16711622837) (lf 13825114190) (lf 16711622837) (lf 16711622837)) (node (lf 1843423) (lf 111057922941002) (lf 1843423) (lf 1843423)) (node (lf 8658067577) (lf 8117540271112959230008) (lf 8658067577) (lf 8658067577))) (node (node (lf 778267) (lf 1080943082922639376) (lf 778267) (lf 778267)) (node (lf 96718788228421268288241696) (lf 105012488036360) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577781959) (lf 6936741458422261956616) (lf 16577781959) (lf 16577781959)) (lf 3424565)) (node (node (lf 57728185999399) (lf 8265123215508996046876) (lf 57728185999399) (lf 57728185999399)) (node (lf 6241689613) (lf 105015977410596) (lf 6241689613) (lf 6241689613)) (node (lf 16577880243) (lf 8560199054298754662412) (lf 16577880243) (lf 16577880243)) (lf 3539313)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (node (lf 102816082649227) (lf 963875879145439272) (lf 102816082649227) (lf 102816082649227)) (node (lf 7583948817) (lf 1004400584578973734) (lf 7583948817) (lf 7583948817)) (node (lf 139104664461493) (lf 846770192460890148) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 702640716170477700) (lf 107214061338670) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 134702859493557) (lf 117659958689846) (lf 134702859493557) (lf 134702859493557)) (node (lf 121510733373595) (lf 1044940129527726140) (lf 121510733373595) (lf 121510733373595)) (node (lf 9298289549712696230074) (lf 909818391442309158) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14563942537) (lf 15033983072) (lf 14563942537) (lf 14563942537)) (node (lf 35738222026781) (lf 138553095848026) (lf 35738222026781) (lf 35738222026781)) (node (lf 106994141370981130044981282) (lf 118760074477656) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162371) (lf 9002983988851651575868) (lf 3162371) (lf 3162371))) (node (node (lf 4362346525) (lf 9150548910053085855760) (lf 4362346525) (lf 4362346525)) (node (lf 13222035588) (lf 891817738707189768) (lf 13222035588) (lf 13222035588)) (node (lf 7315742795) (lf 7969903241739952013320) (lf 7315742795) (lf 7315742795)) (lf 3342661))) (node (node (node (lf 13221568645) (lf 927848735286345744) (lf 13221568645) (lf 13221568645)) (node (lf 8781505959233624260750) (lf 131948912214056) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1089990970954113218) (lf 1004410480452206634) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577880279) (lf 1044938474622779428) (lf 16577880279) (lf 16577880279))) (node (node (lf 10035172900632860393480) (lf 1080962877555081268) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 135802102669479) (lf 131953878499386) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398294557) (lf 990899676537126980) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153060609606779068) (lf 7969840214434912895026) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1286173) (lf 119859854393428) (lf 1286173) (lf 1286173)) (node (lf 12685107381) (lf 9150666037728258162766) (lf 12685107381) (lf 12685107381)) (node (lf 8929278100447367282850) (lf 134153237332076) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440925) (lf 9002983993249698086980) (lf 3440925) (lf 3440925))) (node (node (lf 352291) (lf 102265050841116) (lf 352291) (lf 352291)) (node (lf 6107553867) (lf 1004393985764278284) (lf 6107553867) (lf 6107553867)) (node (lf 7449927727) (lf 6789149493632830849036) (lf 7449927727) (lf 7449927727)) (lf 3178841))) (node (node (node (lf 13356032135) (lf 864780749122306076) (lf 13356032135) (lf 13356032135)) (node (lf 92484965266054652776169490) (lf 9298086850338686091310) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 12544308438262711230532) (lf 1004421476105519154) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 136905775554793) (lf 1099005860212703268) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12013723795) (lf 1116992774085738550) (lf 12013723795) (lf 12013723795)) (node (lf 66524279119913) (lf 138551351017536) (lf 66524279119913) (lf 66524279119913)) (node (lf 139103053766813) (lf 108864469827654) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105535) (lf 9002857885863061717048) (lf 2105535) (lf 2105535))) (node (node (lf 121506840682637) (lf 1117015863829921888) (lf 121506840682637) (lf 121506840682637)) (node (lf 532543) (lf 8855419057754612645974) (lf 532543) (lf 532543)) (node (lf 1892455) (lf 990866690986508296) (lf 1892455) (lf 1892455)) (node (lf 3244331) (lf 9002984000946279481426) (lf 3244331) (lf 3244331))) (node (node (lf 88859811120682653817520134) (lf 136349911810076) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7315480645) (lf 1044957718492545036) (lf 7315480645) (lf 7315480645)) (node (lf 17248952553) (lf 8560136003903971360780) (lf 17248952553) (lf 17248952553)) (lf 3260771))) (node (node (node (lf 10403029131) (lf 107214866432040) (lf 10403029131) (lf 10403029131)) (node (lf 31339638579237) (lf 136351522422836) (lf 31339638579237) (lf 31339638579237)) (node (lf 66526963769431) (lf 990896933730746424) (lf 66526963769431) (lf 66526963769431)) (node (lf 9187586568371679461560) (lf 9002812839971183280166) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1499287) (lf 13087801408) (lf 1499287) (lf 1499287)) (node (lf 33539064487979) (lf 131955220676686) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510321753) (lf 972892981051457618) (lf 6510321753) (lf 6510321753)) (node (lf 8658034801) (lf 8560280143281303289912) (lf 8658034801) (lf 8658034801))) (node (node (lf 1319067) (lf 105562780467216) (lf 1319067) (lf 1319067)) (node (lf 17248559293) (lf 115461539487826) (lf 17248559293) (lf 17248559293)) (node (lf 1908841) (lf 7231952413996934955016) (lf 1908841) (lf 1908841)) (lf 3277113)) (node (node (lf 57727112224777) (lf 819754091852234792) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302214727) (lf 122608700391460) (lf 5302214727) (lf 5302214727)) (node (lf 2007157) (lf 972854492574449676) (lf 2007157) (lf 2007157)) (lf 3252619))))) (node (node (node (node (node (lf 155655) (lf 3506553) (lf 155655) (lf 155655)) (node (lf 58827831894059) (lf 1008905279020367912) (lf 58827831894059) (lf 58827831894059)) (node (lf 131405532684431) (lf 115461539381284) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727329169461) (lf 765703198936973348) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 11476885643) (lf 10939433000) (lf 11476885643) (lf 11476885643)) (node (lf 33538930286629) (lf 9298086853637220974644) (lf 33538930286629) (lf 33538930286629)) (node (lf 15101272279) (lf 1098983324787834936) (lf 15101272279) (lf 15101272279)) (node (lf 8389615675) (lf 8560118003799113007142) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429905047) (lf 1008911880586788928) (lf 14429905047) (lf 14429905047)) (node (lf 103916399648923) (lf 16107044948) (lf 103916399648923) (lf 103916399648923)) (node (lf 1153045214564942040) (lf 1044957723190165586) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 8657838145) (lf 1098979471933669432) (lf 8657838145) (lf 8657838145))) (node (node (lf 1269911) (lf 123154966773776) (lf 1269911) (lf 1269911)) (node (lf 614467) (lf 122604673597448) (lf 614467) (lf 614467)) (node (lf 13282196222757368004648) (lf 9002839845076273135624) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3350935))) (node (node (node (lf 1597579) (lf 734172510832263184) (lf 1597579) (lf 1597579)) (node (lf 12617859212) (lf 13825065000) (lf 12617859212) (lf 12617859212)) (node (lf 1513271053890732048) (lf 1004410480183771174) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 1135041812513980596) (lf 1098976173398310948) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 9731956875) (lf 878304193998700596) (lf 9731956875) (lf 9731956875)) (node (lf 31339772796967) (lf 9298086854736732602422) (lf 31339772796967) (lf 31339772796967)) (node (lf 8191345281055680184474) (lf 891820484734795844) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329235005) (lf 1044926380263669798) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6107389979) (lf 16913031292) (lf 6107389979) (lf 6107389979)) (node (lf 35738221977629) (lf 138554572243056) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876131) (lf 1044956066809110620) (lf 1876131) (lf 1876131)) (node (lf 3293443) (lf 7969903274725300846660) (lf 3293443) (lf 3293443))) (node (node (lf 1319069) (lf 837755296490520604) (lf 1319069) (lf 1319069)) (node (lf 12027736546106338197510) (lf 1004418174752014344) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943787) (lf 8560262102494514708488) (lf 16040943787) (lf 16040943787)) (lf 3211601))) (node (node (node (lf 2617319431) (lf 1008913528579162128) (lf 2617319431) (lf 2617319431)) (node (lf 1581201) (lf 1117010363385823272) (lf 1581201) (lf 1581201)) (node (lf 51133264076883) (lf 1004403883919212594) (lf 51133264076883) (lf 51133264076883)) (node (lf 9150697582724241866934) (lf 107759387836452) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10805715085) (lf 864791194952532022) (lf 10805715085) (lf 10805715085)) (node (lf 9076653869361651826838) (lf 1135009369000935482) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725987057749) (lf 107764958199876) (lf 68725987057749) (lf 68725987057749)) (node (lf 1007735) (lf 9002902918560800620594) (lf 1007735) (lf 1007735))) (node (node (lf 10478164998020239958042) (lf 138551552344148) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12953559221) (lf 1080981565829988436) (lf 12953559221) (lf 12953559221)) (node (lf 7047258149) (lf 6936606350433440595976) (lf 7047258149) (lf 7047258149)) (node (lf 3490079) (lf 7748542346939895201862) (lf 3490079) (lf 3490079))) (node (node (lf 10773132748219717271556) (lf 105563585773596) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 129206509461643) (lf 882810539720867852) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175194287) (lf 6936741460621285212172) (lf 16175194287) (lf 16175194287)) (lf 3490139))) (node (node (node (lf 9740061023700435124228) (lf 107212853379100) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 100617462112403) (lf 102266661453876) (lf 100617462112403) (lf 100617462112403)) (node (lf 135804250415303) (lf 1099000916571226162) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303956283625) (lf 7453250308979743342630) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1286291) (lf 927848738104918074) (lf 1286291) (lf 1286291)) (node (lf 106115288719541) (lf 1008911876090396736) (lf 106115288719541) (lf 106115288719541)) (node (lf 138553297944732) (lf 972888583004946506) (lf 138553297944732) (lf 138553297944732)) (node (lf 2023663) (lf 8560172056890246201400) (lf 2023663) (lf 2023663))) (node (node (lf 8117414157133615939724) (lf 1135039058432458864) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564859) (lf 9298167937122211463254) (lf 1564859) (lf 1564859)) (node (lf 108203214782563847118569510) (lf 6789149491433807593480) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3522863) (lf 9003056061838852423768) (lf 3522863) (lf 3522863))) (node (node (lf 1035923583015338118) (lf 9298086840443081441308) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 761925) (lf 1099000914021089292) (lf 761925) (lf 761925)) (node (lf 7986896947) (lf 8117450174931155845132) (lf 7986896947) (lf 7986896947)) (lf 3211625)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375485) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994736881380117200906) (lf 12214255656) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1071978770998018190) (lf 120959097602084) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 112434676543674628493180980) (lf 882796790993436708) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1946296333) (lf 123156241842216) (lf 1946296333) (lf 1946296333)) (node (lf 11363716799950966136882) (lf 9298122882434240004148) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1794139) (lf 1004410481660166204) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 7453331373773036159014) (lf 16980599003) (lf 16980599003))) (node (node (lf 14563860617) (lf 1135012670153392192) (lf 14563860617) (lf 14563860617)) (node (lf 7010609527555859234970) (lf 123159664394326) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1153045214564909216) (lf 1098993770618060882) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 17249050817) (lf 882808888305942588) (lf 17249050817) (lf 17249050817))) (node (node (lf 1237135) (lf 963849490866536464) (lf 1237135) (lf 1237135)) (node (lf 1663171) (lf 1004400582565707784) (lf 1663171) (lf 1663171)) (node (lf 1117024664621465828) (lf 8560136001704948105224) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3506497))) (node (node (node (lf 872488965) (lf 819744752043212816) (lf 872488965) (lf 872488965)) (node (lf 11142112669538808283150) (lf 15033172008) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 63228026200147) (lf 1004421475300212774) (lf 63228026200147) (lf 63228026200147)) (node (lf 8121147447) (lf 990893079265738788) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892706443) (lf 927840490224205876) (lf 13892706443) (lf 13892706443)) (node (lf 93696104730989123407855654) (lf 864793388674187322) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810525) (lf 1004413780731969604) (lf 1810525) (lf 1810525)) (node (lf 139105067245789) (lf 7969876238833885413418) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14698127515) (lf 1008919579315667022) (lf 14698127515) (lf 14698127515)) (node (lf 11658630518499585720348) (lf 1008919572671791182) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1892515) (lf 122610311331932) (lf 1892515) (lf 1892515)) (node (lf 3211529) (lf 9002920942854914785348) (lf 3211529) (lf 3211529))) (node (node (lf 1581217) (lf 6715425576528734748700) (lf 1581217) (lf 1581217)) (node (lf 127007486173319) (lf 105012488142856) (lf 127007486173319) (lf 127007486173319)) (node (lf 1126030764498567338) (lf 747674506507878412) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3277139))) (node (node (node (lf 10134560903) (lf 89620666974236) (lf 10134560903) (lf 10134560903)) (node (lf 131954281660560) (lf 6862999539014284247086) (lf 131954281660560) (lf 131954281660560)) (node (lf 64327672045651) (lf 882803389875388466) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528305946681) (lf 111057922768932) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5570224147) (lf 107214598209590) (lf 5570224147) (lf 5570224147)) (node (lf 31339772813353) (lf 113262583201856) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725987057693) (lf 1098986069003329604) (lf 68725987057693) (lf 68725987057693)) (node (lf 974943) (lf 9003001997752602951730) (lf 974943) (lf 974943))) (node (node (lf 10537361549) (lf 1135024764781297750) (lf 10537361549) (lf 10537361549)) (node (lf 16980123837) (lf 1080983764853276756) (lf 16980123837) (lf 16980123837)) (node (lf 7852564549) (lf 630578721870413832) (lf 7852564549) (lf 7852564549)) (node (lf 3260709) (lf 9002956974950468698186) (lf 3260709) (lf 3260709))) (node (node (lf 10773348927598900822020) (lf 9150449837458353291292) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1053962173196812426) (lf 945860934504169484) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040911023) (lf 7453313345080875483148) (lf 16040911023) (lf 16040911023)) (lf 3408225))) (node (node (node (lf 79174032212100) (lf 1008913529384468508) (lf 79174032212100) (lf 79174032212100)) (node (lf 6863008549520194945170) (lf 9298023803242437673012) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8191327264458147414166) (lf 1004410481391730744) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905641238713) (lf 6789203551122010554406) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1482885) (lf 1008908582051905594) (lf 1482885) (lf 1482885)) (node (lf 136902151184567) (lf 8855401031261475225664) (lf 136902151184567) (lf 136902151184567)) (node (lf 778331) (lf 1044946171204460618) (lf 778331) (lf 778331)) (node (lf 1958079) (lf 7969903268128231079992) (lf 1958079) (lf 1958079))) (node (node (lf 778273) (lf 9664004112) (lf 778273) (lf 778273)) (node (lf 70922862567481) (lf 8855446081551400173658) (lf 70922862567481) (lf 70922862567481)) (node (lf 15638257831) (lf 8117315064743311228936) (lf 15638257831) (lf 15638257831)) (lf 3309875)) (node (node (lf 22542605918217) (lf 1134992876326518812) (lf 22542605918217) (lf 22542605918217)) (node (lf 761869) (lf 122607492284452) (lf 761869) (lf 761869)) (node (lf 16443662547) (lf 7748542315054057996300) (lf 16443662547) (lf 16443662547)) (lf 3244397)))) (node (node (node (node (lf 1335429) (lf 3506557) (lf 1335429) (lf 1335429)) (node (lf 12550758539) (lf 1135009369000722472) (lf 12550758539) (lf 12550758539)) (node (lf 647185) (lf 7248535588) (lf 647185) (lf 647185)) (node (lf 139104933028069) (lf 1044926379994693668) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9731940485) (lf 11678277678) (lf 9731940485) (lf 9731940485)) (node (lf 12685058227) (lf 9150449851752004452406) (lf 12685058227) (lf 12685058227)) (node (lf 121510733439179) (lf 972882535489667132) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846250203) (lf 7453367402570055188518) (lf 16846250203) (lf 16846250203))) (node (node (lf 1515657) (lf 14362894422) (lf 1515657) (lf 1515657)) (node (lf 9224227823600260169882) (lf 123159932829786) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876647) (lf 1044953873624399960) (lf 876647) (lf 876647)) (node (lf 17248952545) (lf 909830486070214716) (lf 17248952545) (lf 17248952545))) (node (node (lf 1826959) (lf 1116971880478834704) (lf 1826959) (lf 1826959)) (node (lf 5704818693) (lf 882810539452432392) (lf 5704818693) (lf 5704818693)) (node (lf 136355549880550) (lf 8117450172732132589576) (lf 136355549880550) (lf 136355549880550)) (lf 3195205))) (node (node (node (lf 4630814725) (lf 878307490117713936) (lf 4630814725) (lf 4630814725)) (node (lf 11745452175) (lf 1008919572671741992) (lf 11745452175) (lf 11745452175)) (node (lf 102158438020455122562727954) (lf 1099000915765919782) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130791) (lf 909830483788398628) (lf 16712130791) (lf 16712130791))) (node (node (lf 7600842263877932630150) (lf 981891933230809140) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 101717107957911) (lf 113262180548666) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555816989) (lf 972885278027612228) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153060609606975708) (lf 7969822200036403380274) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14698111115) (lf 117653516222499) (lf 14698111115) (lf 14698111115)) (node (lf 12953559227) (lf 8265105228598277226574) (lf 12953559227) (lf 12953559227)) (node (lf 1990851) (lf 127558314983528) (lf 1990851) (lf 1990851)) (node (lf 3490065) (lf 8117540277710028996676) (lf 3490065) (lf 3490065))) (node (node (lf 1335331) (lf 9297969746852769595420) (lf 1335331) (lf 1335331)) (node (lf 1035945575395639430) (lf 1099000913752653832) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1957999) (lf 909804095509135372) (lf 1957999) (lf 1957999)) (lf 3539285))) (node (node (node (lf 13355835527) (lf 819744752848519196) (lf 13355835527) (lf 13355835527)) (node (lf 32439284424723) (lf 123156980039726) (lf 32439284424723) (lf 32439284424723)) (node (lf 64327403610181) (lf 1004413779524010034) (lf 64327403610181) (lf 64327403610181)) (node (lf 113643491687329514818043960) (lf 1098997064119549988) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1269907) (lf 1008906383028650038) (lf 1269907) (lf 1269907)) (node (lf 66524279136297) (lf 123158187999296) (lf 66524279136297) (lf 66524279136297)) (node (lf 8389369885) (lf 1004421477447696454) (lf 8389369885) (lf 8389369885)) (node (lf 2105591) (lf 7969840217733447778360) (lf 2105591) (lf 2105591))) (node (node (lf 10805813389) (lf 1135026965952036954) (lf 10805813389) (lf 10805813389)) (node (lf 16980091037) (lf 1117015860944044116) (lf 16980091037) (lf 16980091037)) (node (lf 15638241477) (lf 846751500763168776) (lf 15638241477) (lf 15638241477)) (node (lf 3326247) (lf 9003002010946742485066) (lf 3326247) (lf 3326247))) (node (node (lf 56628003282983) (lf 117658213859356) (lf 56628003282983) (lf 56628003282983)) (node (lf 893003) (lf 990868890211549196) (lf 893003) (lf 893003)) (node (lf 7584194665) (lf 828739304498331660) (lf 7584194665) (lf 7584194665)) (lf 3539297))) (node (node (node (lf 5033271307) (lf 1135014318951071772) (lf 5033271307) (lf 5033271307)) (node (lf 8929061901273685835922) (lf 119858847760436) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1777753) (lf 1004418177973239864) (lf 1777753) (lf 1777753)) (node (lf 9445854497302812360920) (lf 8117369124431514189862) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 5838921751) (lf 1135009369000796218) (lf 5838921751) (lf 5838921751)) (node (lf 16711688377) (lf 117661569302606) (lf 16711688377) (lf 16711688377)) (node (lf 1827035) (lf 122609103372362) (lf 1827035) (lf 1827035)) (node (lf 8658067569) (lf 8560262128882793775160) (lf 8658067569) (lf 8658067569))) (node (node (lf 778263) (lf 98965710602256) (lf 778263) (lf 778263)) (node (lf 11806492703664705601568) (lf 14965792804) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16577781927) (lf 7969795155348894924808) (lf 16577781927) (lf 16577781927)) (lf 3359031)) (node (node (lf 57727112241161) (lf 9298167905236374257692) (lf 57727112241161) (lf 57727112241161)) (node (lf 7315431437) (lf 122608163455012) (lf 7315431437) (lf 7315431437)) (node (lf 16846315731) (lf 909804097791148044) (lf 16846315731) (lf 16846315731)) (lf 3277173)))) (node (node (node (node (lf 1335431) (lf 3408255) (lf 1335431) (lf 1335431)) (node (lf 8633913991695749628042) (lf 981890277923356712) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 925793) (lf 1004403883113906214) (lf 925793) (lf 925793)) (node (lf 1135043461982863588) (lf 828760191729549348) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3154255887) (lf 1008913530592428078) (lf 3154255887) (lf 3154255887)) (node (lf 16443187381) (lf 123157516910646) (lf 16443187381) (lf 16443187381)) (node (lf 138003542139035) (lf 122608163848252) (lf 138003542139035) (lf 138003542139035)) (node (lf 2072701) (lf 8560262118987189125158) (lf 2072701) (lf 2072701))) (node (node (lf 972878685320429704) (lf 16107462768) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 68723839311931) (lf 131956428636256) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892581) (lf 118754504335448) (lf 1892581) (lf 1892581)) (node (lf 3187075) (lf 9003002003250161090620) (lf 3187075) (lf 3187075))) (node (node (lf 6509830173) (lf 9298122862643030704144) (lf 6509830173) (lf 6509830173)) (node (lf 125357547602052) (lf 1004411577682149384) (lf 125357547602052) (lf 125357547602052)) (node (lf 7315742763) (lf 909801898767892488) (lf 7315742763) (lf 7315742763)) (lf 3162439))) (node (node (node (lf 1155205) (lf 107212048072720) (lf 1155205) (lf 1155205)) (node (lf 1581231) (lf 136347495596072) (lf 1581231) (lf 1581231)) (node (lf 981902380672499858) (lf 1004413778987139114) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577880247) (lf 103361341259812) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731956877) (lf 1135006073083625524) (lf 9731956877) (lf 9731956877)) (node (lf 135801968418983) (lf 136351925076026) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389369947) (lf 1004423676336767044) (lf 8389369947) (lf 8389369947)) (node (lf 1139548161054572732) (lf 9002857882564526833714) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 33537051025421) (lf 123156241842260) (lf 33537051025421) (lf 33537051025421)) (node (lf 139100906021045) (lf 9298239990318203011150) (lf 139100906021045) (lf 139100906021045)) (node (lf 1876069) (lf 134148204101727) (lf 1876069) (lf 1876069)) (node (lf 3490077) (lf 990899677409542212) (lf 3490077) (lf 3490077))) (node (node (lf 417827) (lf 837755298235498524) (lf 417827) (lf 417827)) (node (lf 7181295691) (lf 1004400582834143244) (lf 7181295691) (lf 7181295691)) (node (lf 7449731119) (lf 6936723446222775697420) (lf 7449731119) (lf 7449731119)) (lf 3277145))) (node (node (node (lf 7305658333200028598407) (lf 10940022812) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 92487031319406406334308386) (lf 6863008549512073887796) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 48934106587207) (lf 1004423675128807474) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775554777) (lf 134148204101668) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14161207443) (lf 1135007172595253302) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023593) (lf 927847081992372288) (lf 66524816023593) (lf 66524816023593)) (node (lf 139103322218653) (lf 108858899685446) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056439) (lf 7453367412465659838520) (lf 2056439) (lf 2056439))) (node (node (lf 12684861581) (lf 1117015865977405536) (lf 12684861581) (lf 12684861581)) (node (lf 516155) (lf 9150566962934502342742) (lf 516155) (lf 516155)) (node (lf 7047274567) (lf 1044909887320260616) (lf 7047274567) (lf 7047274567)) (node (lf 3359023) (lf 990907373990936658) (lf 3359023) (lf 3359023))) (node (node (lf 100617059360903) (lf 138548935098396) (lf 100617059360903) (lf 100617059360903)) (node (lf 5033730061) (lf 105012756578316) (lf 5033730061) (lf 5033730061)) (node (lf 140753663541480) (lf 846753703007846412) (lf 140753663541480) (lf 140753663541480)) (lf 3309923))) (node (node (node (lf 11476770955) (lf 105564055535656) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864371) (lf 138550545711156) (lf 64325255864371) (lf 64325255864371)) (node (lf 66526963769429) (lf 1004423675531460664) (lf 66526963769429) (lf 66526963769429)) (node (lf 9445854497302006923448) (lf 6936804525309719674918) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1761431) (lf 927848738507571264) (lf 1761431) (lf 1761431)) (node (lf 32439015923739) (lf 136353267253326) (lf 32439015923739) (lf 32439015923739)) (node (lf 106390194929471084095537184) (lf 972892974609006674) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658034785) (lf 990893080339775544) (lf 8658034785) (lf 8658034785))) (node (node (lf 1319063) (lf 113259361976336) (lf 1319063) (lf 1319063)) (node (lf 9445602264933595545760) (lf 127556167467103) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 66528037642281) (lf 7969822176946659196936) (lf 66528037642281) (lf 66528037642281)) (lf 3359035)) (node (node (lf 57728185999369) (lf 837768490630152232) (lf 57728185999369) (lf 57728185999369)) (node (lf 7449731143) (lf 108864469516324) (lf 7449731143) (lf 7449731143)) (node (lf 66528306159701) (lf 9002983962463372509196) (lf 66528306159701) (lf 66528306159701)) (lf 3375481))))))
set_option maxRecDepth 524288 in
private def p23874 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x40963488310948b11fc23d8a44873f00f41cf502389f213d424650218ade165280fc5c30b8214f250fc36901fa0b0250ec7d110072014401487d89da067c26484fe90a321444408891203e21f250dca1b143a10ac50f501f863a405a80ec3dd07ee37e280dc6d70dbe1ada220c5fb0881406638586b888830394220501789da1c1c27f8fb306ed40561c785ad0a79404e296802103d10c4e1b38312a023036c221500f80a207a2574c4f709f210f2562c5770ae61bc2130c1bf04c127b64f68ac5063a2ba2806c39101b61102805c69106251fbe38587eea0131c3c1bf5007872211023f4c55f0092161c03487e90e631f2c3984f2581fa0b1a3abcf2507fa3cba2f3c1c10ade07921a5c365035e0d2c1bf4563813e08ca156c5630bce0ab428e81dd0eae1f8218ac367062940161b386910629400e0968166a0031bd430186aa9fff15142c34ffd8b9e172c29e448388be120a7fcc1bd00ea083a287c7170a1d37ce6f98ff91bce0f747004ff99be63fe41ed8dea9ff715141cc4ff987c237ce6fb8df307e6378a7fbc3ef1feb0fac1ec8f289fe71b7c36a867e9fe303fc2384fef87c60f7c79f4fed837a01e4107479b8f961e6a7f5c17d030e047a7f4c5dd0bb61bc234ec5290a561a72511c57914453f9e37286e103c208f27f2c47f09fd103627a80ab08193f8e1b2871b036a0dfa7f0c71b0a193f7e38786bc9fbb1bec1ba46c181320254360805500593f6e2a480311f593f662a6859f037a01d40e7820d0eb61d227ebc68b0e121bc27eac38d09f613e41dc4fd18e363f42339c6650ce61bc27e9c07904191da640587689fa313d40da850e9f9f02ac0644fcd9f9a07e40f98e0e9f9b3a040f78e2a9c9339242a8854d1e89392672385491c913f2e072844485630d841584fa386ba3e8a7e4c08107953f1e3c4875f903a1d7a7e2c7cf0e77204c39d4fc3835e3f0607f811e8d171a34345853c83cf07040f34fbf81020f32511c1c114453ef62d483cd07920094349853c9f77155433785909f731a3c26e86bc9f6f16ec0e982329f1713ec05a8f8a9f6b02041e74fb38f1e1f4e3ea87d29f630d841698fa3834a0de277ac0fd035e0bb408f4ed78d12049c1814eb786ce1a643f7c5c10de11f9e27b83670d361bc2397c5fb01ca09ca395c54703991c8e2b2804b07511c860f78e1f00ce19f63a5880d0e5d072e0e58ef70aae162677183e91df110de06c839d807e057c07841cb839635fc21b839d1dde3be429f8e2d03fa387c3a687230fde167433e85888d030124034467d839635fc21b8ef9073a3bbc7d18efb0d4a3b5c1f282251ba116262eb85b48ab706e43a487950fca07341cc86050b0d146634886f08a2f1a0436b867c886f00c4716439d8ab61494290839d07123bcc77c83cf092e0fb477a439d839635fc29f839d1dc638b477c81fd07e237440208e1f0ea61cac3d885d70a4a14842ad83cf091e3e8c77d853f0a4e1d2c3a687210e461f9c3f785850b12145c28c855f0ac23bb4741805d005a032c1f68ef5092e3bcc21b86010b691ca60fe8e1e8ab702046e883f11df10e761c98fa30afa156a0e5c1cb0afa3e8c2ad80130a4a0e720e5cfa31df6072c7168eb70a4a1ca4771803d073907260dc81c8839f06e401a81ce9d6f149c29282851d6e00ec06c802c8e5300ec7d88e2d006e072c2938525005a1d44394879b07063e8c77d853f01b63bcc22883989f6338b401b81b90a7e073a7d6c1b91f530a340e741cb839638b401a8dd11f52089476b4fa980a23a0c0dd8fa31df614fc71681f1051a3be47d481c883973eb40e58e2c9f5f1ff43f741cb80a23a0c0dd853f03e2072a7d6ce2d1df23ea60288e8303e214fc7d44fab851a1a943074fa98e961c843f380531dda3e9e2af8fa58bae16127d1cef90ab20fa47714fa18c8a041c1624f9f8372073a7cec01b002601ba7cdc111021206627ccc5f90d3609d27cbc645020e11c27cac65d0cce1bc27c9c4f50a1d19c633186710de13e361c78f8c9f23044c7c7c10b03313e362d6808b0799035606b80d503313e2e2e8840c9ee70e2c1ce46c1829e055c04a819901aa3dca35fc6bf0daa1b027b9c1c1013a00b40a781571ee53df60e282991ef91e9627d840c8eaf1cac3ab479f8f961e9238fc71f0f3d0e861c583a08eb7202c3ad47af81fe0662392c7250f5d3e262af83a69f0f1c843f3476d8e4a1db23d0c7210f413e161c5839e874315641d0476b81b203c23aac80b0ea91d763b587fd0eb93e0e081810100593e0607d80f900592a5e347812f0951288e02e81e886ef0d741bb4a11810608dc10f46298526036413946238c52148c3114a0d941a0b6c16682d9142128365068a97059e288a506c2d105ba28327bfc997132611f44c74ee19efe111c2298ee09eff3b8c2268ef29efb03642f882729ef705fc0c381669d6b069c07e811e9c83390477883f71dbd39061f283df1dd138860c0818902cd387e0dc81ca9bc3387c7108eb49b9337246d982851bc138867108e4104fa3afa7bcc6dd0daa085c18a4e1f9c3e0a2413d82871c4d3c7e36e86d5025a0c4a710c27f0516388276ec38f07163c4478c83db1e3d3ad675a8e1f9dba0a0c1468e1e9dbb38d41408eb89d6b38a475a82851db93dde58f842113113dd620f841515f53dce02c81989ee301041d04f6f807e03c27b6c1a506e9) (q (ReplayFast.packedGroup 6 0x10842118b72a16f17c43124599824a12f40a345978b2e147c2cc4f998dbe3e6416250b581b209ba859c10708e542c607f8472a15f13fc7ee86aa894f0e441c784a6a15b04cc0cc50ab8daa1b6425581890f491e0e39f87828e4f0d7c3bf8727060603cc12882c4a15306ac83a50a78d32086610c8314a14b00ec027802ca14700f47b950a18e2e412284fcd91213b3a540f78e3ea13714842988624a13315543125097834e400a84ac2ed1fc5424e1bb814921231cfc3c7508f8baa093a846d06b073140c63869030a11703fc23a4129825204ac0165005825a4012844c6d70dbe1af2843c21f044d421631e86f0a10717d437850818352400a83fc58720fb3e1c3a5507b8b56087a83cc68f09b21af283bc123063a052282ac32b20a91f5e19287d6a0eb1c5c28647af89f21eba839c3770d5a41c63f1878aa0bf03ac82f506f890e3f02836c0411ee541ae3a9879ca0d31a241de8494842b08542d74f839f060b1a833c69b0959419604b809300591f5e09184cf0fad418e07e82c4a09700fc04e46f78b661bdc26b81250d0a0ef4356904b092920663a08818a0c3049c24a505f81ce00b282ec56f20b701440f350598b8e177a82bc56f03cd415637d8376a0a704bc25550518af20eda827c1b10a1141363428494a0971e1c40b504983621432823c19d208b1c141bb504389b61432818c4df206140fe38383769f8b3f140a447658fa61d9281ec5550b291fd63c887f4a07706cc286503183561432814c10d0331409e027806e9ff716fc1194fef8ade403a7f2c7250f313f860c7811e9fbb1f8c3e74fd383623e4a7dec1ab1f25013e026804f03313ec600787449f5b05ec3ef4fab8b8a103a7c4c54f20793db62e285de9e4b1be426784fe904303942fd8274903f004400e80f08d8300fc360455b8a9e156a11dc36b047505ae316816a903b0da479242ad83760ab2390c0310e41206e0e0903a90271bfc7f248118aa23eaa406c367207d202e27b9028900b13bc81347fd87ca3fba3fbc0331ff51fbe34687ee8ac70d8c2b147f389ea3f821aec35d1fb91fc62d18fd28fab0e147c447cb8aa23eb2395c1b90e551f1e3838fb087530e3c7de425d837e09720e3c1b9038d0de61ae837884630d8c118420b837a082a107c1bd041d08360de820c87470e141d14361870a0ea2159c361056507760dd81dc84670d8c119422f86c608ba157c361055d07360dc81cc841306f41044263837e098a12fc1bf04bd1e4e1ae8f6c86eb0d741ba437386ba0dca1b8c35d06e110d61c48434874b0e141d243a7870a0e9a219c389086510e61c48438892b13bc24a47918f261e423b3c7930ecd05ee3ea817a8f6b1f543da473f8faa1cfa3c3c7d50f8d1cde3ea87368ea71e1c3a947338f0e1cca3b8c7870ee1003e3e5800e8e6b1f2c39a47638fe61d8a3bac8050ee91f8e40988108f87204c3e1478190261e023eec81d0fb91c9e40e87268f8320743e047b9903a1ee23bfc81d0efd1dde40e87768fc31fc43fb47bf8fe21efa3c2c7f10f091df63f8877c8f531ff43d447a7901a1e9a3ecc80b0fb11c76405871c8f57202c3d546d3903e1b4a3efc8210da51f7640d86d28acf1f8c2b3451d8fba14723edc7db0a391f663ec851c8e8f1f8428e47458fbe14720bdc74702f51d0e3a2817a8e4f1d0c0bd400f8e4e003a38ec71d001d3ea60dc85491f510c0e1af8302860b0d7c182449389de124a230c4f108c113fe27684fea04b0694818501586ce40921cfc38b073d143e27a850ea0130d94804500f8382403a7f8c4f91fe140460e19014a0170d9c8054fed872240421a5c2f306953e8e3838fa29fcf168c7f640b181623f9a7e4c38f1f913f2e2fd8fca9f6b0e3c7da41cf8a9a073a7ccc1c51f313b5e1af8ed69f7f0e3c7df4723870a1c8a7b8c38b1ee12a5e26e8a96847b0dac11e441189f6104281cc38f1ee1129627b84a487370e2c1cd43d1871e0f421e5c38f07950f261c783c88c530714314440b89f6102a204c4fb0811103e27d840e85870da416142c786d20b1a164c369059110f61c8843c862f0d9c18b431186ce0c42187c367061d07a60e081e883cb07040f241eb838207aa508c1c3142109be0e2826e84e7071413944458722111221fc391087d078e0e081e2876f0e341db447589f211d2239c4f908e511c627c847085830da416042c586d20b1213bc1c504ed09c60e2827084eb071413a421f8386087a1dcc38d07710ed61c683b487630e341d843b3871a0eca1e6c38f07990f3e1c783ce88870e44221446d89f211b2237c4f908dd0dfe1b2837e8a1713d428544ad89ee12b2254c4f70951129e27b84a6895713dc255450989ea1422283c4f50a0d143627a850ca0670e3481c501385e240ca574c39115d114ee29d90129f2f13e47cb472f838a1cba7d0c3691f41410602183a08eb320143ac4779900a1de281fc211061d40f630687f987321e6c3fc503b80aa40dc0f3423b8de208ec0cc503980ba15e41dc5037816202b4016439987060e6281ac52d0042079a819c3690c7603f4162503189da1c1c27f4f79826a3de2817c31d205911061c88440a05b132480b502b833a0c740918146a05304dc053819882d71bfc278902708561f043e1881d10261f343dd8fe502d611823ebc19f0fae051c3a0c7930e81405e0d29016a04f049c344842b0925) (ReplayFast.packedGroup 6 0xa5c14985b10a4614ac7be91150b0617fc25486490e562044634864f0232325a408c5e10c922044291852b0b2a34ca395c5951a7101fe1b3836b00fd12a688a83691efa17fc1b390b5052e0a4c13c85b10a621784372818b0c1a328439584a91a623ed41ed8cf88e5705841b386dd0dd60d9488289ec8bff17fc68784490232348a2ffc45708a2046467e458386d20d9c85a829304f23df488a83830bfe160c02380370e56437a2ffc0370bfe1cae1c181ed03de2e422c1cba508a22ed21fdd11507060d9c1b481f10b0600dc7be85b1216a178413c82930e561d443a7874b0e621f847c38ba107f6011c0344ba1870615842be8fff0232448a1fdcba5176a0fec228860c8b070d9c1b4858304f242d22c1c36706d242d41c181f103922f1c1b583650e963e1c5d58b970b061754062824e8b070e0c2b081f10b062e8414c8ccc97570e0c0f88047006244ca5d0c64d052631b25cec36b06ca093a5c5c2fd00051f6e2f790068fab0bf461c4383984644841c14745806e00cc5c2407780ea01dc61c913119550e0e89383830e8a151c2a28bf88e8b33042a98c128707449c1c18c228e871de43a1472d854616c61b383690ab7036413b43bf806e0efc0e643fb976a19345c843838fb60e0c13c8c0707f6156c609828518c1156e13c8c070bfa0da41b2855b17da09fc87c8bf08ab709e4603912506d20dac142913918a50fee5fc828518990e0e892836b06ca0e0c6528cc117f2157c8798b97009207f401881cd0ea21d2c3988f8700ce423c2c243838fb644942d88cdd1756156c60a838317390efe3a58f8722110e0e01b855f0bca06fc1c1804903fa1cb4835871f0fb20e641d3845908a20fec1df8d2b1a1233cc24b911e8ab72eac2af85e5037e0e0c1b3836906d6156c8798b850092078c0f2801b0a52087c5f5859f07ba1d14601879f17420f322adc5e506ce0da41b5855b03fa078c0f290f30faa006c294859f043e2e2a2d8cbff0b6231825ffc5b1227517fe84681cc8b630d9c1b4836b227e078a2adc0370372157c1c181cd0ab61d443a5879b1f0e0e6488485850bfe16c43ec47db86ce0da41b587db17fe44ec89e913f803a09dc29581e4a27b0da41b581e2a27744941b4836b189a314c5f6913983c600dc0288b8d03fa33b689a8e1e980f0d9c1b4836b04e209bc295801d03d52ffe1b383691a7231842f8829904e11f6e3ed8cc1175734cc5d583f717b52ee607883570c4d2eae5d583dd19d901fe03f821e97574494377819506d20dac0f28529081e3efa5d0c3fb074d1f6e5dc87db21e62e5a3edc7db173b43cc5d747db87ba2e7489887db0b3e2ffa3edc3dd173a1f542f487da973b43cc5d047db86d20dac0f181e521e6006c2948ba5079e125c1f98baa8fab0f741c18c07037e1f6c3d0912506d20dac0f181e521e6011400d8529173a2e841e683fb0fa9301e892836906d615742af81eb00a22e725ffd0f317152ee60df912506ce0da41b5913903fa078c0f28bf917fe3054022801b0a5214ac2ae8383043e2fac2cf83dd18060f341fd87d50f421f6c2f48bb9180d44e68929139194a33761f48cdca27344dc607cbf907d230525dcc36906d60fcc1fb8c0f1772125c0408443079e007429481eaa26b00cc89a506b806241aa89bc0311c3e44d602491338ea21cc4034472d806201243968068a2630d9c1b5912f8b5a022c10f512798460da41b591270a3e0792896c031050a1caa83ed07d0b0944ae2cf87d8a2531d240e65127a24e308a83fc54720fe1caa33ec67d1c3d449e1b4836b1f0a00440f14b7396e62bec20b8986a24b0da41b5857900ba07aa891d123224a348c3268d16a24b19443278d38a24731e4640864b190d44861b4836b0bcd31f66898d310c9e31f288fc36906d60f241e58529003607aa619c01b0139308e0218c2307d230ca021c0431ee50e8e2af83a2a23b125c7da511b80a60eda563c31d06562b1a88cc5591ee1445e2958594a22b0d9c1b4911381ca17ec13b51118aae3dc23aecfaf0b69000e0018005041e1d74131510f863a29a2886c2fd2217167c7fc49b382c23dba4d8c9b313620c7c4db51098abe3ffa883c5e901a610d2882c1190cf543e687c82f8a20715641cf51018c1a1fee3fd87531f3d43fe2ab839aa11f02e484750fd8aae0e7a87dc5ef1fd943e636e86eb21ef19e487ac11b0ced43ce1b4836b21e301440f150ef86520d72533d0ef14d60c7c53350ef86460ca455650ed863e03dc3198253059a0ac41ae87770f1143a687490eba1d62bec20e8986a1d7109420c897ea1d3262457e841b163d41ae8358e1ea10717e484150e78d0e1ab2872c7172075438e0d9850ea1c3061c25650df80d2437633e81cca15f1be485750db8e2619ea86cc0a7015200b286bc06d00d600b286ac1230d0e0c0a3f9c1b50fe5434e32182c8a1a306ac28550cf83663e4a159c63301ee0aca866c5530731432e592841915fd432620c89da9f8b3f1427f50c7820e11d27fac62d0ca9038e7fa8df281bf038c06f81989ea73d4c6fe83df1e75431626584cd098a27ba839c6fb0d0a12fc83950c386ce04b40cc4b33825a0c524cbcb330836265a860c5d1217f02d420750bd84f242d46f047818f021e2a802c345200940fe0d2903ea177262c20d8afe96e7104c210897e934b2dcc4d1841f134942e6096900a96e7))) (q (ReplayFast.packedGroup 6 0x9f41438c4a988731ac1408c4687a313dc27d808107a130f627b84fb1f912f7637686db09f213ec57b85df17b92d262258b488b5b0fc47d943e387c626542d683f1187e30f47ff8d0c987f13e427d85610abe33c261ec4f709f606e42a38c3f187a166c1e44c3f806a151c3a48e1f0e5207ec5d98117190930f61c4875b0fb23fe42f485e305f6318c6628d408b5b0f8c2d68c430b5a13dc27d83c90a420e6c1fb8c3c96a341f470f425f8ed2097a1f1c3e31f660f9486f89951f6615046028c3f18ae31cc70f8b51039d31ce4ca8c7317460fdc8818cae98e71d2c7c390f90a8207f47d24c3f932a43e42a08cfb18e6324c61f8ba303fa1ca43a58f871f4931ce7ff8ce50bc615043528fa9051a1d3c3f0860f0c16112c3269114987f3ffc6728cfb0bc606e41c4899521f2150408b8c7303f6088470f8c3f22561d2286fc035180a0f5c7d9cfb3006a3062394c5470e513ece86f8bb3132a30640fe85471c3e1d443988fb300d1437e4ca8117190a1b6c37481190cfe348432886ed0db613d427d85df21953ece27c84fb0092011c678cce1206630d265fc0ed09c9315e0b184f509ee437a5abc2a7184d2d460fd81f118ad2d0e2b0855f13272fa48198c009323069438383791f66409227ec9dd096e2c821f1c3e3197e264c4c884fd088b1b6c374844489fb3ffc36d86e909ee19dc5a184fd0922111c5a844fd89ea344422a84fd16ad2d0e27b8d251a02113c6784991997e0f8c4c98fff21ee13d427c84f71322349468884471685264604689950c9634042278990a1ef19248114993932a33ec87b89930c9a192c88acc73023633a287bc6db0dd243da4c9ccfb1ffe3394227808d032e13d40c284fb132633a45ab81190192265a4c9cfff08ee264a87cc4f909f615842af8c2b2066334a847c119174d34ee08d8bf29a6f13e427d85610abe34a661390331951346e7ff8cb49a0f13e427d8c2f2066335a5a6c1fd0d012d0e2488b4d08fa2d0a671c4f909f630dc8198ce299e312445a84cdb81b209d265fcceb07ca34ba596c4f909f615842af8c31206633621f1d041165a0f8c1ef8cbe87c70f8c596cceb07ea32ba4c8c491032e13d40c284f709f62cb45a684fd07fa106c66b8d3b1321264e046819709ea13e40c28ce519d233ac22384fd168a117c66991050192264c5d14cc58be2036414c827498af324c1408c2b18e6315c15a8f7c97bb13d427c8b0f08322c424c9c0bb13250e9e0258565074d2d4e0298fd4932b34dc4ca8cc517ba0f746784995a0822d4c4ca8b558dc61b6c27a84f709c2138c597c1650d71265637686db0bbe3ffc683908f1a3610ac5ee8cf1032e13d40c284fb132a2cbc5aa83fd083a336c69d8992932b1bb436d85df1ffe341c8478d1b08562f746788197030a34a41fe84190836336c4ca8d3ba20a0322694c4fb15e9346e7ff8d07208234ec36d86e91a52112c2228d1a9a5313ec27b8b2d09ea2d3437686db0bbe43e25a9cfff1a0e410469d8d3717ba33c437186db09ee34a435b844f09221a8c5a9510589f213ec1d950f988322d3a222c11b0cf2408a011c4f909ee13ec1e583c9004614c42224bdd89f613dc87c8fc917b943e62d6808d044e34dc27a84f707f234a4879c16309c516b627b84fb011616b41e850df8d6a1392865d0cb1641432627b84fb07960f2400985211f0918263f086089a7313e427b8d38a18f1b8c36d816320821ae285bc4f909ee12d42638b42a12713e427b8b4b09622d82847d08f09ea13ec27c8983161e106c57b508f8496423c27c8b10a11f424c27c84fb211d424e27a84f9161d423e20c8af6a0d71c141b95051a0e21aaa805c44917a23ffe27c84f7087d3f2e2f78ae8887f036c21f4d3987223f2a5e6cbcd20662ef21d9c053076534ce38684df21a134c634d81390629287602e9050902713b426386011026287432a433f867e402a695d0c913a5343e388867e8a331c2c28c4d098ada0ed267cc7110cee33ce37385de99bb1a3c25240d18b5a0f3a039c38901a201cc38e4cc189c204bc2744ca5825e12b2630c55f00920e9a629c2b503d1308e34886b8982b16cc5834c0781fe11ba601c61d0d712f6e32290c69743006c1e6476d806a00c46a4451581a60a041318ba11f3d000e001851503921d243ad876917b5000e12f80030eda1d3c0e34bff853242da5d6c38306d20d940f881ef05f2045c3378bac97db42345f5c553006e387a5f2c4971fd92f6e12f825d0a36002c1074bcf8aa600dc7cf4bab86ea293c32a4ba584c22e863b4874897230a743114a5f833a424a0edc19d0e0a424a038c38303760d9c1b581db03b21d1c38e859b00e2087a527c791101127fe5278a5f03a627fa3b8c2630ee21d1a557c70106f127b629085310c3d26be1b3836906ca297c530831d135d20461928aae80ff303c03f85530ff71534663472b802a008c04e464f808e07bc86f460d8732160e7f284348953148c88b43fb808e1c8203fc3fb07060d9c1b48f7d0b6242d429585e10a62148c13c8293052e12a46608bc718da01fc0f68c3903921d3c3a687e11f5e322c6668583198e1a9430586490b1d160e2ea8583198d17fe12585928b071a942cf85b489530da41b390b504f200dc3fd836906ce42d413c85b10a4617842958f7d222a12a45ed8bcf17ca114430686490b2912a61b48367216a) (q (ReplayFast.packedGroup 6 0x16042eb83d0885b11242298d0287430e4c00481bf07423df415a8fff077f1ba42be86db0cfe0efc1f48d20877f1bb436d84f509f615f42ef83bf0ca2432a1dfc6ed0db615f42ef84f918ee321422f85d7162106fe0048cb907262ff47ff8cb508be151c65c839309ea13e40df8b9b03fa00c45878b0108fe1fa20dfccb90db613e4374857d022e19fc637865103f6291a004c009037e332c00481bf09ee13ec2be85ad17960f5c7e48cae837f15642be85ad037e3dc45f141bf8afa16b41df81bf0a820e4c7d387e50fd61c7c3a98c6107fa10bc2168bba885f150461e8c05085b00c470f43bf8ab2440c2be85ad1ee22e0a0dfc009077e06fa1e8cc1903fa2eca0dfc11b037d0efe0fd81ff17fa440c5c3400980120efc216811907a110b61c985450afa00cc2d68ced17750f462be85ad17050efe1e881fb077d0f46004857d023616b45e143bf80122cb45dd43618b5a2f42004c393001215147ff811b181231dc01b8c5903f6073489a908e80130e4c00483610236306464281fb077e09f41438c63086e327a1dfc545183200dc0e687510e6204643408bb286c309e400483930a8a1b6c27c818509ee046c1508299183232141bf8c63006e07ec50d85e901a607341df82d51749002608d83a1001206fc0fd81ff0abe2e1a0dfcbf303fa04645c94009872600240df854507321e5c7c38fa680130e4c226803f037e002413c836107a231fc13e828718be111464d43d184f200fc62b81610ed6310a1b0c279007e2fcc6088c5702c22fdc078827b01b22fba0dfc033006e04645c34009889a15141c282e509ee0f442cd871f085a1f6400481b9037e0d845f7842b053222d2216c2e509f213dc216842f0bd20d845468049053204645c7459b89ea13dc3a481cd19f630421e8c5450b3616741e88c05039a44d408c8ba287430e4c1c282e503261ba42be8b43185e16b45de8be91ffe06e42a38c2d16a628f45aa811b183e0b1c0fd8f7d183a17a45c48c271326073461a874907421f625c4c57d0b5a2ef47ff8c2d147a44645aacc37089e2d546184a3d8afa2fa45a18c2f0236307c0fd86ed0db6177c61a85d714792d4e5a98c370516046c60f4b5383261ba408d8c1f058e09f47fc4b43872615f427c84fb0b5a2ef47ff8c3d185a30ac22f83fd15ed0ffe1ff87de932700dc5f4455da2322d52288c23506290e4e1c983e389f213ec4c943939f5215f42d68bcd07c62e24018854703720b941c4839319c6178c288855d0fb21d247d98cf1051a31cc66a455d8b360f442ae8cd28a2313e427d90330726338c2f183890afa16b45e6854703720b9461a83a10fb21f945a143a18b3616741e88c2a87270e242be85ad179a00fc1c983a10a210e4e1c983e3171207f42a382e509f213ec3fb87971f0e2d0c8198fa519c12d0e1f18b8903fa151c1728fa51869144627c84fb1a5111160af876a872715f42d68bcd09ea13e427b84fb1ffe14442229033072632a42268cfb19b10e4e2be85ad179a3ffc28884fb09f211148198b5307262d0a5a9cce3089e2d5466c44458afa3ffc2888b5319c6112c2228d0696a715f47ff85110b5a2f3401f84f509ee0e84613844d19f630c25a1d04119511ca60188728965b15f42d643e3a20a2cb45e683e318012cb68828c290abf01441ce455d8b3a33821f1c57d07c50e7601c80c500dd0b962b0855f05ca2e241ce8cd51a1a045c638439d8aba15842af82e517122d4c1ce8c5518e10e765a98c5285cb15742b0855f165a30a47ea801d173e335417282790afa16b45e68b4305020e72596c5610abe2e7c66a82e509f213ec2be903316860a1414085ad19c632445e68c3f18ae2cb488c83f31a6d3436172827d16852e7e686847700c2064c0c2811f0abe158483e8ce31efa0ad4614855d173d41f62be8b430ac2157c172828d18e534362af85611a0e046c6864cd589f213ec66a4d0d8abe1584172819309f21ba427d8c711a1a338c5a1827d18aa40cc1638ff99efa307262ac2e504f2157c2b0857d0b5a2f345a1827d050e315421b8c909a1b0b941458b4285cb157c2b082e51a1a046c6834fb383fa0732686c55f0ac23ecc671864b08ee1ba42be86db0cee34341728b43022e28fc0fe8b8898a730a40288c529f673434172829f14e534362af85611f66338c7e58d0d0a22112469b4fb38abe15842258fa99ffe1442686c55f0ac215f42d6911917990b962af85610afa0b9468385ad179a3ffc2888d0d0892112c69b911919c534362b0855f18e215f45a181fb05ca341c32886e90db619fc51f4cfb82c2138a66acc5520663072288c4f909f630b48198cd485cb34342b0855f18e204645c481ff19f6144437186db0afa16b45e68b4301b23df414c803f00620a9407881cd02be05843a7877d05ca192435e86229a1b15f42224cfb83261ba416285610abe31c4288855d168607ec08c8b89006207343a88731173e30a4034804503d12e7e27c84fb07612e2627c84fb173e40cc5c44c7381b217f42d68bcd0db61ba413c828b18e20e746148c91056a0dec639439d89f213ec819839d184131c627c84fb18e240cc60f477183721dc43ec8005225133c60fe912c979b13e427d8bcc99cb00c4023867d8cfa01a2649c1f103fa2e22639d0f505f12d0e27c84fb1685316613c8fff023631dc13e828718b210dc64a4c439886) (ReplayFast.packedGroup 6 0x378c0f68d729b0b36140f78e889bc707e40f98e189b5b369c6b681f11ab522061eb83f107d2378a3fac7f51d4e396c0f78dac8feb1fd46b081f11ae51fd60fe88808bb31fd42ec4e17834a067c4d44d6f9ade35740f88daa9b7336e40f78dc29a9b35140f88d4c9b0736e40fb8dae9ae339640fb8e149abf2f3c2a980372119220670c81f71cb521464288891034a22026aac4511f11354670b8d711abe35440fa8d549ae3360c0fd81ed1ae1360e86e8d829c2f38c40ff81f303f2385a718ce871c1607dc7184e8783fa07bc74350ef87a60fa46cf50df8ae6079a86ec1f11acd3ec60198f8880f3012c0dd80791f61435686a8d8f1aae07c46b450d5a1aa38f40fb8e0ca1ab07bc0fe8e92a16f18642ca4af5960e2bd420c8b04a16715fc59050ad88f62c3a849cd7f1c5a07bc741508fa1161232819c31d206541f68178a14a0ef28cc522ca45145141be7418ef703ee35fa834c41315f941565198a2908fe28ba2a5c5410a963ce2031c03100c5368e7c0811e8bf7112422b8da281cb17ec07250538a963922821cad9083e2b5a819c12314bd274638089d106f13dd67ba8b1e9fab2b5c7ea8ad8a0030ff44894ff98e0a0de2157c62f055d3f5620c8ace8bb31c142ec4fb78c3219e278ac7050bb21fd48224f0b82fe063c0644ed7959a0f9c1ea8f08959b3c541e98f0a93832b3418f832b13812b36565831d13ed27e6108812d06820c524e1c9f9063e0cac4e149f993f20c745664783890e3e4a2ccc3211dae1e0c2cc4fb386ae3ee2181c7f702e305c41814df38c0211fc26390ae8ffb37cc07187fd07f20fd47964fa788362b3a4e8ca4f0cad1dee190832313a11d8e3b1877a9f4b12e43694f658c061bd40d082db21de25d65278ff48c2b1b8430a8975203d039607284428d6f136435b4cd984ca3364189497586aa25d2781c3ad00bd3b9e00b8025013930ce0088c329c8f2474209891298c31b843738c609bab3c0c6ea83f71dcd39063808374939b2734558832515e126f618f89bc9bf716cc7b54dcf8156102a32cc7010cb129de53f8a79096a29da6ddc5a7043d36de25b84c9160536d62aa8c7e9a6f15c41d8461586aa185480c49c586360c9c19489c49a531c043828b249a1b2b4c56d847b15a1342623e8ad29a0f16941e64d0391fa218419388ac99e301f403d819899c303a40164cd9830e0b1266ac3270b31334e0e982b2993f15a42c94c9b81b226ca134c2e904d10d760ce832b06ba293c5ee45d38a5614c42e946d389e62d4c34486d282070b14161810303cd206626a881889ff1bd40cf84fe828f048c19081469903099418947d18382071416144ff865a133c30187d109fd1b4e3e186d298ff15a42c744378b9a10da5eec6f50c0219520a5c08f02951b0e5ee8ba50fe1196e1c8838d08d909a613490628caf196c361865698e70c7c3438c718c021aaa520c6050c0629023e8c7d10f9e200c3f186550d8e4002631cb291616181453f4c61895a061c23a48198d5620640a34c5f8c0e29f2502c6030c02281226ec4dd20a511861328fa0820f041c16440f781ee118262cc6f9098e13fa19fc265067d31560c382c898a73fb47f84063a1ba018a61fce411bae37341ee8dce980b041c1634c03806e07323aec75d0e9905a60708c04829b3d946fd83f71e71052e0a58169029925d637086d9180525c64ba897112e710644b94c3580b207a2618c2f70b2d30b67238dbb07be393a615cbb31c8e0fac6dd4c2982720c5a60fc05d03cd0aee02c82ba8cb30dd45278658983b18bc4054c1180b611a41db4c05860e09d215dc2bb03d12f7624390b097a303641394bcd80a634225decbbd1c860f946da4bbd87ee0f746db4bb387d20fc46da4bad9e8a3d641ef8e04974b014c1da46c183821b0228ac5e90a29158e0d08562974715047d2480b8dea202a0b5c47d02d5291e22b8a468b03067c2c04b9f8a8e3eca5c4c0351c3d14661b3851896cb0a7c5d64b55a16e424a5a9c12720d12d361b18fb68edb00dc3b64b43864a4352596c1ab20852a5e0ce90548fe306c483741bd837a1fc23c9c7070f252a360558faa86971c3c1a548f589ee2a5a106c20d151a23d418e8874951b0c7c195885a841b2384487832510b901d603a859f0419291e2a78398947b125c1e74a1b81aa03c24c9c645216522d62b4856b0de1204e2f882950c49202e23f88128fef18bc15847e9842234c23f2c4db21511e5e0d585088ca3015c0cc456386e23f1c2b1460d870607c40f68c808b37420c13a458389f602ac0cc4581896e13fa2afc4ed09e22d922a2cd5b1aee0a046c544ab84a60a3a21bc5c90a7910be286817d030212ac37087a4885b06d438d850a87a3022424e83ce877f06b440590d709ee42b21d0c1a906fd0d860ce9076837f179413040098afa00240df83610b5a2f521b0c1bf1f9615f41b083930afa117c5ee438587e234ba0dfd119001213dc27d857d037e16b41c28bd51a420f747e48ce8870b0e842be8fff0b5a06fc2a28393070a2efc5e88bbb201617a4069845f006e18321c2c3a11ffe00240df8393070a0efc08b83d117de3024217845f0bd2034c224858287a315f42a28037085a1e543ce87970f561ccc7c383d1086e2d345d38b8f088b117c883443788f62f72216c4f509ee0e6467d842c885f2e1c60484490fed0f462a282e52212)))) (q (q (ReplayFast.packedGroup 6 0x100c847891b07710eee7df8bc907e233221dcc56b0c7a14f21d1c4ed160900061d1849707861274294800107e20fa4061853f077214fc5b9839b035a2de45e480bf0f5d0ee6242839b18f6330a000c53f199e13cc2788d0b073633242a7845108661eb43d08fe5000200cc1d28bb1174a337a1d1c3a30a7e030c69a839b19920ee427183eb02c22f821d1c5290a7e0e8c1cd85d5018614fc1dd84850b1e0fa466143bb89de138427183e907e2108c4d0809917910e8e2d4853f09de13b41d18b6f07d20fc41cd8bc909c2138c3858b2e87470e8c1dcc48518f50e8e2d285a9018614fc66784ef09d62dfc1d185010bbe1bc45a784651a0a0e6c2288cc28747169427784ed16de177c38584e08187333c27784eb09da15f41dd85d707d212041d187a322da2de41eb83f1195a2f24040843d1966109c1dc8467018616a42d286f10a022dcc1e18b16818711a45bc84eb09da3efc7da8403093a0664281815d01862e645fd81fd145d0ee665683b91f7e3ed420084f109da150c5a28b630abe177c300870b16cd150e28184db16f50ee627984f109da14a42d2854307860ee459b84db1865150e27784f109da2d6c8b98b5c887b118c24b8a3d0a6210f2213c3e90bae02e42a184f309da1c843d687a7084d1c862f180b901020e3427784f10872001c06580d3189e00fc0e2802d21ae2fec02e8b990e4230923d4c235183d1e8e8b683bb07d232f41f683ba87470eec1f483a30f460fb465e47a387760e8c29f804187da0fc47c2804117ad0e8e1dd83e90a7e0e8c1cd8ca687470eec2eb83d707d214fc27984ed07461e8c3d4842707e202e41cd8cad22ea2f22240cccf07760fa488e916d09e213b465b8cb30c96112c3de8480a23b0eec1eb83e907da0fc48b68cad197a2f2424b917722391ef63de8432a2df0fbc5f043bb877645b629f839a877733241f58cc9199e150c1dd916d1fc90eee1dd83d319e90eee1f383bb1a1634b48b7849722ef14c47f651718e1a433a8b5c70d0a0d157e27984f109da2cdc2af8fdb8b8a323638885de8a7f010c29f47b18b8a44d229fc521199e14fc8b88cc907e20f5c5e48cad010244747df8fb5196612748b587b10ea605845fd803f013a03141128b991fb632328bac08102c2412a8b9c5010bbd45c629f8cbd20530fb46644c1787ce34b25bdc03f09d60274040807b00fa2dec814453f999e0fa429f8c17006e3f941f391709fcb11447f2517187d60f4c8b84fe587323f9421951718a4245be6968be119ea4474685443389de13c42f18432a2db00dc60b40c380723ed42018081093a0664061809ca2d7178c5bc85270a4a13bc27884390866032c2258cb7007e0584016809d01f604542c147bd8f561ef28b4c07b01021e921d1c4f309e20e8a8b3c0db0059459627684f315f534fe38b8f6c999f34fc0218cce9a7f0fa469f4ce583de33928b1c5e904c145863a98728a2bf12248a4515d8d4a15242da425f83da0a9c0e380030e92146c12f515b89b21fca8acc3690c761bc2068c08b01a115e602e8578a20316342c5853c8af315e41da4ffb8c8211ca63dc5290a421652631cc630bee29cc3018b0898bf1544880496b98be251c4b586051185317e2fb89450c0622c22fbc60118bd17ce2fb85f30de12a162b781e88b33094c2cc45ed8bda17ac378497583421c044ba8378950702947fd4a8189f213dc27d8a83150a10ac5404c7998f631e40cc515783621c347d084871f2e142c26c80e4a2ab1cec3c58370a2a718dc31a853ca1b718ec80982f1198a436a8a8c2f50b2d0ac6178881c84ab0954158514f86920e82012c025079d2f065e083eb18d945361c18c0b03e2345a8a5c05b076d452631c8472a28f0cac52f4d37876234dc520c5750de128fe5208a3ea27b299c89e51458e26122c2854a4b81d6039c1b59037033204ac82f4a3f94fa28fc3038a4aa287070411e5141802e007c037513f83420dda89ecadd06362b0289dc1a113a144e6295858ea26b01bc0268053081d44ce1db80570f4944b6029806ea25716a41e4512986920bcc1d041718f1a1e243bc877f02e20ac2893c1af06fd449637086d50bbd2686818841f134144862c6858b0d15447e07e82c8801300244ca51178362122c512c7131f25284e2b68592934f0c7c4d349cd942a26ac18e8a18939726a45128325142527064e089cc8963132425889caa22b38c48568ef71df23f542eb8991163d05ae258816a948f00cc5234b9f80622e7a5c4c54d171109a631f826889bb1a3c26e4c058c8a301260fc579183d42e61a290b897730a845dc50f78dc21b642b4861d0d7142b687b90ad164211e458950b7903a38c230ec61d216d38c67189109a2120b5c16f8a94a2132a8c1698ada9bef3a640f68e44910322046fb4dd79bae0fa41f88dcc9baf3ba41f58dd69dbf0f5c76f510783ea07ec70a50f99d0a3bf40f88e2ea15b43dc23f90aca1ef2c14584847d160143d60e182268eb31d643c650dd929a254c21589429e5b16941e44df79bee0f641f58f2c9bef37ac1e98df6a11b28c420f8a2e9d0f021c18580e10275396e20c891e9c67014486f4d7186aa406255bcab7082a2af24e9c9d3082a276a6b7cd6f1ae207f40f78ea28ae715cc0f245d98bb23fe2718ca1914660b545074de3a02e28ba6c2c5470092018a6b0cd851c66378c6b04d859b0a) (q (ReplayFast.packedGroup 6 0x246c29e85550bbe11965cc8986880f1b7c2358b66875706540c784eb0de2101c1c683ab080613b448d840d0f79101e23a84a1081110163738177031e101c23a80010bde0e4423984050156121c2e284ed081a10dc4ac8423108910ee29385390c3d100628e87ac82ef05dc2448001208210042ec846509da03fc23385c51b6a11a458f84970875119e232840102ee103c233846c8bb3121c0bb446d8a3a11b42afcb7907d22e0229fccc907d600fc5f0451d87ce40a2236c4eb0de2126c3d6446588ca05da21ec5550c3d10e62e683ab081d05de0bb84ef09da3f4c58b41799992347c2248fed1a1505de0bc87a5087a0e6c11881790f4a10f400083e90f4a103c1cd83ab071e13ac5bc8cb70bda05dc80881c1036e071461d8c2517f6313c2cf854d087232cc23584a10de110e62758b790bda13bc2788389088e17a40698cbd0872126c39286f10a3a18e42b086250c3e1874661443d800213b42ac85550bbe08c421e8cc30bae3f4c58f443d800215641f482319992347c22484531a16125c6964179800213b42e2823102f215642aa840d092e141c58f843b884e305c664442787d2175c6614179800208c42f786e70cb617242e681790a79103600085590803157c67a83d3199108c63738b7508d905e637380171f0a05e48678fbd1f263b9c0bf8473080222020bcc4ed123505de3de86f10f4a18f41e1853c818705d43628b12800310ec0008fd3087600048278001087a10ec206870d0e2e3f4406186d109e605bc26d817715be2cd459889e10b66109a0bbc43d0876136c257840d0e1a1c5c38986d500023f4466786d109e605d40bb81790d8a279429f85b307e22b945a089e714be181418c831d150e2b0c09c831304ca34c43f48251154e080c52e82d50fee1d8c118453f89e6333c21d87130e1a103438b89e500023f44061853f15ca2d0451d86d102de0b7c2ec453f89e6333c21d87130e1a103421e871713ca136c0008fd1018614fa4f2cb3f0c022cf22afc3d707d232b229fc6d109e605bc30085b315c62794213c32b1e29103629f8001087a103436b865b085e10ec38b87130b1e109a217c52b0a5e0eac5be44278a7e10ec38b843d0e1a333c0618001081a1b6438984271a6a3054585442795f610241d5839b0b1e10ba206c43b087a000466784f309e2109c2af86d90e261c5c3868b3916da2da421185b3133a06cc2068509092e342c5a48d1e8abf00047e9843a884f10ec21e80010a7e333c27984f1084e1e8c300855f0a0e3e4c26c818116762bec3d2455f999e1e8c3008427087610f4000853f09e613c438b870d1676157c2068afb87362bea3d1c4f11601109e324843b087a000466784f10db2141c86784d9084e17143d1855f8c9218042af8b7f88462daa5b7c2f7049d04ce099802c95f72bec22b8455089632f424b8cb295f732dc228845919fe125c68a442f885e346221dc4f309da2bec21e80010a7e333c27584ed16de0e44281843b12362c1421b8b7d08d60eac3de853d07861e940ca80ab0de2261c5bf8b9988462c7a5bfc4eb09da1fbc3888b230c022c825bec4370812103c1e1818f1ff614f25bdc5c5193d2dbe27884ed161e10f4000846d16de1b9c5bac6e1080243842384b6f81fe000423683ab071a10f429f84ed08e21b7c31e8b670f4a0f0c48d853c96cf062420184ac96c716542ef446d88de11b40c786e7081d2d1e0d8850e965f42441ba4025804a14f258ec70d1fa52c4e195808f14bd10f62778ccf000212047e987130e1a10f2217c4571985000621784ef09da000458b4a3d8812102c37389a1831e11d2231c189095900065a38001085e268423183910a7e13b4281891b1639118e27884ed0812118c58749a1965e2d1c21780010a7e13b428189a1071a2c4c3d28a3d031225845adc68f09592c4e5a38001018614fc2e2839b193e2c4a597c42f09e213b45878ccf165e180421784ed09122c825a7c13920cd2d1e2179164965f10bc1d14b1d887610da217d117085d109e27984f1084d2c4e67783d319851e8e4c78423168d10be24384f1085e150c26c8b011626333c30087a2962713c458947a389e22c52217c48709de13c458680010f4642ac21747a3890e1e8a51ec4090f4a118c1d581890f7a12b24d0cc6108111ef634986970a79000600080c30f7a349c8b683e719851ef63de83e707da0fbc5f0911119911ef629f839b00021eb665e83e91a591e9e278911716251e8e27984f115ed1e862778b168e4302ac207442796562ce43008b3a8003000427784f10a06109c586450389e213b45874427800213cc2788af70002109c24b853f0736140c667849b0a02136439085c5222e31fa390c4eb09e2103c0ca86f10cc62c0458a86011625157e4cf86011339140e0618ccf09e2341466184511601109e00084f109da157c587849d0936125c00080c30a7e333c27585030a020e6c390840308021e84608911b03322de4213803316e91e86275856d0aea2dfc378472189d60ec469b856d16fd157e000854389de13c4586448189de13b458b44698dce100423a40018002119627784ed090e2c5a21ecb03163a180458d443388d2100c0cc4001890e0002213c54f1fca2df2000cccf0002125c1d1845107d2342a1ddc3eb17c10006243849d092e0004061853f0736330c1dd8b79071e13b424481150f5e) (ReplayFast.packedGroup 6 0x165fc838318da07b41b383691415000e0ea827917f20e0c12d800518da07b415381c90a26000a002c25b03aa2fe41b58365000a1fb4005803500622f1c5cb80c5053e331c1278ccd0b3e17548ae400b83aa09e45fc87fb1f3d00160ea827917f21da400585130a363e7c002826284b7075413c8bf907061d243b4825d04b631b212ec2a704be001412e425b8e92002c289825a80171da43ad81d504f2083c005829f080a098a12dc25b022e2e5a12dcbf919ca0e0a0eacbf907060d9c1b4836b085e075412d8c8b050227fa12dc1d5085e2fe4110822518722f1c663910b0eb61d240e78b89050a09f46668b6518d907562178bf906ce0d9412d8bc7006a07541428281199a322c663843306b21ad42134433998e058c213c3f91975096e1118225084d0756217836706d6075417e81d7987244bc1118cab198e0f945e341d583ae0e0c5fc81bb191608841128c39178e331c03b81cf1fb21d240ea81d903a621e438e41d597f208945e38cc7039e1d241108c391fb201dc1c181bb06d2229438e81d513f9075e1b5836907062fe421781bb001a095c12d8a4d0866322c110822518722f1c66382070a9a073c3a487d903ae27f2219c42f01a632c41b2836904ae298437283670dba0dac18c82fd063e26bc61c8a63225e137487d86b8885f0d9c1b490b51899109e3ea8c8a881b0d9c1b4829304dd10162f28ccc88030fac1f38e00878b19b481e43bb8076286c0a98f9a84d309a461e8ceb07ae34ba1d8c4f909f601021d1c56f0b250e1627a84fb16e50c0e2128a3685a343fc2d64269870a2f62118c1cb1df63bcc228839b1dc505e616882530d0e180c0bc8773095505e63bb877f060505de267819f215d05d625d880482df1f0c3dd413786d6173c37840c3833e3f12020c56d076100060618001090e13c4279804115ed000609b9041000104de02084f309de2be40b78521008210347df813682df030c13481791fa2010400086cb09e605bc36284f102ea05dc570823113c509a626d879684632cec59585fd09aa0cac88b8623167209a428282d5154905de0bb800082eb030c00081b102e905e638684d90a0d05d67c98509144a1acc30f413782ea0eec6644133826e04ca0bbc5ef0bd63fc20bac3f107d22f22061d165008305d4206800102ea010406181770ab205e436b8401092e3fc20bac04101861b5c0bb865b02ea05e41e286d909da10bc118891b0a7a0f0c3d280ab08c908c606183c500021c44385861e82ef05d428140418002030c334817502f20f1427580410d66330430f840d092e123436c86d702ee0e8a020c401018605e485580010ab240e4020847482eb0f1406180010e261c340ba85010802156430f4175880a05e4061871b0e1a1c5c38983c5000213c430f85590aaa103420084db02ea2d2c5b58427046105d600085fd0d9605d40b786c509e21e8c11885b313e62bbc1958818880b00041e280c30e1a1c4c0bc86d70c3e413c7f88497081905e606184810e3605e421983c509de13c4234851c82f313bc2768b17086613c4061871709de05e45ae871b15da1014000853f0aaa34d42bf8a4282f3030c38b84ef1632121c061871b08660f1400084ef15aa14fc2ac840502f22c0a202c0010bfa1b3c0b786c50bae101229fc0c30e1a10cc32483c50c3e0002234c6d7090e314a219c4ef0902445c58d43c5818600042fe85f1078a10cc389870d0e3611a423b84870dae1b3c277816f0d8a13c45b08aed16be14fc5d584f109de150c5764469818610cc38d870d0e260f1400085f10dae17f436584ef02de1b14278846916c22bb45af904f095e14fc282854385960b548318aaa8a7f13bc278831906560c7c4f88f1f1591141635590711c8111a606180010bde1b5c7f8443389da1e841e2c001078a410420043c589e213b41e28b0f018614041e280c300021acc25786d902ea1b1427887170e36136c2348409081e02ac282843315de27cc589899a8867000427884230b6610cc4c7450596fe267a234c0c3000214141e285ef0a561b7436c86d509d62d9c3d2849d22960662219d04104610f1606180010bde1b6436a86d709d60e8c5b387a5093a3fc40bbc6b30dba14040bb84e8874726842074177834e10ca061c0c302ee0e8a061c4f102ee2c042438fbd1fa20f1482484af02ee13bc4ea8b0315a213640618b0a878b05dc24390cf130105de234904908d20f140bb84ef09e21364586451d95da0b7c52143c589e20f140bb8b14878b11a40bb84f10a862cb41e289d688cf2054203c80317b90f162348fd308d20f1426a800108ce192430f862302ee17f436786cb02ea05bc36284f108ee41041348a9d06ba2b4c1798fe306321aac40b873f02920fc41f58cc886bb0b541ae43c588d205dc00084ef09e214842ac85551eda0f145968b6116ba16cc2068cc91f6a0eea1e2c51d000215547b684670c9210ec234817709e2150c0d88b1509e210341e2849d080e16cc5884407800215642af8525080e14fc7c085828a8705dc2a1451da09211a223ad16f1a5911b609c869b062511ae17b912688cf119c234c1770a05119e0bb87a6875715b488d4177875613bc2768b1702ee06043c143ab82ee06043c183aa880f14fc664809d077510161bc8a4f0ca50eae20281770756101c20483c3071e19040ca84eb000217b4055800109da))) (q (q (ReplayFast.packedGroup 6 0x6431390b901e1012e4568537005614941c783911b4236746ad804b119609cc2a28d77050a094c6d486cf09221ad46d2404b9ab61ddc6bf85530ee622b429b802b0a4a006402585451aee0a145dc8da880970e341c88bdb122e0e3c6ce8da11b36208c29b802b07020ad413a8d6d05f6012c367843108560e643ca871f0e3a0f041d3477787223684456853700560e3413e8d7704e609d45ed82fb122e1b3c21589148ee700cc01b8d5a8d6b1ad431343db871e0e441ed844d1e951dc636f86d50cf51da61a681be8ec71b7c35c4755871a0e3c6e74747871e0e445ad46d181fe1b4239ac8810e4b092c04e4715871a0e3c2a145d984821762381c4d90cd107a615e81e88da30e341c8848708dd1b3e1c7839111ca2d3c48c46cb9b0607f46dc46c591b22f6c4a546bb871e08aa353c17d06fd0d461a8895f0e0625921a8c6fd0dfe256a0d4c1a906a240222ecc23f0bb11a8642c8bdb10d119a61c7839119b918762108417125d077604781dc8bb3090c2ec460f8c0e2062301c4db094d17ce0d891448bd718e4242865a8bb3173c47f890b083a20da2e7c5d1071a0e3c05a84108b630e2c1c885a19eb63cdc2288f62894f04bc253458f89a212e44ab455f90ce05c41c5838f0ff912d6211894282e305c40c484b51282157c04c883e8abf157c20d89288abf0e341c784110b8a107c4a145438b8a102225ac09902e2062441f838d071e42a42058943083a24a20b8c17101da22c2006c265001906ae4678bdb127105c629b82790a4a05c43138947094e24f40d583291206092425f8943037e16cc4b58f6a835714dc13c852502e2189c25a8941035645144b58edc896b05c44a384a7127a0e2c1c784b5159905c613c85370a4a05c431286be8a7f0a34711417184f2129c49e8537005614fc4678273217223a43448253072206fc0d383871206451449c82cd0636250431981710f2514fe13c85370056404c13a86911666088c84b451d834e430a28dcbbd1859144e195818a8a13062c4e2910e89430c7c6f943018de21284180450788fe2c7a281c61b0a2d13ce2ba8645223513761768a1e82f328540bc8a3489570c7c873449b8966133426289e8836706cc512443b8aa610ea24bc7090cfd120651c841b149111d63898fbc88d7020c04285ae88d31b9c36c867e871302bc1c444658c22185c29e443b806e2fb2056c36b015a02240cc4433865a2ad2217c70f184510a60b180f083af075c70181d707d237a2213c7f90c1d101631c847088030fac6d843c787a60fac6f84389878e1e921c3c0ff0c721224238436f85ae29821adca1d21810cce07e8c34820f191408343318b52126c1e7432f8b1a454a180c5f308850b8e29585230b1d0b8613c8a3e85633e84809848c855b18ec15842aba1b6099480942a1863a411a0eec123064a05220e4c5c5075a103a0dfc71508d506ee29085310c4d001e0038bd307e23472003c007044a325a0c5c9b1138a1dec4dd400798160ab40019041000d01c637286dd0d79001e1b3800706d242d462d828106321b9436e81831a4601c42858d130d761a9c54584c5152501c60c58cfd01b6348c2a88367000e0da485a8c5b0bca0a0418c86e50dba0dac4d98d1d0d722f4c3528a69006a1f2c15588c114c6294412b87490ea601c4620418b9a460d9c0038369216a316c140831903221b9436e86eb06d60d9421484711a3a1ae43528a6914de2a2c547831d085606ec4db8a91225e3292003c00718b60ab400185b10a460e6a003cc0b000e09e40c581bb992e310417e82ad00060e0c37283670dba34741138f710a9a167c88c85570d72348c68b914d0bca1a942b088f70ee1062e0c5803504462f4a0c5c36b06ce44bc6738d1d0b3a0e1c13c82ad00060e0c0dd854d1f3e1d4c0c58d230bca1d1c2b090ff1a2d062e156800322320f945e9400798160e0c0c1818b0322065414d8c7903da0a9c1508d230aa20ab4001827903921d243aa8769037e001c0ee85611a2e43f408f42ad87d23472155d10d05021d6c3a481ce855313e48424267a10609da131c03b22cd098637d81250986297a0bcc32302f1097e31d867e84bb14a429882750205096e5028a0883b3076470283e91bd908b60728bda84570e2c440420f87de0fb46f5420981a6458a0ecc3eb07e23d120ebc3eb07e23d0a0eac6e71c660b1a0e3c43b054505061f48400819b0fc41f48de4819714a42908590812314bc293859080ef070c8a1400f9326307c602400d8c760b12005c2670581000e1b2836906b60e0c5bc8bf903aa09e40018c8b044208941a9835518722f1c6638077001e3334006800b053631b2005c59f039e1d243ad820f0e9a3ebc3a7877d0ea21cd43b48fd9045608b42a6803503da002a006c0031916075414b8c4c8017167c17f83010bca0a9c130800d000e0334156800b012206741704091812206844dc400f8006322c15081d4801705ec3c787df00162a6482285b480171bec37a82e280070d9c1b581d70632080c00182fd189a01fc002c08d044d000e0ea8003189a0a4c1b48367000631348898cb107122fe403f803500ee075413c838303762de41ad8c6d03da071c3a487510e9e1d6c39a87850412083c116822b0b4200140ec82ab0552003c03980cb04ee17c4666800b028205ec3ef836f0d420cc2005c33301220cbc35081a11f59) (ReplayFast.packedGroup 6 0x248c35d8123027a009c00c808d013a091c47e8701063a297a0b5c923052a05ac3818669095e0d841d383db0496091c47e819d063a0b7c80b86b512b615fc32c43db86c205ac33484af072223d438182fb052a091c42843a782d61d1c0c4839111ea1c0c437838d071e104c205886286c305ac3a381890e060e341c7840b06a318744238413107905ae0b5870d20921674257816b06a21a24277835f12460e341c7839106c2173c2ec8701074e24c436883bd16a6253486e87870c5a0ffc7a343a784860d862ce84af02d640c41a8838b071e0e9c45088530e2a226c5a987c90e821bf447e8361011a22021d3c59d095e05ac818835106be248c1c5838f074e21cc32d871510c616fc369870107b50e9e1d385b88dfb40c411545b98b3a12bc1a8868909de0d7c491894303561c544948b530f0e090c44e85bf0fbe105c3808773107d1676257835112460e341c786fd0b3a06ac39a85b70b72102449441ab92460e341c881aa8e6b0d7c1c6838f0da61b164948dcf084620fa2cec9230dfa12bc0b5903106a21a24277835f071a0e3c1c883a70cb613143ef86d30f0e218c4028a3d10d113161c6838f0b6e16e42048862874f05ac818838b071e0e9c1edc8fd1102009c00c84c4874f05ac8188027071600641c783a7013a22021d3c38d071e373c18e819d095e0d4449186bb011a0d8439c873b0f821e2c5a988051c820b54350435186a2254c1c6838f074e373c20a892c874f108c421435182d640c4013838b00320e3c39a416b86a205ac125895110861c5420d892c82d716741a883a709660a5481287cd0f822d4c38a8923052a24a40b583da8b3b0d442ce89230e021c5449787a10b7e090c44f459d91fa1b142ce40f7885603da1edc6a105aa26420d5c62d0c5e06aa1a8c35112460e341c783910eaa1e141ed894312b6254c0b58a3d12990f6e20f83da8eab10543c943518eaa1e1412083510b7216fc450435186a21e8420989508b630e341c8862d0c5e16c23d0c41306be248c35a8fa512811e4e209895a8f0b24bc20f8930894b0e3c1c884ad198212923c1c1611bdd1e0641d841b084a244c38a89208b031bfc2c0477d867205c23bbc37b21a91dce12688fc8d8b1c5430e46b5871a0e44316862f0d8908ae0138019071e091c04e822a8d430e341c888cd17b624aa32dc38d072218b431786a08923092424845b192922f6c46a459d849a211a2a2c2cf19a514ee1c6838f0832373c4894513844a06fa284c32b04c11316123809c852b131448e829508f22452262c295122a11ec88b8922852b11dc14a891689230c7c47e43db8846211a1e3c2f31fc50f06176862885871a1437d86aa852b0e341c88c0685231e045a141bd8aa6300a0dcc63b058505c6096830e829b0e2c1c781b9037a0a440a683c102e20a5479b41718132129c0b884b3098a24f20b8c4a702e2211c4218d33097e21320b8c3c7094e05c42c783db085a434447e86d70e26196c4a289471eca24e21edc963097e25420b8c4a71a660d5c4a884b902e10f1e25388b7013220b41e384bf0966230c69988ba878f14dc292838b1e6e10846af88bb0b6234cc31343c1829a0584148414d87160e3c0a643a7849223f2177c5130a1105367a9814d05de3c9a148c1b90056006407841b9837209e41c781bd1abe0f6c1e3829102c20a561e98f5085230e3c1e38027003202741c6838f1b9e244c20a83a71c8d06f61c6838f1c9a392c1fe89131b9e1c54204840b1076248436c8181084a3e4c48e414d87ba05320dcc38b1c8a09e40258027003222140dc8749037a3e7c01a8de5018a03b404e41bd871606f472241b9871639140dc81bd8a9a3cea0dcc38b071e3c9c1488e4503720e44798838d1e460e040de90351d3237dc2b28ee30fb2178c2f48f3d052a3b020dec75b045206f475782231e760bbe1f28de48523167479d414d87ee37c2025c04b05de14ec0a683c10a4a14b42ca814d05ea0a421e0c3c1110a10a674f81ef1ca90f06442839983fa07dc709414d910a05346d642ef910a0bbc1cc814d1b4e07ec6ad414d871e36741c68d9b0a4a14b40a6439980960ba46bf42ef80960ba4148c291110a0e341c78eef1dda424c81a85cf20010a4644285250a5a0e341c781f903fe39347258e55029b164c38a900080970e2c0258d951c8a0534442838b03fa151479c414d871622b429b802b119609cc760828504a63cf41cc88e4809722b429b802b071e0e440a68e4d1ca2012c46582731c46094c36788e50922394c1488e390056006421442919c460a0c1cc8e568097053402588ad05220bbc16c888485df3bd447e429187223944148845112290a4671683911ca20e3c72688ad05222214177831b0782124436742ef8a4a14b42ec88fd206a0bbc709859503ee39521e0c8ad06da0ca44c88d03124e34cc48e42919c5a22b471c837b11fa0a443ba87730f1a20ec81f906b123a0e9e8718920829b012c45683a70d6a0f04140888503fa15141c58f1b044a05323b9c38d07222f6c48b82f112ea248a35ac04b074e22140fe81f903de151477b82b51d3d1516292852d0b261654218c243206a0ab21d3c537005609cc1d383c1871e0f4c76443a7919622b412986cf05020a140158019071e0e441d38f1d1eaa3d7424884291ec50e9e46588ad04a6239429b802b04e60e6629b802b0a4a)) (q (ReplayFast.packedGroup 6 0x100c44043178e22177c2c6839a8557006434a869922010a561428c5e849b115c2258f32848b115422984471e6908ae25e84d509922dc2013c0270b8a02cc057819509f63f6c339858b076e10242d483ce804f00640b580270d2e1a4c8808fda83d70c94537414788422632013c0270b8a1c440ca84fb0de218dc0a341ab838a070c34d831682d700a400b82f501e105360ce819b1069051e2e280b3076e1022013c5c50e22065427d80270ce6177a069c4211051009e1e185c50e220bdc17a80ab0d261a3c34d8359004e177a052c4211069012e210884a804f006488080219dce43d200cc295029a009c245891d003214ec3c040199242006444281470042034c013838d119620ec54682451226226405285bf03a608cc3b0875f0ef21e2415987c7122e17ac48e402191fa093441d4019852a006401080b900de012c013848b0f0224720a3c9210862009a093c48b055503de31980f681c713240a340d3804e445c0138885123a034c2ec88fd206a06fc15688cb059e0d1c45640d3804e0a5448a82d905a622b4465901304ca03b4472902f10c101e63848fb6805706bc176870f06760dfa013c02b004e123c367402780f2034c29b852501c6187c0b5822b004e248c1c784e7024e06ac1f581eb02c237e20f5c38f072211443c141ab87160e3c7978601124d049e071807901a614dc292861f0e2a248c1c583d307ae06ac3008f44804f009c1c58019071e3fdc0f590e521520f4c04e8de681c7034c38a802b071e0e4409380e306922d3c271835101321aea1a4c8f10826239a115c0d30e2a391a0f5c38b071e0e447948f4d08a23d5a0d5c957077a24d2071c0e30d76137c069802700321c92071c1ab004e006406990e5215202741c7838b01c506ae06984af2141059634883432031034e49086bb0056034c0b2838d071e06ac6e78415122506ae0138019013a088c26f900511e21094419416580f2248c29b852507160e3c30f81650c0216cc7ac83d31e890596069802b071a0e3c1c888f9169e139c35d8165082a24d420486e104462cca069c079124614dc29281270c3e05ac069892682d70e9c26883ff10ed049e093869107160e3c3fe82250d7a1c348448295071a0e44847814c824f19a403c802b07160e3c47684b90ffa05ac0938175844a1afa0b5c38b071e0e447a68f3307ba3d7a093c5250a6e189413c8079005619a4476838d072210ac47581272112422a093c34306aa229a069c6011bf501e606987151252092c03c40d392860e341c784150d8901e620b883e8057248c1af836107b61bd403c8867035600ac301893d097e034c2d989430e2a24a436985bf02e9034e1ed807906c2219c0158603127a12fc0d589230dea1a1c0b5829501a625ac45886a9102a200c32a82dd1111034e43380d306a60e2c1c78f0f11020c7c04c88fd107e092425a40d390ce180c49e84bf09de1a1c1af83d320c21f043c3880f0fbe12ac2ec88fd113a16ec1248942805701e41b0886712460f6c37a85370a4a05ac30f82951282132c069896b00560fa409388fd0692157c27084a50daa44a2015c16b0a6e149430f836107b6248c37a807901a625ac4a084cb10ce0e2c1c7802b0d4a0d4c1eb8f0882eb090c44e402b9282219c17d82950a6e00ac01385330716049c2ec88fd043e0d242af84e1094a1b541d08f0f1d620b9c17e82771d85049e2558fdd2049034e4a084cb10ce0e2c06981751e8a0e2c1c785b3024e250c0b284911e2105d61c783d302ea16cc80e894302ca124478c4175871e3d62069c38b071e173a03cc3db0a6e14940b5861f05f6248c0158021004e14cc1c0838b0a5a0e341c783910c021344253827701a605d42ec821f03d601e449183db01a614dc300852502d6187c11584e882eb128435a817484570e2c1c78161024d05d637a8295094231cc46c881505aa101a093cbad203a3cbc1f28dec81a7248c0b5836107b6129c115860305f600ac29b827709a21804292861f0042009c2998381071614b41c6838f0722049c0ba845d0bb2087c0f5846700f33d5c7b08f411e923b3c7598ea50bd2034c1ca83970aca168c03c44678d7600ac4d9412789a2180437a868707160e341c783910c5a18bc2d888d1024e18743ab8a3d0d41117630184d10c021bd4343829507160e3c0ba88fd0e36453c1658bdd100e20043da87e30d5222040b0845d07ba3d5a0bac4d10c021bd414a8c73102a200c5ee82d511aa1b440ba88d08457134437a82950cb6216411588fd05aa119c63944a786c216e426284a710c1131632c85b9071a0e445ed83db09a2248c37a868706c20d7c2c7860310d213c42ce87dd0b6e0e341c78409098a218c43985bf0486214a2c7c5b9071a0e445ed83db09a2248c30086f502d60a5401584e9094a163c47e84a118e6252c40a88031fea0b7c44846598b720e441ed892306c200ac1c7865b0c06329435a84a111fa163e36a858e8c3b0f4c82687c1101e0fa435445b987b6134449186010a6e14940b5861f07160e3c2dc85cf9eae3d041ee8f6a8b7305ac27381610d75167630086f50d0e0a543ff880f1fea31cc35582cb11fa0c647f1417589a21a1c1c5838f072210ac0ba8f351e9e1f041ee880f0d51163e07e912905da3e62250c687034a12821ffc4af094e163a1edc16b124d0d860b58361074f135c269894686c3) (ReplayFast.packedGroup 6 0x89c04c820d06f2225443d884f07aa05321bcc1c700ee08a412781c301a7089c04c820d06f102f62498d90814b0294125884b0386089c77387e508422582052c1490096092c05281c30df6089c0468ee7027a1f941c0831f07b61e3c3c587370fc6034c05e83d721cd034e18f84cb01a50e061f088ee84c30e046d940a58386089c4148ee70fca1084447404b8292071c03b822904c2012c052887f10ba125412791410fca006429c85270a6a14bc01284a6814b114c00c81c7041a125403b82290a72149c29a852f049e02948a0845d094f149c0e080171f0a129c25a81ef21de364a25ace4f07d2390a253ce9d07d23a5a229c4b508a621ec42d84a70032071c03b82290a72149c29a81c10a5e093c8a087e5004a3a3c71b81ef1b1112d600c81c700ee08a429c85270a6a14bc00b8875092a093c3f28f85004a12ae78483e91e2d114e22984a78386121442f44a584961286293852f0b25114e0e380770452093c42f801922821a1c37d85390a4e14d40e0852f0fca00947478e371b1207bc4468829227e12fc3c783a78f0e4182052c7e50049012e0a480a508a6012c4b0831f11dd012e22981c7041a070c250824b044e012c18f83a68943071c03b8229049e071c10684958386121604c822688bb225418f887a88a7071c47d40a584c2071c229885d120e071c0e1822701320292229c26108a621d44b090f50132012a229c2610df60f6c3c7873708a6117487a808d090a026426580bd80ee211404f81a1017a0fb4249c1c12139121643684c710c91176265888e87b707140e08373207e0b2c1ed888e88a7098448d81c3044e034c7738431849610b620f887081a7070c113809902c2034c00f81c1002e3a4471d81ef00de36321f0c85b074f0264210883084c324940e38149027a0834130837910fe21ec26b814c86f3149c0e0852f0386008411380c50b264352130c13d0357092c010417d838600120a6c6fb0246070c0028a5e8293071c03b81c5038606ac188830f074e1a0c36a812102fa04b40a6890f112a237c4aa887505a606740e9814906f2098424a43798f8a1f243bc879105663e8c1bc8ff9129e258438089670a1e12144b4414980ee053444a83a711be074c0e3890f05a607140e1830f025a21d40908227011a052419383d708b9098625784b70a1a25820a4c19d03820dc474a878f0e7e0f840a4414d838a070c187812d074e071c03b8261085a114c0e9814d10ba0b4c87a81c503860c3c09681c710ba0ca442a81ab0862139c0e08e8508ba1a9414f8ea4886310c4435414d80ee071c0e281c3061e04b4130842d074e114c0e9832d029a089c22ec1ab05f6149c0e081c31c3239ac2498e9d1fce1d6c3a48f71179e3a6a0a6c1ab038e0cac48284c3065a070c3528227094211740a6824b0b662422250c1ab05f614e40e280290382070c7038e611cda153488c8e65006e14542218e6888bb070c11381ab0382117470d91191c1e124c1ee8e108927006429c85270a6a14bc012445d8032167c0e18227011a06ac17d8539038a149c29a81c10a5e153422e8e7d223239cc5e787490eb63f9c0128e7488bb06ac0e38905038a070c187812106221a0c17d845d09261f243a0814488bb17a45c5851488a7231c1958856885b21fc195884e84c3071c03b8261085a074c2294261838a070c187812d074e06ac46388d304c2215a216c1c7085a114e0e281c3061e04b40d5887f111a213c130c00504c110b60e381ab038a070c1888683061e04b40e081210a4e10b442e886b0df60b4c1b9878f0f161e1c3f184310d5a41341ee82271ee23a32218c4bb10c910b60d5842d09aa130c49d442d83823a440d581c503860c3c09684e6838f091c0e3441384a639c21d3c1c50382070c188830f0dbe31520bfc17f06fd071e21684310492071c425842512cd071e25081c704921174293852f082607140e183a708a622f4191832d11e61df4438445d8942071c2168431084a12941d3845308b9129612485270a5e104a250c249085a10c424cc829084a224a0e3c249085a10c40df81c70a4e14e431081c509321246248882a8933045c6f04491884a22f2247c1c503821372233c1c10386398c0f78e1c885b24944418249085a3f8c293852f22820e9c2c886751fa110b60df81c711560cb47f1811b085a217c0e18161044d11760e281c310560c8c19688310efa209a223cee7044d10c64b08431088e22e4229c1bf038d111e0e281c306460cb4477877d10d910c644781c10492256420381bf12ba02442bf8e92882706fc2c84407911e01dc0e281c103a6137446b43ff835e40221edc2d3143e235a1dec1f31c250e9e0e087771aa1071e0e282f30696071a1d0c2e9072f07140e08a1e872b03fc8af439188fe31621c7c70b0bbd0e36436831d11dd01de44b8241112e01dc12189111072107448f438b83821b2c6a68d4280ef02d42e8807682df05bc402438183e237721b0c1c503860d040b8435f822e43520d5c13903550d4600c91211fd10d2636f86d7066a1a9c18943178102412a0c7c4f3103900f601e806e828f1bec8288372804f009c88b85c50e220bdc17a80ab032a063c27d8639070e457c3788403062e3fb43f384990d1e005c2938f851102057c76b891b14ce051a18bc019004e02cc057905e804f02bc0558027209617140c7915f062e))))) (q (q (q (ReplayFast.packedGroup 6 0x6dc05c8005044a06ac00f81c1002e07246d781f900de35120e4c0b9017606ac00f81c1002e0fc40378d72836f02e400f801700de00140d581c1044a36f405d8d668357001403b822903560dec0db81c9040e093c38b81c50a4e070429780fd055a081416442078356046c0e481b70382071407e82c90dae433a0e4c1b703560724002837b00ee08a412781c1038a149c29780fd055a0b2436b82058dce2d8a0e4c1b70382071407e82c90dce092c083801f0a5e0edc39089111cb6246a0e3c607098e1aaa0dbc07703a623220d5c07703a605f61cb88c882f7089400241738706304c0fa8bf081c7067c071416d88aa09320a6c36d05dd03d607a8254801b0bac006410181660722005c1010015052624590da81e717241c440bd81b21032052c019045201dc81b404b83fa3612012c31b0ef500860ce8cd4800b00640258005014a40c438580210a72149c29a852f0386089c7dc802501e6223c7b880bd095503ce02580a50e1600147dc82490496052401080f30d1212cc2108835105240fc3c780bd074d03ce2108840814b03cc0b6804b000a02940d48149004201dc0e281c111260bcc45e8173029a236a0b9c48f014905b62118149000a012c05281a9004201dc0e281c110520bcc247882b105e05360e98412804303cc01040ab81561e92079c1c3090a0012010c021084203ca010c021123503ce00c814d0292012c079870b000a01dc29c85270a6a14bc41a831b10563ee4012882902da074c1d0882e82db07140e0816d05fa39ec1eb8e7482db07040e18e6707ae39aa0a6c24901e703cc0e281c300964054418842311e503ce0258005014a1c3c894804b000a02940d4814d01e6224c0b6848f11b505b603b81c5038214bc12981d31c120a3473e8fbb1cf207f408b8d6481e7029402580050352053403b81c5038214bc2118829091e20bc12981d31c120a3473e8fbb01e639e20a6c82b084622f2010c0052062012a002c85f004205341258247000a07140e1804b202a21ec43f889305421e3c3c3870d2076433c25784d9110e2234402848711150536002804b0e1a070487a84a5018a433c08d8d5081a71c3483c40a580ee08a41274005838a070c0259015000a029406988ef06f221b2069c0a5048e00140e281c30096405406984251062209c190834b1055034e05281ab000a07140e1804b202a23cc438832101a503ce2bf81bf109102960d580a51212107c48340a5838a070c0259015000a0e340d580a5063a05ea052c1c50386012c80a8005071a06ac21640a3872e231a002c1c50386012c80a800501460294462885701e6231c383814d0e16089c0469033095e12dc35e868f11a5053620f88da81e7091c124882f084a236a052c0a301e607140e1804b202a029442d814d02da23841238249041905b60e281c30096405403b816d03a621ea0b6c077207e05b43c781730e7e0c120a6c1c50386012c80a80770b7623cc125844681a70d2c45e40a5814a028c0e182271dce091c0a640a5838a07040698e71014a0bfc05181c30e0e089c74a808d1dce092c1f6841f14be21c20b6d03f1f8e08ca069c0a302da034c03b81d30e0e070c113808d109e1334819416d80ee074c1238249093103ce0d281a3033e217412388268147001446b80a500ee07140e1804b202a23bc102817d01e6081c412869f0382223c0e98e711c1a3a5412c825704a6028c6b480c51dcd028e2a6807703a606dc0fe80311f3e1d243a6871d0fb23ebc05180490b7a18c42da8b4d0ece159a079c077038236fc0e9888e800b070c24780f3120e21b40b68845049625643828005038a070c025901511de40cc269893e82db070c05c844681e703cc210816d02460d8a0b6c1c50386012c80a81c681e7123c03b80f3013e05b441a814d849605320b6c07701e6027c0b683638862209a0b6c0f3207e1e3c39f816d060b070c113808d028503ce07981c50386012c80a8421038f20c4125817b883e23ca079c48f038603cc223824b0a4e070429781c3044e031486a82ad0b2103ce43f87071c2e213c276804b00ee0d8c0e281c1038640fc3c7822702f602340799033059212bc84440a5814a092405281c7111e224c12384251051071e05281c50386012c80a81c711de21b4182837986420d2c45c43058382070c2038e62838f02940e281c30096405412381c7041b23cc2128830838f012c03b81c50382070c0df834b091e024424881c703a6094c73041c7838623740e388db0afe3ab20e3c8570642228a052c0a511f5053620f8908814b0524052831d10bd02960a48077045207040e18e631c3a0534436888f0246067423381ed03e235d41b8878f0f121cfc3bf80a5060a093c4ac86c9018a3c541f88dc6829b070c70e81c11cc601dc11485270a5e069481f878f0e7e0294127814d03e217fc756414d883e224a052c1c30496089c046814d014a213a0a6c1c3003e005c233806f1ae905260e281c30096405447140d380ee074c43f40a58246050a025c04b0292071c05280d310fe225443d888d08ba12fc0a6884f092a20a40d083d720e5034e0258149124a071c05e88e3063e23ea05ec1c107ae0f4c71f8e95017a3c3c0f890fd1e4102960a480a5038e01dc11480d3106a093c21089070fca0082069c1c710fe070c12580d2814b012c0a481c700ee08a40e180a5049e) (q (ReplayFast.packedGroup 6 0x192c5c38a4718321e64352860880cb0a341688bfd005e2fbc1638289019e1e5438f80a117d215bc15a900f00c9033e1638a47022e2e1a050c28d051210b427d8065179a119c6004065851a2e1c032842c80e70ad42f385112169019614682d117fa00cc228802f17de03645bb85e31ffe0b1c078827907aa09a427a84f909d626cc5dd83f5148e1e543ce87990e3e1eac39987bf08aa0f8c5f4827d0092120c15a8937155210d41d28b4500e6019431780cf01ea02840d1874285a30a341ea82690aba0b445dd442d9ffe3024688828d19290b1e078802f188e0364163827907aa09a487f89b318de32141fb8bc2858f03c40178c4704f20f5413485ad01b226cc5e1402f81e200bc141828118362fcc08d82870cde10c4606428787aa09a427a84f70b5a33ec5dd402f84a20a1c07882c7085a2fcc1ea826918ae0b1c2168c1b051208945dd8fff1812112c08b8b87005e43fc5fe8a470f2a1e743d58733088a0f8c22ac04701760192216c28507aa09a462b822517ce0f541348c571a8243fc1fb8cd0858f16b41ea826918ae094422a822508590a2607883f4850f0a1c2328bf6850f0a1c1ea826909ea13dc2d68cfb17890a1e0788c6b04ff09e433784a9213109f6604845f07c503c61ea826909ea13dc078827d18360a248798bf684fb03c41458287194608661ea826902c613d427b84e281e303c400482cb0dd2064c13f82c70ade1f442aa82c50be2009c1ea82690dc6063462b8219198903c616586e90326074416383d504d21b6c27a84f704fe03c433c90ff04fa0a2c14390f3194509f613f827d07aa09a413c8bef17fa03644d98bbb07ee3062078d02305961ba40c981d1058e09fc36d867b05961ba40c981d1058e09fc13e827901e2306c5f78289216a2fdc19b8a0c81e30b2c13c83d504d2064c0c2828b050e319c65180d902c603c401d811e84ff0b2c1ea82691efa315c6218bef04f62fda104cc6f03261ba41628c511fde2d5c104427d84fe09f460d446588ca328c1408c66891f074400485550cde4082242c4fd163511562d6845488cf117c3914465850a0a34625445d88fa2c5222ac2251775114e2f085e315d23022173c2e713bd111e0e88c9303ee2e1a21bc66d204510c627a84f9215910b65f38285177d0fd669d8c0c87ab0fd41ea4393808e01241c943f98bc6179465a8d3918a10f561f683d519ed0fd627b84fb1f9243241fa8ccb07f22f2a1fac3f307ea2f8a213c47f10f90b2616382c905d209d2209c4d920751036203867a82e718340b94349870632740f88bf485cf26f44e3417f85ce0d2466c82c50daa05fa203c61b0c26009a1f0c553006e114421343db802e220a1dfc66f213107760cd84d703b90ee62aa8626874f29d453c847914e5016e02d8650872f04e434d833d19010e3636a86e10556177a1c5c0b300510e2620e8972870f090c8974381830201347e043798a5e15bc2b6805f00510dc62c682ab060a04ea1b1c6e70db219e21b0c571148105be0b780f680330064232432f80320cba131c01904c50c1600c87bc85ff00641dc4133803204ca094c01902510bf600c912085df00648a942eb8032292a159c0191f050a8600c9100852b00646d142598032185212bc01919c1095600c843684a700641df424d8032435a119c01921b1083600c905e840f00647fe4205803242920dcc01920c906de00c881a8357006480f416b80321b02051c0191fad024600c868a805b00647c04029803200b2013c0190a79005e01380050a7200a429380171771009e04882a5000a028c1bd81b7004e05ac05140278122028c0d5800506ae0d4c0dc8005034e0dec1658383063201dc1148539005222a445f86fb06e61e343c487790ebe0acc54188b3115e03fc1c38443025e009c3d741b9800a028c048835706c20dec0d581c50382058c2f98207040a06e470c8e7b050a3aa2102c1c50382243c47082051201081e0e281c1127e23bc4b0820584a6181c73e41b9800a06ac0b181510146024408581a706ae0e0c03b81c503821f1c3c687890ef21d7c2a28a83040a06e4002837b00ee08a429c86a316aa253c4998199004f160c013824e840b001411281ab038237141fc8ea48123024405182f1119107262f28294837339dc1428e1481230014051837b012206de14d82f88123024400280a306f601dc114824f0382071407e82c90dae1b9c2ef85270a5e1652048c1c1000a08941258091036e0e2c1f887f4836f045c051c1b7035607040dc8e0b040a00140e4820705be028c1a383971145081e53e83a111b907260db81ab038206e4705820505ba0e5c46e41b9800a06ac0e081b7039206e41028e89044a0fc46de4205800a0b3c16b82d314fa0d1c48641c9836e001411281ab0382092c04881c903f6370c1f88ea6839307040e441b9872e06dc0d580050a72071429381c111ba06e41248347069e236c04888a30c4215fc73c828505ba3c120dcc077105e06dc46e8005044a06ac18c82290a72071429381c1118e093c16f81a106e21c047378dbd1d12158c3c682050d9a16dc4018279050a3a2c32986210afa0e3a0dbc1c5038206e40db88c8840b0014451835506a6237c42b8205049616cc46d4205811e20ba0dbc005044a06ac0e081b7039336f41f88e88836f06dc16782d30392091c47d41c9800a20ac1a38834836f) (ReplayFast.packedGroup 6 0x1a5401342a98552190401344558c8618fc01340778e1208a403b8661026e0062229c5a903091146330866b0309112e04180b6888f2c146db89d4888b043408a80f480f310ec36f807883d315dc0f4443b8c32057638486b882ab05740aa80f4823b043c08e80f486e304a407a40c7818e02fc07a430b8dd61b7433d4047808e29f2183c3070616089a11dc23b04e5007e00e801f0036162c1b844378bb6327a100c2d303a6080221acfa712f910c62ca8c7b04fe0d9c10f441986ce0aac0c2413594f629c420c8a78826304d4098802887eb00fc084811105a20fd404e814f009d10b604483ce87fb0da407e80f4840308043ac8fa287f31c8489a433587861a5c231841082ff099419a817e87eb0f6c168803f041a02721f1c29f023d03c626a80f087c3016402a80f487ab0a240a780f4877f32841428c48805f0dac1b4802f07050eee31c84890cf50ec604380f482ef1a1c192817685ab44e430f405b941a27f453e82d514010026004805a86c300241b0435180120d42056c00901590c060048300874b002428e4393801219c2133c00904cd04de0048136870b00241dd42eb8012166a172c00905d50b460048cf0858f00242f642c58012409a15ac00922b10a260048a1a850f00247cd427f801222d213ec0091fd109a600485188477002484142198012430a06fc00901bd08160048204809f00240274209801208ea0e7c0090fdd07360048ac482d700240b541bd801219ca051c009014506660048f94832f002475b419380123e420c6c0091f1d035600480d4830b002437840f580120662078c6f518e1033e0ce831d165e40aa05dc19d064e455401040a185be11fc4c8404985de19ea011c00900b60ed2004c00907d6002401180a10092402c06740a181760282067c11917a902ee0678008814300241f48c1880d328bc5138419083628c4125896e8013002485180228013008c00481191971019e1258b7280c714ac2918592808f29e423e8a74805f2a7c0e98a56801300bc00484770db613d427c86e90cf642b2017c00904fa03c2004c023005e13d427c84fb1f96011c65a8063179630f46578009179a32a4034845f07fa2a045958b3700ce11fc59c40698012011c21b8cb88013011c011806918de265400481f5220a32a40318bcb199630f465786ed0db613ec2ef83fd0bae28e2034c1170045018e7e58047196a008c01781930dd213ec0318cb90b5a2f342aa8ca900d22ffc08b8209058a1dbc7f7879f08ce309a034c047197200bc27a84f9074e019e1ea826909ea13dc30c8cbe80c710dc2d64047a206008e03384f509f21234324806900c63ffc5d380230cda43fc5db8b9b0176178c02340238c9201a40318023059600bc36d86e9132a19e414482e5208241fc01b8b9a80d30f5413484f509ee138427190c700d2008c03181f9006200bc0c281bd0ea21cc4050868104310286017802300c607e427b84f507aa09a4270869f014200bc0de87510e62154c01880f50d023ea20c2c4f709ea0f5413484e10d3e01a4011806303f200c40178cd107f215440e687510e9e1cc43f0860b0c9a26541d88681195102862f183e080d30f5413484f509ee01a482080a11972138c0b08d2107ee2f52050d041009210dc2d68bcb07d22f8a034c47700cd018e01182cb03260614031811e80cf008c16580a080c7019c3248b87005e09fc03189950cda43fc60d8bfd08a611447d8406789ea1ba4031899507623ffc84740638afa0a1a011c023023601a2024c3d504d213d427b8cfa804701a40c68c0d1752018c4ca802f00461d440248cb922222f540e78d20809300bc5e74023981a2ea403189950062065c0c287310f3601240f78c2f091e34941c280c9222232e4866845107a634040118ce88093018c4ca83b119ae012401884f509f6019c05c8b7280c700bc27a84fb05ca0e4c0fe8b9f0a8e018c3a580b91f0e43ac2c24047806e011a144c995088e002213fcfff181109f613e8cd108923ffc688427d88ae112c68d4219805e338c668855301e90636034802f09ea13e485682f5074d03c601784f509f229cc17a90ac80d32fcc5c98197032613d427c8185031a01a463c80f1091903d6018864e81e33ffc63b8031005e1924078866d21fe322463785e31aa903c6018802f132a0b940fe907e819f00bc6af40bb976e2e9c2288b9a8143064c0c2811e80d3064c0c28477023d01962958624808f00bc5cd8f89176d00be10c82c7022e011c163802f04f20f541348065171e17c406c89b317060efc2d6406580ca01a4163802f04f20f5413485ad0236317464d8bd480d301941438065132a011c00481f705ca151c034858700e745843f5406983ee13d427c8a4480cb011c13f82c6808f0b1c2168047183601946928069022e2edc03980a121fe3342050c449087501ce0238c1b00d200bc63382c704f21b8c0c681ef00e630da034c02f18ce036413c83d504d216b44d98be680cb046c1634047858e0194023811b1931011e1638117085a112c03280a107aa09a40cb84f9030a2e540238c8f076215746488bc50192117c05d898e808f01940508b95148e1e743998bf7005e312c16382790dc6063402380731841011e018804703de01a2050c02f1896036413c83d504d216b44d98bc480cb10b42f182c7051a0b445fe854f08a201944ca8289022e))) (q (ReplayFast.packedGroup 6 0xce0398243183e003c1dd8d7f1df23b8c77680330a9613ac6768e2c8777003c0398243056a0ef40e883831fd6060485681b107fa118a15ac71108d23fcc15a84de83e7090c60f4073801e14545a3824900e6003c25e90b680e7003c2ea80731aa24152039c1f31dee35fc77c8e830ac2152c2c280731c590e26168809c862f090c0f3400f968e003a16ccf7f0bd6266423d89a284eb0e244e0847f0b39065e2ad82a281e70c5c6eb8161074d003e13a819701e6003c2ed824907b60b641668a29145e286407689ab205a0c6427d85b085b3003c13a81970b16090c0f284ec84eb03cc00785db0492090c125847d030238c4167827503a2307c20782d9146628a451789fb1356289c5418765084d0b6616c82db95ae0b7c59042d98a8a10d213ac275143e28a45178a191356099483e42cf89fa286450182db146503ce00790ff0b11003e27782430492003c2c5819703ca16341dd824b07b612ac16780ef05b203b487f8d6116e616e4079809c801f38c400790ac89df43fc2ec858b0486065c0f2858d077613bc25545d9a1fe090c82a90ad077a13be27783e91ac10c5e1f683171bad0106899804088fb3ad42ec441b883611f423f8479167117ae23f8479133911f64cb841b08fa2caa2f4c75d1c3d0fb61f68edf1dd116764e1859c8bcb28d437b8a2c8543073415045e3835e1c641bf45e1897a207228ac4691919065e1ed8711202618ec33d8cc50be2065a0c1c1830322047a1ddc3db0e2203fc7e08639080a0eec0c185ef0a2a43ea2ecc0ed00b506060c08fe08ba315b423244fd89fa2b6c16e8a6a8b9f103c05990568b7f09fc01344ed84ea424a0f9d06f03e613b46b645bb8ba216ea2dec96f084228ba0f9c1f503e6369a276c1ff03e63a7a275c4ed06df0dbc0fd84ea8b7702d411e4361830a0d8432341038206179a2dccbb307e20fa40f68dc08b6f169c2d5819889d707e46d3427589d609d22dac15107c10ef600781e3183e07940828ffa84eb0ef46ad40dd81ba09d212ac255081116ce1f58f0e8b3b1674559832515e516be2d98add065a271a2d6c5af16090e262d6838910222baa2d9c329064e277a2cdc59b076d119e233822108d916c651a832b135516be4c88ad086472ac41918af0841f299c89e8a7e8283050410745ad958e0e22107c20f1e7e0fc46f345a98bbe3db4683425984b2177a2d1ca6f13222a4a26ac3eb09a916764e189ce8b371a741b0458f870e089a2c3c40b0e4217241e844c58dd61b7433b432f8052037606e832e88a71bac36e867e82f3283c0bc8a3284bf1c4c12f427185760f22070c0e101ba131413843b3879e0aee2d2845284132a244c88a6c81570ecc88d85cd015504de09b82bb041101e61aa80788b07190c82d45798a5214842c94571825a1492226c44d1eb9159e69589d889030cac5564389937e27bc18f89c8860725c4240897107120c0a2b2c255081d158e132831088331c4420c42c981fa0b220e3c6f9038d0b960d382e48abf067c79243358b920cd2209c70d0825109e37f8426839b07440e6455d8b2e44522a7c32d0c1d03360668f3b07d637f21f6c3e907a63bc21d3c3ed074d124e1ed84928a8b0b7c85d453d85d20a8a248c4910b290fb61f383ed1dd114e61e483cb0a52141600d81e68803100471544c78dea1412159c7d105650fbe263853907de373221dc3550875103676d83e91da90e9e77f83e91dc90cbe07080f485b3162c388832f08190b3e1d382d9059e2a5229dc005046514de4d58a350656286218ec31d0a6d14e62638ee4863b272c195831d142d14de4d689a7135110ce5918ad713b21bec26b914680973c6c71c8d8b00963c4a017c02f145d07ae0f58a64804b00942194535863a2b02249c1ab092514ce50c8a5303a62a52296c2fd20310f762968d4b07ba353a296c3f707be367a293ca5b03a62a8a292c087043d148e4da8a6b065629fa28ecbaf148e34f228cd0ef1b2d1456182851183560612154c68f05520612287c2fd0379143604483ca85430f840f34197832e0a8227ec2d905be29f227dc2fd203219b4003819889f31a4480c44f78dc21af2214d1250d790e666d68399085113d627a81f903e6383227acd5703da35a2279c4f309ea38f40fc8d8e89eb07ec0ff8d5689e73b6471481fd1af5137626e8e291c1a07d471e44dd89ba07ec0f68e9286e71c041b9444387d20fc46ec40df81be110a0b4c3fd02d2287a098c367026113c66b581ed1ab113be7e68d7c89db38b477b81fd1afd13ae0fc81ed1ad9101e2e085c3080e0d8a26fc1d103ca07361c181cc82df28545078a2d145605bc51444cf946a28bc26789aa89bb39fc0f88ed8826304c408e442d800a059c01d8128826704cc21644d587a637d2266cd811dfa07f471744cb84ca117a264c7012065131e1f383eb1ba513161b380f480b7283402d44c3807e0a2225fc6dd0dde177a25ec6d719e509861308dbe896f147c295861e896b020424e83ca8967035401442cd940628641668a0e895728ac5148479145d0dbe72a81ff1ab5016e02d8a7d05be0dba253c56b0c8d12962fc82a289331e942bc449588aa418a249c5af004d124681090d2891f153c2a990531cbd095e077825689071b9c36c867a88af0d9c0c2819708ad119e34d8c2888cb00241db446387c2078a1aec62f06b9117e174906288af) (q (ReplayFast.packedGroup 6 0x10a612384870a7e01ac036810f035a030407a80ab214610a42c3848e8a7f06b406480a70152010c1ed84e384ae127e1678dd6826b04640d680c91f9e04d221cc36906ca38c209ac0a9014e092c123847707b6095c1678af51faa159c8658135033a0c9c302843913a105760ae86bf093e138a278c70d0d7113360d685148873120481684f0820b041421c81e4893b092c17d4481890228a2247c429088f127444040df835a094c06f422d845a3e820edd0d5143226ac0ed8a3086c31abc3598360883f123c72443bd8a7e09ca019c0330999019628f8064851b111c2d6428193b6107c4ec416985da287c40e86d70bea05a41bf4133877a0a041468d788157446c05585290a5e04ca29fc5d304751456125851489e313c4517449d893a143229ac1ad0a4603220e4cb8d176a07245c2452387b608ca28acfcf05f507b60f690f882f705ec0dc44fd944e28c42f289aa83db39640f68ea289f7085c01644f1a1662c7a221c44309e113d61f48d4e89e316cc6ef449b9b32364c1f28d488477126c11d44efa0b601f487844ed822600fc08580ed071107de1b481f700b631a226ac0e702d508e611c844a8457431411543d989aa0f62019c0331b5607ec6ae44eb810a1592039cf8d00e50ce619c9080885f0cec21744e7891a15721eac03f07a9134631e8fec86073544181444f81b22f44227826e899f336c5e880fd074905ae0e8838302d512ee052824e829b053486a443b9d763c641428e368817065437787a4845708ac21d43b78f4a102c2e683b6807b014401e44b9831204cc20540b39f16307c05944ad8c7a3fc2253c38b081d126e1b3826e89032c1c2bf8b0888531c3481d440985ea3dba17fc2ff216110067bb8423083e261a191c29308d9059e0b390030a490bee7ba841f20d10b9e04a809b00510a0e24d8429088d02ce20584090166437a122c1d103c60e0c2da881e83d70b9c19181eb090107de1b28367004907ae17d832505cd062e594832d13b90536200824505060ef470481f71c4900960f5818b029a00920f5c14d03d6062a252c96f14621094517438b815e0e2a24ad11f05f1100686a82450801056e0ad815301e9119653d842312ed039608380e51f2d051e194814688b32c1c211898087b33cac1ec8de8889f17e4599430d81ea0c3406e444d931a108c593424585020a346bc81fd1da105b6122816c864714d456e426789a2134c4ef4245848a0c8c22c8266864709142268f3c847b08f4127431b86460ca418d8aca88772b9c4f5832b16b105b62d0816d1e8211247b044298972134c4fa422b938234c411589f7097627d2072c0e51a622082200cd631cba07dc70d43bd9ac60a0c6a9439387260ef4141853e877b3b341408e5687273c7475e82851c7103860708272860b430451185ba85c329ec53c842512ed0b362dd90e884cf113c79841ff84ca132c36f831082bf1a642b1407d8a3e14a42958cdb092900ce0fc81ff1cb1003e00782490066119403e82ad1aa20b32019c07d077a003e03e824908ca0ab4019815f0dca003c21d82cc801f00cc03e800f091611dc1248465055a099a0afc15f00fa003c33183db091616342c5827d06a20c142004267859a03b41334033806611920afc07d001e198c1ed85db0832092423282ad07260b3403e800f08ee176c1ed822509f6198c20c82ad07260924232820f09e903ce0b1901a80fb03cc03e824901da057c2f0805a82bf375c03e80f31aa2057c0b080ed05c20d76385842885c3188c1ae825b85c2096c53e435d9e0e3bac1f98f0080fb03cc2f0807c856b0d74718407d849238c4252807d01e60ad2252c0f31aa101f6079824b209601ec03e800f097e111223ec0830889115604886b88047002407a8023015e00a21c3c00901ea020c014435d88aa2072154c56d07890a2e50c8a33141e28d44d5835d1451099e50c8537099e378a079c24b049212a41339099055230ac079803303b2016c1458a1f14fa336c502816514110aa613382a90bba412412581610e5626ca133c2a9049206c412580ed04ce0e1c1aa8227209601f403d83fd08f90e1e13382a9036217747e980ed021a12a4124824b087a0e1c1138297143e11f671880f2870f0894825872d05a1099e15487f109521774824900d01d203b463d822304ce1364068888084cf08842ee85db087a139c39682a3070e099c25387e6870f090c40e83970dbe0e1c29284ac86f3318c0ec42a9801e09241bc82a9091a301402d8dd685530de407682a906aa13a40a042a981de03a4007848d01fe03b41bc85dd0bb60f6c113888102820e1c04584e905520592232c24b01e50de600785db04960f6c2468379012a08340808b7286f3412c8b48b72855312342548c7b0aaa10f41e282ff0ada0de48478195055243ea1d8c0830761006e1db8465003604ea21ac3590b1d06ae38883db0c22185c0d585de880f11b427043bd87b6101c6464105820a0ef2200c4e102810e4e336808d044a1004151807f072510062528196877b02cc78143bb8b5e148a1b7c085079d0cfe21a8ad6856b17546ea84010a8e0ad43b68e1e84b30f6c3858258856b1d2c7c385850ac23a041f58dbc80e72ccc698912a806735841f48fcd09e1003e039800f0486092415a8033077638c416780fd1d6a3fac08f81b106de28644d58a29145e40b42d8833f1399) (ReplayFast.packedGroup 6 0xc7c082403d9da60094120805100de00f401c8ec507ee372a012ce27004a3b4460f8ec7010e35e482d90f10aee01c2043c54703fa44da038c11720c50096012817b1b9615bc0f282250a7900962b781e52026165c82e8d790bb617740e0856f20ae01140bd8dcb1c4e3b4c2a6822504923afc1f48ec50aae115405f81f91d72021c22b8071004905ee1f88ed282e7176c2534075845208d403a406f801a01ba03ac0751d55041e17c8bdb1042041a0afc3e1150905762aa866d013610f20a2c68d042904d6007824e8263081c6dd4129844608f208ec6d70ec500ce019800d20621002087c00d0801026e35986af058e16fa038c09b1f0901961b4811b09be003a019c70b1f66092c1ab80050066047482080712112030435e8269039e0bf408781290136055c0a782c500c900ce3858fb306ae1afc27c901900660584346810f0253089c0688a110f4904760b0870b1f660d5c3578555044e03442ed8243021e1e942058083033210c2032c5550b2a4084032829f001d043e125903116e504162a685e881f3155c1d140df8716111206ad0f9220e07b2064d00702d9031e1488a96818b155416a40c18db213da05fc0310cf902f607580e7038600a4094847c816f0a6c1914015802a00740374097809a02da043c2bd03c901e60cd808f028901ae1f081e8802f005c0fe851a80c31b1c5ee402f93ba2b6c58d850916510036125800d00d603b40738087012e018408b81192206001c00180990afa155403c806314260ee41ca8d330fb600ba04cc00708a605cc3118d3320a9021e035836706d2003407690b506ca092c04b811702320c2c2cb805b224631146438a7d050a2fc2036c151031901ae04b80c5012e01b4035800d035a04240738087085a05440608286812f003404c800d01d6039c29a4093a172101a043c1630a76056a025ca771add00ce36c86e10d7100360d6824b001a00cc36e80071f26012c2be809300c243f403185970006025c185855514260e54806802f89560e0c1b4836b06ca00bc299808708f2112454e82d318e9025e08b8093809606b40068033000e06440ca824b0172060c064810f0b2e43fc20f80bc809706b400680330dba3e4c003824b0096018404b84530125025e08b804a812741541c1836906d60d94017852708fe03e2025c1ad001a00cc36e8f930496060c02584c52082303c5b2908c809700cc0ca81ad019200340c186dd1f26001c372836706d20d9417c9055044a0a7c06f83488067012c006824b006601ac03680630942165c0d9809301d2093411980d5050e02241db849c812700cc03681ad01820a22043cb0514aa2a6c1008ad0806700340d680bf009606b41259151010e025c019408780960034125859703661332025c241018e0414025806d00d600340d68131010e06cc28185170c320e7c1ed84b3012604241438253011213943fe40878096428c025806d018e0414098806b035a042414380e9023a0e8425981b9010e04d414b8226826b0b042c19062823b0414025806b018e01b41238131050e06b471880c507b612cc0448c3e820b06b4025806d0512030402540f994522b4452a8481160a080454d40c7822e012e00681ad009602fe07c811e8097010c00681ad01f20904123824b01720f6c08e808d018e025c11280bf0446048406b8289081206e413c82e90526041451181e50ae63fec207849d22e2433c82786f30daa12bc18881eb0096274c55b90331a190416006824b026a0bec08290ad0732423209ac00d049645c4867904f0daa12bc18881eb03b504760d680c9023a03bc098c0e90a4504760d6800d023a06cc28a411d835a003408e862322e2145208ec00d099a45c41bc40f981f203ec0bd8f0a817b19240018745017a0e0c2048c0f01b60fec2fd81c8821f047c1f1866f00ca3eea06fc6b904e9035607f80df0809030e34884f08157145c24b8626814f0ee4357819880f30b8c84c4033817e0a2200bc3dd0935003608d800d0086005c03686ef0496031401984890916423417d83f9075605ca019c4391781005e00183830172303c2a983fb07d22eba006c241001a01b403580a70916122412580c1023a02ac087801705f612e42e483f8801b029c245811b08ee06b41258247021e005c098808d0126025c05f8223044a00b406384c301aa0484821803300c615e433682a302ba13a403c85e7001a0a0421981eb218a1c1c0614079a0da0ab46b0827702720a0c7da851907d23f32019c07909e613a411580328263029c24584cc821f029c24580a984964232053c241014e031408d824b0b2e029c087906d012e024c0d68247002e02fc1118225005a03d426180d509e6095c054813103fe04ec20981ea8263354488481e50a520e9c1e883ec8153092c054848c821f029c06280a7021e121c08d824720da024c04681ad017e088c11284c301aa11140988e3103fe04ec2098a33135628a450c8a1504ce1322098ca19074e0fb42068501096a0f4419889cd0b62161c29885c90d72057c1b0410f823606b424680ff014e024c12583db017e031c261825701530bec08283ad045a2f6c2518dce814f043c08c811b035a03241238017014e02a402184e2821f046c09a824708ee10a4145811b026a10a412384870a7e01ac036810f035a030407a80ab04960a940ea817d0262094c18e872109f9)))) (q (q (ReplayFast.packedGroup 6 0xb3c0ad814701ce03ac1c5847b15ee105c4c1417b86da318c02d814708f62c544c18a75161a0684194817a828f29f458d898b16520ca40d086fb06ea41c4161412782aa136c257903116162c045818685024e2c2c1b680ed059e318c0a38a72824f05540068981034240c4585807b024e2ae454d90ed01da29ca039c15506da40c41ed80ed01ce03ac0b08163008608c4085815b0716445c63186231e7a37fc78e83df041e01cc7aa423182aa0db48188eb5222e318c311805b1df505560aa8fd109b640c4076826904fa3ad421f84750c462b4402d823084d3039c075800d07b6042c0ad838b1fa22d1c0c6897c82ab3f440aa402380460a020aac4db02aa0a0413f415589b640c40aa8d0d0e2601ec13480fb00ae056a0aac4db004703fc1ed81a702b6039c075815300ae0e2c01181550a563fb2140c0ff08de1344239427fa22e343213ec4db07b6069c07f8fc101da039c075821d07020e2c0aa8fed0a5618f4361407f80c618d403f42798d1a1ac48434091a11215ec048427795a226044ba8b08812f15342a48e348007000c04b4035800600d213ac0030761026e001809a82bb000c0ae415f8006057a138c00309d902f600180bc80db000c036415b8006056a00dc0030035065600181948047000c011426d80060a82134c0030b35037600180dc84cf000c2db425f80060eca129c0030575093600182708483000c287423d8006111211cc00308a108ce0018462845b000c1f0400980060022115c00306a108a60018300843b000c1c2421580060baa105c00305a1081600182c68403000c16241ff800609fa0fcc00304f907de0018204809f000c02741cf8006073a0dec0030379028e00180a28333000c0cc41938006064a0c2c003030903d600180f483e3000c385868f04fd07be254843c83db0a643b5414980060ec410f4127a0260bc431d8713024e122c0a4867b04be09b41dc40df8006039c075815301bd019e03382fa83d3000c088820483b7000c0d3837080cb171486085ce8083171402085428007019425f90ff0005001e14d82268007000c00381db07d62f7a0edc3e90005040e2b7810283ab1c4482c41d1833a2aba0e4c96f082e289a0e1caa102fe2af2048c0910d790706042838b079906e600383d48263070c098406b8dd601aa0b4c1af02d106ce07684ce83231b940c841ad800e0fd20c1c70d0305015602a8238832b070c1c340b98172106a0c8c5f9061901f6297807c808315b4020418d8846105c57e41838d1e1ada0bec55f0fae2ab20bdc685098d05e60bc8a0282e70f3c27583c882ab11c42378575076905162128ad88267445c200410585e60d1c7f140a780a201ba02cc1d1070630cc02a805902a9024e003803f02c200d2046c5cb028901fe388867a800f001c032c36b06ca026201bd0ff001d001e25f90ff0dba1b9425f8065044a1ae4049800706ce0da43758365011a000c03f8c0f083e00dc33d90bd0546016c0fb8a7d190605841f98c7c806f00dc1c180a70f3a1d4c5f58f9f03de0efc08b8132814f045c1f4851c81270e0c0e8811921fe046c0074065801a01941c181d10dde065436e83650bbe04a2032c00d06d60d94032866f0126093c1c181d12082003a049c0650cde024a032c065020a029c049c225012504160c180a786d23df41c181d10dd60d9414f849480cb1b9436e836b06ca046487f80650133003412740939f3a00348258119022204240068005007603b4073816101261b745ce850b012a0834029809902e62dca049c14f01ce0b4404b408b84460ce411f821e80f7022c049807b021603ac00683db01ce04b41d280a505ee0d040538313071a093a053c2f105ee00343148f7d0bea19dc388824e811701ec08583a501d6039c05282f706ce00341ed8665049e0aac13e407b81d6039c049812d06ce069c0458097014e0a1c03d83411c41029e053809301da3ad41a08170814f069c1b3812d0126039c0758217012f0f6c1028294811703ac07680e7012604b41b381a707b6058c0828171014e0c4c3978f7d04e612b428b848302f6025c1c582190ba203ec045841082f703ac07680e706ce069c1ed80a5043a0e1414a409781da058c0b880eb034e0f6c04b84fb0431025e00681810106025a053c3670dc23fcc3b88695014d05c6096844f061d041607580e7012604b41b381a7001a0f6c1568eb507fa0f84052838b089641747f98b32812704b41b383db0916122407380ed01d61114052838b02e2058c049807308822d3c2708709200a041405e8055055a0ef20b8c3db01ce04b41b3844501d60e2c052804301da046c08c81a70682400c0b582ad001e05ec0b886e10ba62f44189417b8daa088c18a4171868208ec1118170820b1c441b384f90d5e184430b865f0a21022e0e2913101160cba07cc98108422c1203acb47215901c62a68ce4806b003408a810d071100c62cb9021001d009671380311da2009473e81f10ac200d46bc87291da61d2c7c38ba2806b01c471380351b96003463283f480e3009473e80311da2158471381f10a8e3b4c2eb8b508063003487f80311d8900f6006912c80630f9c1e983eb1d9e3b2c8ba8dca804b00940188ed104863b4c07c83e91d8900c6713803d1af207f40188025046a3aac1148243047e1ca43a48ed30eb6167c03a820b1b96089475f85d71442) (q (ReplayFast.packedGroup 6 0x53c17380fb01ea012e1c58066808b0114006802301d6039c0d38073029e0544097824300a23e2c8744047829a012a022c2210446069c0048003225e03ac0b385211f0a1ff2016c07304ea03f4119400982c6054c07680e7136603ac0d383db044e01cc004822d0466083407e82748013003407680e71366058c0d3815301d6089c039824f0006008c1ed80550b82086c2d5820d005a07dc00480f50716022c0228239213501162988cdb044e16ac006824f225e12bc80c8045008e025c0a6804f020e0b6405c831b1b92427c1f2843a812f025c0839076812f0e5425540478236011c0278cf8808f041c023404582360b2c1c980a304120e640278a7d026a0112045c00d07b6039c0758153034e058c07689b3044e015410d81f700e600641274055801a03b407389b302c6069c0a980eb044e01cc1278003142208740c980198086003a001c00d07b6039c075812d0006064c1c583410032135402a8226803301ec076800d0116025c127801900060be407380eb025a042c08b811b0682008c0d3809d0c46318c8568044813b264c0ca80e4811700341ed80e701d604b40018193071601c6011824921d1011672b8da91ed201c47504003812e0d0409690a700f6039c07580ed0046069c00683db008a09241bf86d70daa3de404e8315041a07dc001808b045a037c159827305c60c0a04bc341025a039c07580ed034e02944fc880d07fa1a5407040458682039c0768045026e089a022c07b01da003412780190c4604b407380eb034e0f6c10b820d03ee011411680371aa2096c25e82b300b638d404b8d86826f05c40b580e701da287c0ac881c80d701ac09b4019868a00620d5c11709dd04de09b826c83530f6c12b407588ee01d201ac03f0069065e006827080db044c036415584ca0b0209dc23b057e036209cc2cd049d034688d8a1d001d02261288466803342e4125801909f101fe888800e80a30344113404f8b4e16ac0de40498076045c08c811100de013c044807f02aa03b4024806f00a20ab40cb82a302723a1c113404982aa0cf4006803b225a045c08c808900fe0054084914902220554803858d07b61c440248f9d01da01bc027813b066a445c5b94155822e0464044807f001a43f401d806f009a44b408491490222005410e8155019203e2044c03b00de0444027858d0b161c4432e80890a62099c12981cf0926007c07681ba8113162c38883db004f176c0134029871600a404487a483232dec20740ab8a3e14ac31b80aa8317171c2e185c50a0a341a0c2d05721be177a044c08901e905ee12587b0817f092417c40a7832207e204ac0a70bc63f8c0df809502f602fc2cb8f1b211a07ec71c417b835e0dfc36b8fe3037e05ea04ac1af06fe1b5c04a81bf0bc606147f183ff215a02fc00689a5001a062c0d4842512de26344b682d7064a25e4265897a83532c9c51889db064a0b5c0e1418b945e276459182d7064a2a7c2658aba830b06fc1ff8185035e0dfc36b85e31fc60ffc00682e1001a02540c5832d13b225b421289da831728d459182dd08ba02fa0c2c18b14f9029e0d7837f0dae3f8c0df83ff01da318c31180a71e3a05ee856809581fe025423940a7835e0dfc36b80eb014e039c076817b04de113c0968217000505ee0df85e30b2e06bc1bf86d701d6029c07683ff0c46318c7f1800d1e3e00940bc817b1f8642b4170827b017d05ee075800d00de44b402890b1215a3a8405f81f51ecd029e77a80a71039056e1e880f482b31b5c36f86e716660852094c5130251055e88b90e8817f3be40e583f11ba20fa41eb8ee320723bba04bc0bf0aa2025c78340918122089c0a8815901e905261d4850d07963cb423580f4826b180430285a282632b3c20b897c81b306141848214818319741298026817b0f6c29640b1943a0192051ca011322281a04ec6d506fa0c4a04ac00d07b63f047f880531f3a098a048c1570371023631d84de810700fc04e4077a092123202fc1b107f9015e0e681e68033331409690050032156428f85f1038a036402b81a9034e06cc0758083036e08dc0fb813480af03647be9031038a044c15b821901d60e2c5b94019800a17c40768624800b0d5c03d80570032001430b8227034e039c075805f0cbe0bbc844821b02a6000a02fc019034e003402b822700661c2400286110c2e186481880ab0232043405e8275026206140518279048607846a884a480af006400286110c2e18643848161029e42240608033012a02ac26a823d041a015c04840198cde19843848fb9000a003402f80950356088c12f8b6f011a01dc00c80b102b5017e0d3800d0cc2042c02f8b6f039e0524113405f821600343308709000a184430b9031040e090c0c280a30d5e388408b815b03c2017c1d790e882b7042c172400180021c9a079c0f30239009e2aa8205004d0556011881e828f07fc2ca409d813a042c089820a813731ec2548005087a155484c90f70135049e63182771601008e011814f02a6010c0a040238046046c09381610086122c07681631fc6127a093c00d0046039c075823d014a1fcc854824e80e70f6c052821300e5008e0118127009a03ac03741278046413c09380fb02b5049e1ed80eb0212076a011c0230f2d01ce01680f48047136c0119117024e01cc0aa836d09b612bc818800d07b603b4631817b01fa) (ReplayFast.packedGroup 6 0x2c9c1908abd085e009c348823f0e1e04f45838117103e015c0df8399164a00c42834063801a26240478a7b022e0034089808100ee01ac6188015049e3724113806300d9020609e8079801a020a03bcd471bbe15046d9822719ca021c6df87a91bb501c601789da80db08dc10880dc80d7010c79083e91e1901867d58066807300e40bd404f82322d1a024c249000100ce0068401001a2624019818c808300340994033946206c4592819d06da0b7c04c8aaf016a1e3c39f80330242048c86083fd157a288c0384033801a262458384d300f100be0188033005d00c6592824713122c645188041164e40c41a789db1fc608fc0cd803109820b2c52c809f020a42545838a7b154216640e98079157a1cf439c87790ebe0abc03b822e80832c64020802313b501065928247131200c4020810514f501060cd86850dea153c5834033848e023c4c44031836a1c6c0908123024a2af458c83370d3600bc7f1813f00d6165c1af8a30805f06d438d802f006204840918abd066e1a6c6988fe3044601ac5188261037e165a018ca31048e2624583802f0336041453d81430e7a1cfc401881722b63f4488b8b2708ee2c9416e8032805f0c647f180d3164e0cb41798a7a80371a1c078400b82aa006a004c00900160b2c3f8800d0002165c0178a19012e35441ad8ace801300347ce8e310012077c0d4400b80160034000802f028a25f2005c2db145d00267188001059620740c786e7001242fc17d40099c620b2c50f82970046000471882cb143e094407e81550b2e00c40f584dd009d000616783db049638c4165802f15b6000400485550486002c56b833f0082011c602881d1a121b7c6b880ed00922b72005c00105960f6c004851f0aae00bc167824b1c622d1c24380d1026217142078065031202bc01b800b03d100060178e31059e090c25e84cb155a092c4be82cb14a6096404f8add0d0e000c0f589c700c2048c000873903b9013e4d58a15146a031c50c402f805e0034040804f08422c82027c02f05be01ca020c0fd099611840aa80b1097900be011800d008238c41678081005e0b7c51a89ab0a6e2a5c3c7873f09ae052a017cb290df60684011804f06ee1e3c39f89dd011e07740178397157d010671882cb0e1a40c400680fd22ae06c48248b1d095e1364040806d0846105c5928aff1eda010463d836f02b501b638082df13560724211808f146240cc7b6806d02ca2852040c96f05be262a030c19b0342271a02dc00d08c901460068200809305f44e3401780a2005c1ec40458bb6177406c403f8e2201147b6403380c203c2018c11900b5007e1f680811bad005600a800d0aaa00fc00f83a3006200cc0378437009a04a2019c555003e0e8c01880150b2601b40138181001a15a409440318b2e007e00a9041001a009c2aa85db003e06b4018401f800641041ed865d033210646628033073a0424088804d003e03d2019c027001e090c081401587b6009c0368555002a15b42ca86670066060482080490bb6003c0608498809315545098014806715b40248592802b005482083db004e155421b80310cce1974019856f0746115c1218cc5020500ce0198015801a00542aa843721fa0f6c01d84a7011616542cb81ef0ad617740f8824d1101022e006804902ad00ce006802700da15540c09041001e00cc0c890e8806701b488b8b1d0189009e337859700660f6c013403380661c2c04e82e9053a092400683db0cde0b2c03685550bfa15f463d85950136051c2b681f122d61a4417f90ad051a0254045809102de25f40508986813b19bc2aa88130aaa092433782f901fa1242013c66f0aaa12dc4f680270b21025e56c841d12f902565908adb157e40bc4ee40918cae44ec4038ad515ae271c3e985808117121432b88090f22022c89d81d112d9022e2588ad680db0f1433684b70cda022c2cb83c50cda15a42978c7b0a5605742ee806c81170f14297852b0cda31ec15485550b2e09540f8817280fb032406d816c80b3003402c407784a2080c80a4073815216f2013c5dd004d001681884012062019c2e2800507b60e3c079822a80e308442dd406da092019a02fd11700cd01060208d3e80b72c7408740558dae18ec03b404f95b60cac4ee404b888e0502023cc1f00c901161ed8665083100b627a8d48804b034c14e818280333fac0c0805e801331ec81082b4800700341ed80e701d6000c1c580710011000e004823f01da00b40c38091005a04bc0958153000603b4004801902d242d41a682490ed2008c292907b0196426c7ef8025022e011c0bc40259bc229dc06a825b13fa3c0401282a71d4900b6004834d032608f404a401980120d3400180e701d603b40d384d5044e08fc00c8571005a087a00cc52903ca0bb412e86d706fd00260d380ed01d6039c0018019009600240c480a5036e01f41194009808a012c00c84d50012000c0768023034e0f6c12181ab009e08840b38f7b0a5214c408f81e519b60ac2027c4d501da069c048822701fa0912022c0190096135407380eb01da008c0d3800d0976093c11a8091044e061c08680fd066603fc1ab815f0a3e14ac055900d060a0e6c85684e700b63b840934019808a00340d380eb009e054410080190097013c07380eb00460f6c025806c808b003402280230271013e02280e701d6008c0d383db044e))) (q (q (ReplayFast.packedGroup 5 0x3bc074801f09160434004850100aa01e404585a50a5214c412985df0c8e012c29485a5010e0f0c50e800a80f3007c01a805d8086220202ac01f0916011c2cb4009803e122c02e8055078e0124004809880ab007c245805d00a21fc414b83471c62015422f405d803e00d402183ee80a7003c12181e2803f01440d880ef00f6445c00c80431fa238c400f4051836200ec02881191fa6035c084803b03621b6402e808700a600a202ec04f009500fe2e2803e80af000c03c404b80ae0012016c08d005a0fc46cc4047823243fc08d810d022a003c2b7804b0166019402380b501a2017451180ad0c8a3e840d480a6809700d408c90ff0236003c2b7809101d203bc0db804b0479024608c90ff0236003c2b78003103e0c5a01ac0030069023e08c90ff0236003c88b8489143a0194033408b87a2022c11e408d87d600b202bc18d082a015a006c00d08b100a61ed802881170f6c0e04089801a03e2043c3db094d020e006844c81030f6c120407b87b60a5203bc00d186501c6006897a80db00344be406b801a25e2031c00d1309015e006897e808300344c14033801a262a018c00d12d900be3888d0f1fe6090c046401b805e005400d402f844a006c888802f049630cc1ce82430e160614007872b02ca02f408e84a90592065c05f401b805e006c125872b04b226ca017c161003705d4112801506b90016020800313b600140198ad8800b000c4ed802f160e2c9400189db163e11fc002803114f60d2c593860102ee2af40bf801a80632c9400282dd1461001600189db164a00145838031164e015c58f84270f9e1cec1ff834b067629ec0718abc80af000c03840318006276c0178b25160e180400189db163e11fc0cf880b09fe05dc60e862b14f62af42658aa080372a8416b8a30800b2c1c165803100362c7c0318ad91f4606943c787d300d6276c0028b2507220d5c5934005800a0bd453d400580d6276c165801b163e018c56c8fa30f161f8c3c787d3001a015c0028b2680d70b2c00d8b1f00c62b647d1878f0fa62c1c21380411649006e88b8023003601ac5928b0714f6181401883190596276c0178ad906b20dcc05d878d16321dd4044828e80d72c1c01882cb2062276c1a7834315b22af469484d3019d018e1bd8030803700c41aa8b25059600c418c806315b20dcc3c587e3160e2c9c1a9833d13b6006c55e4063868e00c601882f305ea2b64001803313b500c6018800313b5015e006898900462c7c0d18b070652071c1c88687164a01ec55e4031823629ec031832715b20c8455e832d164e10bc01885f1078100c653d806306422af42368a3114f6018c1938ad9065a) (ReplayFast.packedGroup 4 0x119a00cc02300cd005e2ef871700cd0046001805f017e03f400883c90a5214840a481b100cd004600880670362136483a40118492017c05f80fd00123e34113835908ce0c1c13582b9008a019c38b81b10b52021407a400d807601bc026803d009e0182004c009009e019c01c800980ae00243889117001a07542ef8f6d06c6170c0348d51030a0794001801103da404a006c009011e0024388800d08d2177a006c00900fe002e3888243005e179c31d80150cf50026024906d001e090c00d83a700b2078c0498161003213a2002c00502362c7400580050012445c5c84009800a010c0048057001a1c4c1bc400d800a046c7e9400b8086001408d8fd1000a002402b811b0046110c58e83ba8013001408d805100460bcc021829b032e110c0048b4722a1002614d800903d62734012801680130a7c14d80b70186005c29b4005a22e00140288023001200d403b80190086014a004c005008601246eb4005801201440119117000a00647e88b1d008638c41dd8dd7044a1032002c043006a05040048035008611dc88b80510fe2008c257800d0016136400f800500b6108c3028032803f001402d842300620104031842b08b61ecc3db87b90f821d0407b8805004201ac038802b00d9002e88b800d0c4607642fb8082801301443f881b10046)) (q (ReplayFast.packedGroup 3 0x1a000c043000e3db400180090e221c640008dd68007010c00380031a7e0034039800903ae00b40fe8c2a8007001c2e280090492000c005803f01020bd421a400ba1fe17740038005095231ec12480270b8a011c089810b0016003c080808902da036c11480290c8a03bc17c400f80fa0222005c00700120f445f281930806301c03a80cc800f002c00780091f1a001a005c0670e2e0034009800b001a00da005c0470486002c82b8c7b1741003e008800d002e43fc00a800e802f00440338717001a004e00b85a90316004c7b9800e802b3e3400480150bb6090c113806704921c5c00c853920ae060c00e83590276) (ReplayFast.packedGroup 0 0xa043c000800900b900060068003000200dc0f9800100ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23874 : (runProg 6 (evenMask 217) (s23874,get4 s23874 0) p23874).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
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
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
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
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h40 h74 h76 h82 h84 h86 h88 h100 h104 h106 h118
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u102 := (R u38 Z1924 38)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s23874 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3859,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z995 u24 24),(R Z5224 u84 84),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2015,(R Z6200 u82 82),Z2015,Z2015⟩,⟨Z2977,(R Z7032 u118 118),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z227 65),(R Z4212 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1293,(R Z5559 u106 106),Z1293,Z1293⟩,⟨(R Z2263 u36 36),Z6482,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3123,Z7333,Z3123,Z3123⟩⟩,⟨⟨(R u79 Z550 79),(R Z4526 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1465,(R (R (R Z5768 u36 36) u100 100) u106 106),Z1465,Z1465⟩,⟨Z2492,Z6656,Z2492,Z2492⟩,⟨(R u63 Z3271 63),Z7684,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4861 u36 36) u100 100) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1659,(R Z5947 u118 118),Z1659,Z1659⟩,⟨(R Z2668 u36 36),Z6825,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3885,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z5265 u84 84),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u40 (R u38 Z2045 38) 40),Z6252,(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨Z3013,(R Z7216 u82 82),Z3013,Z3013⟩⟩,⟨⟨(R u15 Z309 15),Z4360,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u74 Z1333 74),(R (R Z5614 u36 36) u100 100),(R u74 Z1333 74),(R u74 Z1333 74)⟩,⟨Z2338,Z6530,Z2338,Z2338⟩,⟨Z3190,Z7391,Z3190,Z3190⟩⟩,⟨⟨Z618,(R (R Z4580 u36 36) u100 100),Z618,Z618⟩,⟨Z1506,(R (R Z5784 u36 36) u100 100),Z1506,Z1506⟩,⟨(R u113 Z2526 113),(R Z6684 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3320,(R Z7730 u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z766 15),Z4894,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5998,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u49 Z2718 49),Z6869,(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4030,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5297 u84 84) u106 106),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z2133 u106 106),Z6330,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3061 127),(R Z7247 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u88 Z385 88),Z4419,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1388,(R (R Z5671 u36 36) u100 100),Z1388,Z1388⟩,⟨(R u38 Z2357 38),Z6558,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R Z3229 u118 118),Z7592,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z685,(R Z4660 u106 106),Z685,Z685⟩,⟨(R u86 Z1534 86),Z5837,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2542 49),(R Z6712 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3458,Z7765,Z3458,Z3458⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5134,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1886,Z6054,Z1886,Z1886⟩,⟨(R u127 Z2834 127),Z6922,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3733⟩⟩,⟨⟨⟨Z141,(R (R Z4152 u36 36) u100 100),Z141,Z141⟩,⟨Z1259,Z5510,Z1259,Z1259⟩,⟨Z2212,Z6438,Z2212,Z2212⟩,⟨Z3101,Z7294,Z3101,Z3101⟩⟩,⟨⟨(R u65 Z449 65),Z4470,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1415 u12 12),Z5726,(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z6596 u118 118),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3254 127),Z7646,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u74 Z715 74),Z4718,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5856,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2598 49),(R (R Z6762 u82 82) u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3539,Z7839,Z3539,Z3539⟩⟩,⟨⟨Z962,(R Z5165 u106 106),Z962,Z962⟩,⟨(R u38 Z1932 38),(R Z6095 u118 118),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2912,Z6991,Z2912,Z2912⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3864,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1044 u22 22),(R Z5234 u84 84),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2024 u104 104),(R Z6212 u82 82),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2986,(R Z7175 u82 82),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4228 u84 84) u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1301,(R Z5568 u106 106),Z1301,Z1301⟩,⟨(R u76 Z2278 76),Z6492,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u63 Z3140 63),(R Z7341 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u76 (R u74 Z593 74) 76),Z4542,(R u76 (R u74 Z593 74) 76),(R u76 (R u74 Z593 74) 76)⟩,⟨Z1480,(R (R (R Z5772 u36 36) u100 100) u106 106),Z1480,Z1480⟩,⟨(R Z2502 u104 104),(R Z6666 u118 118),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3291 127),Z7689,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4865 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5968,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2673 u36 36),Z6831,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3982 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1129,(R (R (R (R Z5270 u36 36) u84 84) u100 100) u106 106),Z1129,Z1129⟩,⟨Z2083,Z6260,Z2083,Z2083⟩,⟨(R Z3017 u106 106),(R Z7227 u82 82),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u79 Z331 79),Z4378,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1349,(R Z5632 u106 106),Z1349,Z1349⟩,⟨Z2344,Z6536,Z2344,Z2344⟩,⟨Z3198,(R Z7397 u118 118),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z645 79),(R Z4624 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1513,(R (R Z5788 u36 36) u100 100),Z1513,Z1513⟩,⟨(R u113 Z2530 113),Z6692,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3326,Z7744,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z787 79),(R Z5062 u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1789 u36 36),Z6012,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2743 113),Z6877,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4042,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z5307 u84 84),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2138,Z6406,Z2138,Z2138⟩,⟨Z3071,(R Z7256 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4430 u36 36) u100 100),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1393,Z5693,Z1393,Z1393⟩,⟨Z2361,(R Z6563 u118 118),Z2361,Z2361⟩,⟨(R u63 Z3238 63),Z7607,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z695,Z4676,Z695,Z695⟩,⟨Z1538,(R Z5841 u106 106),Z1538,Z1538⟩,⟨(R u49 Z2546 49),Z6721,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3488,Z7793,Z3488,Z3488⟩⟩,⟨⟨(R Z886 u22 22),(R Z5141 u106 106),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R Z1918 u102 102),Z6063,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2846 127),Z6960,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3741⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4168,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1265,Z5531,Z1265,Z1265⟩,⟨Z2224,Z6450,Z2224,Z2224⟩,⟨Z3109,Z7301,Z3109,Z3109⟩⟩,⟨⟨(R u76 (R u74 Z488 74) 76),(R Z4488 u106 106),(R u76 (R u74 Z488 74) 76),(R u76 (R u74 Z488 74) 76)⟩,⟨(R u76 Z1423 76),(R Z5736 u106 106),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R (R Z2400 u102 102) u106 106),Z6612,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3258 127),(R Z7650 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4730,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5860,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2621 113),Z6768,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3553,(R Z7848 u118 118),Z3553,Z3553⟩⟩,⟨⟨(R Z967 u84 84),(R Z5173 u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u40 (R u38 Z1936 38) 40),(R Z6172 u82 82),(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨(R u49 Z2932 49),Z6998,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3874,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u86 Z1051 86),(R Z5245 u84 84),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2029,(R Z6220 u82 82),Z2029,Z2029⟩,⟨Z2992,(R Z7180 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R Z268 u22 22),(R Z4240 u84 84),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1314 u10 10),Z5580,(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨Z2300,Z6500,Z2300,Z2300⟩,⟨(R u127 Z3154 127),Z7349,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u76 (R u74 Z602 74) 76),(R (R Z4558 u36 36) u100 100),(R u76 (R u74 Z602 74) 76),(R u76 (R u74 Z602 74) 76)⟩,⟨Z1495,(R (R Z5776 u36 36) u100 100),Z1495,Z1495⟩,⟨(R u49 Z2509 49),Z6672,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3295 127),Z7696,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4884 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5982,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2695 u84 84),(R Z6837 u118 118),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4002,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1153 u24 24),(R (R (R Z5274 u36 36) u84 84) u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2096,Z6280,Z2096,Z2096⟩,⟨(R u63 Z3036 63),(R Z7235 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4396 u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1364,Z5659,Z1364,Z1364⟩,⟨Z2349,Z6546,Z2349,Z2349⟩,⟨Z3210,(R Z7451 u118 118),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z656 79),Z4640,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1522 u22 22),(R Z5820 u106 106),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u113 Z2534 113),Z6698,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3357,Z7754,Z3357,Z3357⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z5103,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1812 u100 100),(R Z6023 u118 118),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u38 Z2756 38),(R Z6905 u82 82),(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4124 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1235,Z5430,Z1235,Z1235⟩,⟨Z2144,Z6412,Z2144,Z2144⟩,⟨Z3091,(R Z7278 u82 82),Z3091,Z3091⟩⟩,⟨⟨(R u1 Z424 1),Z4448,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1398,(R (R (R Z5710 u36 36) u100 100) u106 106),Z1398,Z1398⟩,⟨(R u38 Z2365 38),Z6568,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3244 63),Z7631,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u74 Z703 74),Z4696,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1542,(R Z5845 u106 106),Z1542,Z1542⟩,⟨(R u49 Z2550 49),(R Z6748 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3495,Z7808,Z3495,Z3495⟩⟩,⟨⟨Z917,Z5147,Z917,Z917⟩,⟨Z1923,Z6080,Z1923,Z1923⟩,⟨(R u127 Z2852 127),Z6977,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3760⟩⟩,⟨⟨⟨Z194,Z4178,Z194,Z194⟩,⟨Z1283,(R (R Z5543 u36 36) u100 100),Z1283,Z1283⟩,⟨Z2238,Z6460,Z2238,Z2238⟩,⟨Z3114,Z7321,Z3114,Z3114⟩⟩,⟨⟨(R (R u74 Z510 74) u106 106),Z4500,(R (R u74 Z510 74) u106 106),(R (R u74 Z510 74) u106 106)⟩,⟨(R u76 Z1430 76),Z5749,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6620,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3263 127),(R Z7665 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4776 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1627 u24 24),Z5865,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2632 113),Z6776,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3561⟩,⟨⟨Z974,Z5178,Z974,Z974⟩,⟨(R u40 (R u38 Z1940 38) 40),(R Z6186 u82 82),(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨(R u113 Z2947 113),Z7011,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3879,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z1058 86),(R (R (R Z5258 u36 36) u84 84) u100 100),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u40 Z2038 40),(R (R Z6228 u82 82) u118 118),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z3004,(R (R Z7186 u82 82) u118 118),Z3004,Z3004⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z4332 u36 36) u100 100),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u74 Z1324 74),Z5607,(R u74 Z1324 74),(R u74 Z1324 74)⟩,⟨Z2327,Z6516,Z2327,Z2327⟩,⟨(R u127 Z3165 127),Z7357,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 (R u74 Z606 74) 76),(R (R Z4572 u36 36) u100 100),(R u76 (R u74 Z606 74) 76),(R u76 (R u74 Z606 74) 76)⟩,⟨Z1500,(R (R Z5780 u36 36) u100 100),Z1500,Z1500⟩,⟨(R u49 Z2515 49),Z6679,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3299 127),Z7711,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4890,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1736 u36 36),Z5991,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z6846 u118 118),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4010 u36 36) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1167,(R Z5289 u84 84),Z1167,Z1167⟩,⟨Z2109,Z6310,Z2109,Z2109⟩,⟨(R u127 Z3050 127),(R Z7243 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z353,Z4406,Z353,Z353⟩,⟨Z1371,(R (R (R Z5665 u36 36) u100 100) u106 106),Z1371,Z1371⟩,⟨(R u38 Z2353 38),Z6552,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R Z3225 u118 118),Z7577,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4652 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1529,Z5826,Z1529,Z1529⟩,⟨(R u113 Z2538 113),Z6706,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3451,Z7760,Z3451,Z3451⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5116,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1817,(R Z6034 u82 82),Z1817,Z1817⟩,⟨(R u63 Z2814 63),(R Z6914 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4140,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1248,(R (R Z5470 u36 36) u100 100),Z1248,Z1248⟩,⟨Z2153,Z6428,Z2153,Z2153⟩,⟨Z3096,(R Z7287 u82 82),Z3096,Z3096⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4456,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1405,(R (R Z5714 u36 36) u100 100),Z1405,Z1405⟩,⟨Z2377,Z6588,Z2377,Z2377⟩,⟨(R u127 Z3250 127),Z7640,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u74 Z709 74),Z4710,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1549,(R Z5849 u106 106),Z1549,Z1549⟩,⟨(R u113 Z2575 113),(R Z6754 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3510,(R Z7817 u118 118),Z3510,Z3510⟩⟩,⟨⟨Z934,(R (R Z5153 u36 36) u100 100),Z934,Z934⟩,⟨(R u40 (R u38 Z1928 38) 40),Z6088,(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨(R Z2881 u24 24),Z6982,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4199 u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1288,(R (R Z5547 u36 36) u100 100),Z1288,Z1288⟩,⟨Z2243,Z6474,Z2243,Z2243⟩,⟨Z3119,Z7329,Z3119,Z3119⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4512,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1442 u84 84),(R (R Z5763 u36 36) u100 100),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6626,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3267 63),(R Z7680 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4828 u36 36) u100 100),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1631 u24 24),Z5915,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2636 113),Z6817,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3575⟩,⟨⟨Z984,Z5192,Z984,Z984⟩,⟨(R u38 Z1944 38),(R Z6194 u82 82),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u113 Z2956 113),Z7015,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3860,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1023,(R (R (R Z5225 u36 36) u84 84) u100 100),Z1023,Z1023⟩,⟨Z2016,(R Z6202 u82 82),Z2016,Z2016⟩,⟨Z2978,(R Z7034 u118 118),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4214 u36 36) u84 84) u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1295,Z5560,Z1295,Z1295⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z6486 u118 118),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z3124,Z7338,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z555 79),(R Z4528 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1470,(R (R (R Z5769 u36 36) u100 100) u106 106),Z1470,Z1470⟩,⟨Z2493,Z6660,Z2493,Z2493⟩,⟨(R u63 Z3272 63),(R Z7685 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4862 u36 36) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5956,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2669,Z6826,Z2669,Z2669⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3934 u36 36) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z5266 u84 84),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u40 (R u38 Z2046 38) 40),Z6254,(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨(R Z3014 u106 106),(R Z7222 u82 82),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u15 Z317 15),Z4370,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1336 u82 82),(R (R Z5615 u36 36) u100 100),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2339,Z6532,Z2339,Z2339⟩,⟨Z3194,Z7392,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4584 u36 36) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1507,(R (R Z5785 u36 36) u100 100),Z1507,Z1507⟩,⟨(R u113 Z2527 113),Z6686,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3322,Z7736,Z3322,Z3322⟩⟩,⟨⟨(R u15 Z767 15),Z4899,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1786 u36 36),Z6000,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2719 49),Z6873,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3645⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4032,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5298 u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R Z2134 u106 106),(R Z6344 u118 118),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3062 127),(R Z7249 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z390,Z4420,Z390,Z390⟩,⟨Z1389,Z5686,Z1389,Z1389⟩,⟨Z2358,Z6559,Z2358,Z2358⟩,⟨(R u63 Z3233 63),(R Z7595 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z692 u10 10),(R Z4664 u106 106),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u86 Z1535 86),(R Z5838 u106 106),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2543 49),(R Z6714 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3460,(R Z7766 u118 118),Z3460,Z3460⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5136,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1911,Z6056,Z1911,Z1911⟩,⟨(R u127 Z2837 127),Z6929,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3735⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4160,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1260,Z5520,Z1260,Z1260⟩,⟨Z2217,(R Z6444 u118 118),Z2217,Z2217⟩,⟨Z3105,Z7296,Z3105,Z3105⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4474 u36 36) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1416,Z5730,Z1416,Z1416⟩,⟨(R (R Z2396 u102 102) u106 106),Z6600,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 Z3255 127),Z7647,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u74 Z716 74),Z4720,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5857,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2609 49),(R Z6763 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3540,Z7845,Z3540,Z3540⟩⟩,⟨⟨(R Z964 u84 84),Z5166,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u38 Z1933 38),(R Z6096 u118 118),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u49 Z2920 49),Z6993,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3866,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1045 u22 22),(R Z5235 u84 84),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2025 u104 104),(R Z6214 u82 82),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2987,(R Z7176 u82 82),Z2987,Z2987⟩⟩,⟨⟨(R u65 Z239 65),(R Z4230 u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1303,(R Z5571 u106 106),Z1303,Z1303⟩,⟨(R u76 Z2287 76),Z6494,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u127 Z3151 127),Z7342,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u76 (R u74 Z594 74) 76),Z4544,(R u76 (R u74 Z594 74) 76),(R u76 (R u74 Z594 74) 76)⟩,⟨Z1490,(R (R (R Z5773 u36 36) u100 100) u106 106),Z1490,Z1490⟩,⟨Z2503,(R Z6667 u118 118),Z2503,Z2503⟩,⟨(R u127 Z3292 127),Z7693,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4866 u36 36) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5970,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2678,Z6834,Z2678,Z2678⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3994,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1141,(R (R (R Z5271 u36 36) u84 84) u100 100),Z1141,Z1141⟩,⟨Z2084,Z6264,Z2084,Z2084⟩,⟨Z3018,(R Z7228 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4382 u36 36) u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1350,Z5638,Z1350,Z1350⟩,⟨Z2345,Z6538,Z2345,Z2345⟩,⟨Z3200,Z7422,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z646 79),Z4628,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1516,(R Z5817 u106 106),Z1516,Z1516⟩,⟨(R u113 Z2531 113),(R Z6694 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3328,Z7745,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z788 79),(R (R (R Z5063 u36 36) u84 84) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1808,Z6014,Z1808,Z1808⟩,⟨(R u113 Z2744 113),Z6878,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4046,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5312 u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2139,Z6408,Z2139,Z2139⟩,⟨Z3085,(R Z7260 u82 82),Z3085,Z3085⟩⟩,⟨⟨Z406,(R (R Z4432 u36 36) u100 100),Z406,Z406⟩,⟨Z1394,Z5704,Z1394,Z1394⟩,⟨(R u38 Z2362 38),(R Z6564 u118 118),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3239 63),Z7611,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z696 u10 10),Z4680,(R Z696 u10 10),(R Z696 u10 10)⟩,⟨Z1539,(R Z5842 u106 106),Z1539,Z1539⟩,⟨(R u49 Z2547 49),Z6723,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3489,Z7803,Z3489,Z3489⟩⟩,⟨⟨(R Z887 u22 22),Z5143,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1919 u102 102),Z6064,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2847 127),Z6970,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3756⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4170,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1273,(R (R Z5532 u36 36) u100 100),Z1273,Z1273⟩,⟨Z2229,Z6452,Z2229,Z2229⟩,⟨Z3110,(R Z7305 u118 118),Z3110,Z3110⟩⟩,⟨⟨(R u76 (R u74 Z496 74) 76),Z4492,(R u76 (R u74 Z496 74) 76),(R u76 (R u74 Z496 74) 76)⟩,⟨Z1424,(R Z5737 u106 106),Z1424,Z1424⟩,⟨Z2401,Z6616,Z2401,Z2401⟩,⟨(R u127 Z3259 127),Z7651,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4732,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5861,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2622 113),Z6769,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3557,(R Z7851 u118 118),Z3557,Z3557⟩⟩,⟨⟨Z969,(R Z5174 u106 106),Z969,Z969⟩,⟨(R u40 (R u38 Z1937 38) 40),(R Z6174 u82 82),(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨(R u113 Z2940 113),(R Z6999 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z1052 86),(R Z5247 u84 84),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u40 (R u38 Z2032 38) 40),(R Z6222 u82 82),(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨Z2995,(R Z7183 u82 82),Z2995,Z2995⟩⟩,⟨⟨(R u86 Z276 86),(R Z4242 u84 84),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u74 Z1317 74),Z5583,(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2318,Z6504,Z2318,Z2318⟩,⟨(R u127 Z3162 127),Z7350,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u76 (R u74 Z603 74) 76),(R (R Z4560 u36 36) u100 100),(R u76 (R u74 Z603 74) 76),(R u76 (R u74 Z603 74) 76)⟩,⟨Z1496,(R (R Z5777 u36 36) u100 100),Z1496,Z1496⟩,⟨(R u49 Z2510 49),Z6674,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3296 127),Z7700,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4885 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1712,Z5984,Z1712,Z1712⟩,⟨(R (R Z2696 u84 84) u100 100),Z6840,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4004,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1154 u24 24),(R (R (R Z5275 u36 36) u84 84) u100 100),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2104,(R Z6286 u118 118),Z2104,Z2104⟩,⟨(R u63 Z3037 63),(R (R Z7236 u82 82) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4398,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1366,Z5661,Z1366,Z1366⟩,⟨(R u38 Z2350 38),Z6547,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3215,Z7485,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z657 79),Z4646,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1525 u22 22),(R Z5821 u106 106),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2535 113),(R Z6702 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3359,Z7755,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z793 79),Z5104,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1813 u100 100),(R Z6024 u118 118),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u38 Z2767 38),(R Z6906 u82 82),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4132,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1236,(R (R Z5454 u36 36) u100 100),Z1236,Z1236⟩,⟨Z2147,Z6414,Z2147,Z2147⟩,⟨Z3093,(R Z7283 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u1 Z426 1),Z4450,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1399,(R (R Z5711 u36 36) u100 100),Z1399,Z1399⟩,⟨(R u38 Z2366 38),Z6572,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3247 63),(R Z7632 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u74 Z704 74),Z4700,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u86 Z1543 86),(R Z5846 u106 106),(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R u49 Z2551 49),(R Z6751 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3496,(R Z7810 u118 118),Z3496,Z3496⟩⟩,⟨⟨Z922,(R (R Z5149 u36 36) u100 100),Z922,Z922⟩,⟨(R u40 (R u38 Z1925 38) 40),Z6082,(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨Z2855,Z6978,Z2855,Z2855⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4180,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1285,(R (R (R Z5544 u36 36) u100 100) u106 106),Z1285,Z1285⟩,⟨Z2240,Z6464,Z2240,Z2240⟩,⟨Z3115,Z7322,Z3115,Z3115⟩⟩,⟨⟨Z512,Z4502,Z512,Z512⟩,⟨(R u76 Z1432 76),Z5752,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6622 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3264,Z7673,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z732 15),(R Z4780 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1628 u24 24),Z5869,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2633 113),(R Z6777 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3563⟩,⟨⟨Z978,Z5180,Z978,Z978⟩,⟨(R u38 Z1941 38),(R Z6188 u82 82),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u113 Z2952 113),Z7012,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3880,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1059 86),(R (R Z5261 u84 84) u106 106),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u40 Z2039 40),(R Z6232 u82 82),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z3006,(R Z7187 u82 82),Z3006,Z3006⟩⟩,⟨⟨(R u86 Z290 86),Z4340,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u74 Z1326 74),(R (R (R Z5610 u36 36) u100 100) u106 106),(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨Z2329,Z6520,Z2329,Z2329⟩,⟨(R u127 Z3166 127),(R Z7360 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 (R u74 Z607 74) 76),(R (R Z4574 u36 36) u100 100),(R u76 (R u74 Z607 74) 76),(R u76 (R u74 Z607 74) 76)⟩,⟨Z1501,(R (R Z5781 u36 36) u100 100),Z1501,Z1501⟩,⟨(R u49 Z2518 49),Z6680,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3300 127),Z7724,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4891,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),Z5992,(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨Z2700,Z6851,Z2700,Z2700⟩,Z3639⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z4012 u36 36) u100 100),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1174,(R Z5291 u84 84),Z1174,Z1174⟩,⟨Z2121,Z6311,Z2121,Z2121⟩,⟨(R u127 Z3051 127),(R Z7244 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u40 Z366 40),Z4408,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1375,(R (R Z5668 u36 36) u100 100),Z1375,Z1375⟩,⟨Z2354,Z6554,Z2354,Z2354⟩,⟨Z3226,Z7580,Z3226,Z3226⟩⟩,⟨⟨Z669,(R Z4654 u106 106),Z669,Z669⟩,⟨Z1530,Z5827,Z1530,Z1530⟩,⟨(R u113 Z2539 113),Z6708,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3452,(R Z7761 u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5127,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1871,(R Z6036 u82 82),Z1871,Z1871⟩,⟨(R u63 Z2815 63),(R (R Z6915 u82 82) u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4142,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1254,(R (R Z5471 u36 36) u100 100),Z1254,Z1254⟩,⟨(R Z2159 u10 10),Z6430,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3097,(R (R Z7290 u82 82) u118 118),Z3097,Z3097⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4458,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1407,(R (R Z5715 u36 36) u100 100),Z1407,Z1407⟩,⟨Z2378,Z6592,Z2378,Z2378⟩,⟨(R u127 Z3251 127),(R Z7641 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u74 Z710 74),Z4712,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1553,Z5853,Z1553,Z1553⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6759 u82 82),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3517,Z7833,Z3517,Z3517⟩⟩,⟨⟨Z935,(R (R Z5154 u36 36) u100 100),Z935,Z935⟩,⟨(R u38 Z1929 38),Z6090,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u88 Z2892 88),Z6983,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4206 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1289,(R (R Z5548 u36 36) u100 100),Z1289,Z1289⟩,⟨Z2245,Z6476,Z2245,Z2245⟩,⟨Z3120,(R Z7330 u118 118),Z3120,Z3120⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4514 u36 36) u100 100),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1447,(R (R Z5764 u36 36) u100 100),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6628,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3268 63),Z7681,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4839 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u88 Z1643 88),Z5923,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2645,Z6818,Z2645,Z2645⟩,Z3577⟩,⟨⟨Z985,(R (R (R Z5212 u36 36) u84 84) u100 100),Z985,Z985⟩,⟨Z1977,(R Z6195 u82 82),Z1977,Z1977⟩,⟨(R u113 Z2958 113),Z7028,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3861,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1037,(R (R Z5228 u84 84) u106 106),Z1037,Z1037⟩,⟨Z2019,(R Z6204 u82 82),Z2019,Z2019⟩,⟨Z2981,(R Z7036 u118 118),Z2981,Z2981⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4216 u36 36) u84 84) u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1297,Z5561,Z1297,Z1297⟩,⟨Z2274,(R Z6488 u118 118),Z2274,Z2274⟩,⟨(R u63 Z3127 63),Z7339,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4534,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1471,(R (R (R Z5770 u36 36) u100 100) u106 106),Z1471,Z1471⟩,⟨Z2496,Z6663,Z2496,Z2496⟩,⟨(R u63 Z3273 63),Z7686,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4863 u36 36) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5962 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2670 u36 36),(R Z6827 u118 118),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3959,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z5267 u84 84),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u40 Z2050 40),Z6255,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R Z3015 u106 106),(R Z7224 u82 82),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u15 Z320 15),Z4371,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1341,Z5626,Z1341,Z1341⟩,⟨Z2342,Z6534,Z2342,Z2342⟩,⟨Z3195,Z7394,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4586 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1510,(R (R Z5786 u36 36) u100 100),Z1510,Z1510⟩,⟨(R u113 Z2528 113),Z6688,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3324,Z7740,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z768 15),Z4901,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1787 u36 36),Z6006,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2738 113),Z6874,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3649⟩⟩,⟨⟨⟨Z88,Z4034,Z88,Z88⟩,⟨(R u88 Z1218 88),(R Z5299 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2135,Z6402,Z2135,Z2135⟩,⟨(R u127 Z3063 127),(R Z7252 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u88 Z391 88),Z4422,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1390,(R Z5691 u106 106),Z1390,Z1390⟩,⟨(R u38 Z2359 38),Z6560,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3235 63),Z7596,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z693 u10 10),(R Z4668 u106 106),(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1536,(R Z5839 u106 106),Z1536,Z1536⟩,⟨(R u49 Z2544 49),Z6715,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3463,(R Z7768 u118 118),Z3463,Z3463⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5137,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1912,Z6060,Z1912,Z1912⟩,⟨(R u127 Z2840 127),Z6931,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3737⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4162 u106 106),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1262,Z5521,Z1262,Z1262⟩,⟨Z2218,Z6446,Z2218,Z2218⟩,⟨Z3106,Z7297,Z3106,Z3106⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4476 u36 36) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1418 u12 12),Z5731,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R Z2397 u106 106),Z6608,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3256 127),Z7648,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z717,Z4724,Z717,Z717⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5858,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2610 49),Z6766,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3542,(R Z7846 u118 118),Z3542,Z3542⟩⟩,⟨⟨(R Z965 u84 84),Z5170,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u38 Z1934 38),Z6098,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u49 Z2921 49),Z6996,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3868,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1046 u22 22),(R Z5236 u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2027 u104 104),(R Z6216 u82 82),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2989,(R Z7177 u82 82),Z2989,Z2989⟩⟩,⟨⟨Z247,(R Z4234 u84 84),Z247,Z247⟩,⟨Z1306,Z5572,Z1306,Z1306⟩,⟨(R (R Z2289 u100 100) u106 106),Z6495,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R u127 Z3152 127),Z7343,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u76 (R u74 Z595 74) 76),Z4546,(R u76 (R u74 Z595 74) 76),(R u76 (R u74 Z595 74) 76)⟩,⟨Z1492,(R (R Z5774 u36 36) u100 100),Z1492,Z1492⟩,⟨(R Z2504 u104 104),(R Z6668 u118 118),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3293 127),Z7694,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4867 u36 36) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5978,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2684,Z6835,Z2684,Z2684⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3996,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1142,(R (R (R Z5272 u36 36) u84 84) u100 100),Z1142,Z1142⟩,⟨Z2086,Z6272,Z2086,Z2086⟩,⟨(R u63 Z3024 63),(R Z7233 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4384 u36 36) u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1356,(R (R Z5653 u36 36) u100 100),Z1356,Z1356⟩,⟨Z2347,Z6539,Z2347,Z2347⟩,⟨Z3201,Z7441,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z647 79),Z4632,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1519,(R Z5818 u106 106),Z1519,Z1519⟩,⟨(R u113 Z2532 113),(R Z6695 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3351,(R Z7746 u118 118),Z3351,Z3351⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5072 u84 84),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1809,Z6018,Z1809,Z1809⟩,⟨(R u113 Z2745 113),(R Z6881 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3699⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4048,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1228 88),Z5418,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2141,Z6410,Z2141,Z2141⟩,⟨Z3086,(R Z7267 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z420 1),Z4440,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1395,Z5707,Z1395,Z1395⟩,⟨(R u38 Z2363 38),Z6566,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3241 63),Z7626,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z697 u10 10),Z4684,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u86 Z1540 86),(R Z5843 u106 106),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2548 49),Z6728,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3491,Z7804,Z3491,Z3491⟩⟩,⟨⟨Z888,Z5144,Z888,Z888⟩,⟨(R Z1920 u102 102),Z6068,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2849 127),Z6972,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3758⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4174,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1274,(R Z5535 u106 106),Z1274,Z1274⟩,⟨Z2236,Z6454,Z2236,Z2236⟩,⟨Z3111,Z7306,Z3111,Z3111⟩⟩,⟨⟨(R u76 (R u74 Z497 74) 76),Z4496,(R u76 (R u74 Z497 74) 76),(R u76 (R u74 Z497 74) 76)⟩,⟨(R u76 Z1426 76),Z5738,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6618,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3260 127),Z7655,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4758 u36 36) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1606,Z5862,Z1606,Z1606⟩,⟨(R u113 Z2623 113),Z6774,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3559⟩,⟨⟨Z972,(R Z5176 u106 106),Z972,Z972⟩,⟨(R u40 (R u38 Z1938 38) 40),(R Z6182 u82 82),(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,⟨(R u113 Z2943 113),Z7000,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3876,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z1053 86),(R (R (R Z5248 u36 36) u84 84) u100 100),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u40 (R u38 Z2033 38) 40),(R (R Z6226 u82 82) u118 118),(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨Z2998,(R Z7184 u82 82),Z2998,Z2998⟩⟩,⟨⟨(R u86 Z281 86),(R Z4250 u84 84),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1318,(R (R Z5598 u36 36) u100 100),Z1318,Z1318⟩,⟨Z2319,Z6512,Z2319,Z2319⟩,⟨(R u127 Z3163 127),(R Z7351 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 (R u74 Z604 74) 76),(R (R (R Z4564 u36 36) u100 100) u106 106),(R u76 (R u74 Z604 74) 76),(R u76 (R u74 Z604 74) 76)⟩,⟨Z1497,(R (R Z5778 u36 36) u100 100),Z1497,Z1497⟩,⟨(R u49 Z2511 49),Z6675,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3297 127),Z7708,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4886 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1729 38),Z5988,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6843,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4006,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1156 88),(R (R (R Z5276 u36 36) u84 84) u100 100),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2107,(R Z6288 u118 118),Z2107,Z2107⟩,⟨(R u127 Z3045 127),(R Z7237 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4401,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1369,Z5662,Z1369,Z1369⟩,⟨Z2351,Z6548,Z2351,Z2351⟩,⟨Z3222,Z7567,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z658 79),Z4648,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1527,(R Z5822 u106 106),Z1527,Z1527⟩,⟨(R u113 Z2536 113),(R Z6703 u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3378,Z7758,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z5105 u36 36) u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1814 u100 100),Z6026,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2775 u22 22),(R Z6907 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4134,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1238,(R (R (R Z5466 u36 36) u100 100) u106 106),Z1238,Z1238⟩,⟨Z2148,Z6416,Z2148,Z2148⟩,⟨Z3094,(R Z7284 u82 82),Z3094,Z3094⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4452,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1401,(R (R Z5712 u36 36) u100 100),Z1401,Z1401⟩,⟨Z2367,Z6580,Z2367,Z2367⟩,⟨(R u127 Z3248 127),Z7633,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z706,Z4706,Z706,Z706⟩,⟨(R u86 Z1544 86),(R Z5847 u106 106),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u113 Z2569 113),(R Z6752 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3498,Z7811,Z3498,Z3498⟩⟩,⟨⟨Z923,(R (R (R Z5150 u36 36) u100 100) u106 106),Z923,Z923⟩,⟨(R u40 (R u38 Z1926 38) 40),Z6084,(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨Z2859,Z6979,Z2859,Z2859⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4186,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1286,(R (R Z5545 u36 36) u100 100),Z1286,Z1286⟩,⟨Z2241,Z6470,Z2241,Z2241⟩,⟨Z3117,Z7324,Z3117,Z3117⟩⟩,⟨⟨(R u15 Z524 15),Z4510,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u76 Z1436 76),(R (R (R Z5761 u36 36) u100 100) u106 106),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6623 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3265 63),Z7678,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4781 u84 84),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1629,Z5875,Z1629,Z1629⟩,⟨(R u113 Z2634 113),Z6782,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3566⟩,⟨⟨Z979,Z5183,Z979,Z979⟩,⟨(R u38 Z1942 38),(R Z6190 u82 82),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u113 Z2953 113),Z7013,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1063,(R Z5262 u84 84),Z1063,Z1063⟩,⟨(R u40 Z2040 40),Z6244,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3009,(R Z7191 u82 82),Z3009,Z3009⟩⟩,⟨⟨(R Z295 u102 102),(R Z4344 u106 106),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1327,(R (R Z5611 u36 36) u100 100),Z1327,Z1327⟩,⟨Z2330,Z6522,Z2330,Z2330⟩,⟨Z3175,(R Z7375 u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u76 Z609 76),(R (R Z4576 u36 36) u100 100),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1503,(R (R Z5782 u36 36) u100 100),Z1503,Z1503⟩,⟨(R u49 Z2524 49),(R Z6682 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3317,Z7726,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z761 15),Z4892,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),Z5994,(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨(R u49 Z2706 49),Z6858,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4020,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1181,(R (R Z5295 u84 84) u106 106),Z1181,Z1181⟩,⟨(R Z2130 u106 106),Z6312,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3056 127),(R Z7245 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4410,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1376,(R (R Z5669 u36 36) u100 100),Z1376,Z1376⟩,⟨Z2355,Z6555,Z2355,Z2355⟩,⟨(R Z3227 u118 118),Z7583,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z671,(R Z4656 u106 106),Z671,Z671⟩,⟨(R u86 Z1531 86),Z5835,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u113 Z2540 113),(R Z6710 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3454,Z7762,Z3454,Z3454⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5128 u36 36) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1873 38),Z6040,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u63 Z2824 63),Z6920,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4146,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1256,Z5487,Z1256,Z1256⟩,⟨(R Z2162 u10 10),Z6432,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3099,(R Z7291 u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z446 65),Z4462,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1409,(R (R Z5716 u36 36) u100 100),Z1409,Z1409⟩,⟨Z2384,(R Z6594 u118 118),Z2384,Z2384⟩,⟨(R u127 Z3252 127),Z7642,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z712,Z4714,Z712,Z712⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5854,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2594,(R Z6760 u82 82),Z2594,Z2594⟩,⟨Z3521,Z7836,Z3521,Z3521⟩⟩,⟨⟨Z941,(R (R Z5155 u36 36) u100 100),Z941,Z941⟩,⟨(R u38 Z1930 38),Z6092,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u88 Z2903 88),Z6989,(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4208 u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1290,(R (R Z5549 u36 36) u100 100),Z1290,Z1290⟩,⟨Z2248,Z6478,Z2248,Z2248⟩,⟨Z3121,Z7331,Z3121,Z3121⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4516 u36 36) u100 100),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1452,(R (R Z5765 u36 36) u100 100),Z1452,Z1452⟩,⟨(R u40 Z2465 40),Z6654,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨(R u63 Z3269 63),Z7682,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4849 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u88 Z1647 88),Z5931,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2647,Z6819,Z2647,Z2647⟩,Z3585⟩,⟨⟨Z986,(R Z5222 u84 84),Z986,Z986⟩,⟨(R u40 Z1978 40),(R Z6196 u82 82),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2965,(R Z7029 u118 118),Z2965,Z2965⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3863,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1038,(R Z5231 u84 84),Z1038,Z1038⟩,⟨Z2022,(R Z6210 u82 82),Z2022,Z2022⟩,⟨Z2984,(R Z7173 u82 82),Z2984,Z2984⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4226 u84 84) u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1299,Z5565,Z1299,Z1299⟩,⟨(R u76 Z2275 76),Z6490,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u63 Z3128 63),Z7340,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4538,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1479,(R (R (R Z5771 u36 36) u100 100) u106 106),Z1479,Z1479⟩,⟨(R Z2501 u104 104),Z6664,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u63 Z3274 63),(R Z7687 u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4864 u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5964 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2671 u36 36),Z6828,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3978,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R (R Z5269 u36 36) u84 84) u100 100),(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨(R u40 (R Z2055 u36 36) 40),Z6256,(R u40 (R Z2055 u36 36) 40),(R u40 (R Z2055 u36 36) 40)⟩,⟨(R Z3016 u106 106),(R Z7226 u82 82),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u79 Z328 79),Z4376,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1343,Z5631,Z1343,Z1343⟩,⟨Z2343,Z6535,Z2343,Z2343⟩,⟨Z3196,(R Z7395 u118 118),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4588 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1512,(R (R Z5787 u36 36) u100 100),Z1512,Z1512⟩,⟨(R u113 Z2529 113),Z6691,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3325,Z7743,Z3325,Z3325⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5061 u84 84),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1788 u36 36),Z6008,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2739 113),Z6875,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4036,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5301 u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2137,Z6404,Z2137,Z2137⟩,⟨Z3068,(R (R Z7255 u82 82) u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u88 Z393 88),Z4426,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1392,(R Z5692 u106 106),Z1392,Z1392⟩,⟨Z2360,(R Z6562 u118 118),Z2360,Z2360⟩,⟨(R u63 Z3237 63),Z7604,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z694 u10 10),(R Z4672 u106 106),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u86 Z1537 86),(R Z5840 u106 106),(R u86 Z1537 86),(R u86 Z1537 86)⟩,⟨(R u49 Z2545 49),Z6720,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3465,Z7770,Z3465,Z3465⟩⟩,⟨⟨(R Z885 u22 22),(R (R Z5138 u36 36) u100 100),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1913,Z6062,Z1913,Z1913⟩,⟨(R u127 Z2841 127),Z6935,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3739⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4164 u106 106),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1264,(R (R Z5522 u36 36) u100 100),Z1264,Z1264⟩,⟨Z2223,Z6448,Z2223,Z2223⟩,⟨Z3108,Z7299,Z3108,Z3108⟩⟩,⟨⟨(R u76 (R u74 Z486 74) 76),Z4484,(R u76 (R u74 Z486 74) 76),(R u76 (R u74 Z486 74) 76)⟩,⟨Z1421,(R Z5734 u106 106),Z1421,Z1421⟩,⟨(R (R Z2399 u102 102) u106 106),Z6610,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3257 127),Z7649,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z721,Z4726,Z721,Z721⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5859,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2619,Z6767,Z2619,Z2619⟩,⟨Z3543,Z7847,Z3543,Z3543⟩⟩,⟨⟨(R Z966 u84 84),Z5171,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 (R u38 Z1935 38) 40),Z6100,(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨(R u49 Z2927 49),Z6997,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3873,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1048 u22 22),(R (R (R Z5237 u36 36) u84 84) u100 100),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2028 u104 104),(R Z6218 u82 82),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2990,(R Z7178 u82 82),Z2990,Z2990⟩⟩,⟨⟨(R u38 Z262 38),(R Z4238 u84 84),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R Z1311 u10 10),Z5576,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2295,Z6496,Z2295,Z2295⟩,⟨(R u127 Z3153 127),Z7345,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u76 Z600 76),Z4550,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1494,(R (R Z5775 u36 36) u100 100),Z1494,Z1494⟩,⟨(R Z2505 u104 104),Z6670,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3294 127),(R Z7695 u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4883 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5980,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2694 u100 100),Z6836,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3998,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1150 u24 24),(R (R (R Z5273 u36 36) u84 84) u100 100),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2089,Z6276,Z2089,Z2089⟩,⟨(R u63 Z3025 63),(R Z7234 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4390,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1363,(R Z5656 u106 106),Z1363,Z1363⟩,⟨Z2348,Z6540,Z2348,Z2348⟩,⟨Z3209,Z7448,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z648 79),Z4636,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1521 u22 22),(R Z5819 u106 106),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u113 Z2533 113),(R Z6696 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3352,Z7747,Z3352,Z3352⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5102,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1810,(R Z6022 u118 118),Z1810,Z1810⟩,⟨(R Z2750 u118 118),(R Z6901 u82 82),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4122 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5419,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2142,Z6411,Z2142,Z2142⟩,⟨Z3087,(R (R Z7270 u82 82) u118 118),Z3087,Z3087⟩⟩,⟨⟨(R u1 Z421 1),(R Z4444 u106 106),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1396,(R (R Z5709 u36 36) u100 100),Z1396,Z1396⟩,⟨Z2364,Z6567,Z2364,Z2364⟩,⟨(R u63 Z3242 63),Z7629,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u74 Z702 74),Z4690,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u86 Z1541 86),(R Z5844 u106 106),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2549 49),(R Z6729 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3493,Z7807,Z3493,Z3493⟩⟩,⟨⟨(R Z889 u22 22),Z5146,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R Z1922 u102 102),Z6078,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2850 127),Z6974,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3759⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4176,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1282,Z5541,Z1282,Z1282⟩,⟨Z2237,Z6456,Z2237,Z2237⟩,⟨Z3112,Z7320,Z3112,Z3112⟩⟩,⟨⟨(R u76 (R u74 Z499 74) 76),Z4498,(R u76 (R u74 Z499 74) 76),(R u76 (R u74 Z499 74) 76)⟩,⟨Z1427,Z5740,Z1427,Z1427⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6619,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3261 127),Z7662,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z4774 u36 36) u84 84) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1619,Z5863,Z1619,Z1619⟩,⟨(R u113 Z2624 113),Z6775,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3560⟩,⟨⟨Z973,(R Z5177 u106 106),Z973,Z973⟩,⟨(R u40 (R u38 Z1939 38) 40),(R Z6184 u82 82),(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨(R u113 Z2946 113),Z7010,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3878,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u86 Z1057 86),(R Z5257 u84 84),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u40 (R u38 Z2034 38) 40),(R (R Z6227 u82 82) u118 118),(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨Z3002,(R Z7185 u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u86 Z285 86),(R (R Z4330 u36 36) u100 100),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u74 Z1320 74),Z5606,(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨Z2326,Z6514,Z2326,Z2326⟩,⟨(R u127 Z3164 127),Z7354,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 (R u74 Z605 74) 76),(R (R Z4568 u36 36) u100 100),(R u76 (R u74 Z605 74) 76),(R u76 (R u74 Z605 74) 76)⟩,⟨Z1499,(R (R Z5779 u36 36) u100 100),Z1499,Z1499⟩,⟨(R u49 Z2514 49),Z6678,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3298 127),(R Z7710 u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4887 u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u38 Z1730 38),Z5990,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6844,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4008,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1158 88),(R Z5288 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2108,Z6292,Z2108,Z2108⟩,⟨(R u127 Z3049 127),(R Z7240 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z349,Z4404,Z349,Z349⟩,⟨Z1370,(R (R Z5664 u36 36) u100 100),Z1370,Z1370⟩,⟨Z2352,Z6551,Z2352,Z2352⟩,⟨(R Z3224 u118 118),Z7573,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4649 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u86 Z1528 86),Z5824,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2537 113),(R Z6704 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3397,Z7759,Z3397,Z3397⟩⟩,⟨⟨Z811,Z5114,Z811,Z811⟩,⟨(R Z1815 u100 100),Z6028,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2806,(R Z6909 u82 82),Z2806,Z2806⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4138,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1247,(R (R Z5469 u36 36) u100 100),Z1247,Z1247⟩,⟨Z2150,Z6420,Z2150,Z2150⟩,⟨Z3095,(R Z7286 u82 82),Z3095,Z3095⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4454,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1403,(R (R Z5713 u36 36) u100 100),Z1403,Z1403⟩,⟨(R u38 Z2368 38),Z6584,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3249 127),Z7638,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u74 Z708 74),Z4708,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u86 Z1546 86),(R Z5848 u106 106),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2570 113),(R Z6753 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3506,Z7814,Z3506,Z3506⟩⟩,⟨⟨Z924,(R (R Z5151 u36 36) u100 100),Z924,Z924⟩,⟨(R u40 (R u38 Z1927 38) 40),Z6087,(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨(R u40 Z2871 40),(R Z6980 u118 118),(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4188,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1287,(R (R Z5546 u36 36) u100 100),Z1287,Z1287⟩,⟨Z2242,Z6472,Z2242,Z2242⟩,⟨Z3118,Z7328,Z3118,Z3118⟩⟩,⟨⟨(R u15 Z531 15),Z4511,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u76 Z1439 76),(R (R Z5762 u36 36) u100 100),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6624 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3266 63),Z7679,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4816 u36 36) u100 100),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1630 u24 24),(R Z5886 u82 82),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2635 113),Z6813,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3572⟩,⟨⟨Z980,Z5189,Z980,Z980⟩,⟨(R u38 Z1943 38),(R Z6192 u82 82),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2955 113),(R Z7014 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3882,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1075,(R Z5263 u84 84),Z1075,Z1075⟩,⟨(R u40 (R u38 Z2044 38) 40),Z6248,(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨(R Z3012 u106 106),(R Z7215 u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z308 15),Z4356,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u74 Z1330 74),(R (R Z5613 u36 36) u100 100),(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨Z2331,(R Z6528 u118 118),Z2331,Z2331⟩,⟨Z3177,Z7389,Z3177,Z3177⟩⟩,⟨⟨(R u76 Z616 76),(R (R Z4578 u36 36) u100 100),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1504,(R (R Z5783 u36 36) u100 100),Z1504,Z1504⟩,⟨(R u113 Z2525 113),(R Z6683 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3318,Z7729,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z762 15),Z4893,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5996,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2707 49),(R Z6861 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4024 u106 106),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5296 u84 84) u106 106),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R Z2131 u106 106),Z6320,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3057 127),(R (R Z7246 u82 82) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4418,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1382,(R (R Z5670 u36 36) u100 100),Z1382,Z1382⟩,⟨(R u38 Z2356 38),Z6556,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R Z3228 u118 118),Z7587,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z679,(R Z4658 u106 106),Z679,Z679⟩,⟨Z1533,Z5836,Z1533,Z1533⟩,⟨Z2541,(R Z6711 u118 118),Z2541,Z2541⟩,⟨Z3456,(R Z7764 u118 118),Z3456,Z3456⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5131 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1874 38),Z6052,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u63 Z2826 63),Z6921,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3729⟩⟩,⟨⟨⟨Z139,(R (R Z4150 u36 36) u100 100),Z139,Z139⟩,⟨Z1257,Z5509,Z1257,Z1257⟩,⟨Z2191,Z6436,Z2191,Z2191⟩,⟨Z3100,(R (R Z7292 u82 82) u118 118),Z3100,Z3100⟩⟩,⟨⟨(R u65 Z447 65),Z4466,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1412,(R Z5725 u106 106),Z1412,Z1412⟩,⟨Z2390,(R Z6595 u118 118),Z2390,Z2390⟩,⟨(R u127 Z3253 127),Z7644,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u74 Z714 74),Z4716,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5855,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2597 49),(R Z6761 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3536,(R Z7838 u118 118),Z3536,Z3536⟩⟩,⟨⟨Z960,(R (R Z5156 u36 36) u100 100),Z960,Z960⟩,⟨(R u38 Z1931 38),(R Z6094 u118 118),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6990 u118 118),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4210 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1292,(R (R Z5550 u36 36) u100 100),Z1292,Z1292⟩,⟨Z2254,Z6480,Z2254,Z2254⟩,⟨Z3122,Z7332,Z3122,Z3122⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4524,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1464,(R (R Z5766 u36 36) u100 100),Z1464,Z1464⟩,⟨Z2477,Z6655,Z2477,Z2477⟩,⟨(R u63 Z3270 63),(R Z7683 u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4860 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1655,Z5943,Z1655,Z1655⟩,⟨Z2665,Z6824,Z2665,Z2665⟩,Z3589⟩,⟨⟨Z990,(R Z5223 u84 84),Z990,Z990⟩,⟨(R u40 Z1983 40),(R Z6198 u82 82),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2968,Z7030,Z2968,Z2968⟩,Z3858⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23874 ok23874)
