import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s28372 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 89620398571544) (lf 57349) (lf 57349)) (node (lf 1035927981531652258) (lf 819738698689347608) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 135804116164807) (lf 9150485879449511854132) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056315) (lf 8707529810309797806088) (lf 2056315) (lf 2056315))) (node (node (lf 900803497552822404) (lf 109964249595948) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 134702322573461) (lf 1135030261601239064) (lf 134702322573461) (lf 134702322573461)) (node (lf 1990885) (lf 1135039055815114828) (lf 1990885) (lf 1990885)) (node (lf 3293449) (lf 990868890009927692) (lf 3293449) (lf 3293449))) (node (node (lf 12013723795) (lf 927851487487967304) (lf 12013723795) (lf 12013723795)) (node (lf 15369576645) (lf 9150666010240467468316) (lf 15369576645) (lf 15369576645)) (node (lf 7315742763) (lf 882786897200971796) (lf 7315742763) (lf 7315742763)) (node (lf 3350935) (lf 107763548586026) (lf 3350935) (lf 3350935))) (node (node (lf 10537361555) (lf 98959536488464) (lf 10537361555) (lf 10537361555)) (node (lf 59929625469003) (lf 123156979630124) (lf 59929625469003) (lf 59929625469003)) (node (lf 7852679251) (lf 134155384815672) (lf 7852679251) (lf 7852679251)) (node (lf 3441009) (lf 909824986230226994) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1204363) (lf 123158389784600) (lf 1204363) (lf 1204363)) (node (lf 102816082649227) (lf 123155503218712) (lf 102816082649227) (lf 102816082649227)) (node (lf 1794139) (lf 9150566944242804670516) (lf 1794139) (lf 1794139)) (node (lf 70926889558125) (lf 891787497708126216) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 11476787339) (lf 138551552344108) (lf 11476787339) (lf 11476787339)) (node (lf 31339772813353) (lf 810733698323677212) (lf 31339772813353) (lf 31339772813353)) (node (lf 7047258181) (lf 1117015867520909402) (lf 7047258181) (lf 7047258181)) (node (lf 3326229) (lf 8707754992490189996044) (lf 3326229) (lf 3326229))) (node (node (lf 86321931657349) (lf 138551552344140) (lf 86321931657349) (lf 86321931657349)) (node (lf 8486466157489772093634) (lf 95662612267048) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 62129722466349) (lf 14966669354) (lf 62129722466349) (lf 62129722466349)) (node (lf 3244363) (lf 129754318340146) (lf 3244363) (lf 3244363))) (node (node (lf 10478164980977407000588) (lf 136347495268368) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8781650092016033906830) (lf 123157785034796) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724936103172250681396) (lf 1004413780866187334) (lf 13724936103172250681396) (lf 13724936103172250681396)) (node (lf 3375485) (lf 1062957271447273528) (lf 3375485) (lf 3375485)))) (node (node (node (lf 10000375941) (lf 89620667269148) (lf 10000375941) (lf 10000375941)) (node (lf 11745452175) (lf 8855256894083166552088) (lf 11745452175) (lf 11745452175)) (node (lf 68725718605901) (lf 963880277192048712) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980484317) (lf 81373255860236) (lf 16980484317) (lf 16980484317))) (node (node (lf 10470137994) (lf 1135002774548742190) (lf 10470137994) (lf 10470137994)) (node (lf 16845856947) (lf 8043591149838238384156) (lf 16845856947) (lf 16845856947)) (node (lf 16577798375) (lf 1004413776705437704) (lf 16577798375) (lf 16577798375)) (node (lf 3522847) (lf 91269397528596) (lf 3522847) (lf 3522847))) (node (node (lf 14429659287) (lf 1080983768276009050) (lf 14429659287) (lf 14429659287)) (node (lf 12101532535098123534344) (lf 1116992771199516712) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7584210991) (lf 14967079004) (lf 7584210991) (lf 7584210991)) (node (lf 3342675) (lf 127556503011396) (lf 3342675) (lf 3342675))) (node (node (lf 221207) (lf 963880277192015888) (lf 221207) (lf 221207)) (node (lf 12470512453668770955282) (lf 136347495530540) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 9298276040563618513076) (lf 1062960569982378058) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 89620666875920) (lf 909834882774548548) (lf 89620666875920) (lf 89620666875920)))) (node (node (node (lf 11208417415) (lf 109964249595944) (lf 11208417415) (lf 11208417415)) (node (lf 102816619585683) (lf 1080947480969445400) (lf 102816619585683) (lf 102816619585683)) (node (lf 1135030266232520860) (lf 963883575726948428) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1958111) (lf 127552744914956) (lf 1958111) (lf 1958111))) (node (node (lf 927837190347636870) (lf 963877534855512118) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 516143) (lf 927827290380402716) (lf 516143) (lf 516143)) (node (lf 108807456308923179341512744) (lf 1004410478438940684) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3162419) (lf 1062930883168108564) (lf 3162419) (lf 3162419))) (node (node (lf 48932092846089) (lf 83567984181264) (lf 48932092846089) (lf 48932092846089)) (node (lf 99740291233317385855918146) (lf 138546787221544) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13577380161132323242088) (lf 93464864423978) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3293533) (lf 15570108504) (lf 3293533) (lf 3293533))) (node (node (lf 1335331) (lf 123159932780560) (lf 1335331) (lf 1335331)) (node (lf 16443285653) (lf 1117024657037197356) (lf 16443285653) (lf 16443285653)) (node (lf 66528440393833) (lf 129757338239064) (lf 66528440393833) (lf 66528440393833)) (node (lf 113260637044752) (lf 1062960569982320714) (lf 113260637044752) (lf 113260637044752))))) (node (node (node (node (lf 155659) (lf 810737553325326360) (lf 155659) (lf 155659)) (node (lf 31338833174537) (lf 963853888912687128) (lf 31338833174537) (lf 31338833174537)) (node (lf 999917328870719638) (lf 123157382529076) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980599027) (lf 9127264264) (lf 16980599027) (lf 16980599027))) (node (node (lf 109961364447364) (lf 113262784528428) (lf 109961364447364) (lf 109961364447364)) (node (lf 31339772796967) (lf 85764860084252) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990887) (lf 1008926177123582030) (lf 1990887) (lf 1990887)) (node (lf 3326221) (lf 7305793435686459179020) (lf 3326221) (lf 3326221))) (node (node (lf 14161436819) (lf 1080973874818842696) (lf 14161436819) (lf 14161436819)) (node (lf 1630279) (lf 100059182366760) (lf 1630279) (lf 1630279)) (node (lf 15906726091) (lf 1004413777510744084) (lf 15906726091) (lf 15906726091)) (node (lf 3227973) (lf 120957688315946) (lf 3227973) (lf 3227973))) (node (node (lf 14698111123) (lf 113254932480016) (lf 14698111123) (lf 14698111123)) (node (lf 51132458639373) (lf 927840484519739436) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577896691) (lf 1004413780731969604) (lf 16577896691) (lf 16577896691)) (node (lf 3539313) (lf 7453367409167124955186) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1597587) (lf 89620666974236) (lf 1597587) (lf 1597587)) (node (lf 837765199679471754) (lf 6715425574329711493144) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 104576584825608357357895706) (lf 9150666023434607001652) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14020102025499227619420) (lf 1062924286098341896) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 13624500363) (lf 878301994572759086) (lf 13624500363) (lf 13624500363)) (node (lf 66524279136297) (lf 85767007600668) (lf 66524279136297) (lf 66524279136297)) (node (lf 15906709733) (lf 1135043460572610680) (lf 15906709733) (lf 15906709733)) (node (lf 3522841) (lf 8707773006888699510796) (lf 3522841) (lf 3522841))) (node (node (lf 12147957909) (lf 1080977171206242382) (lf 12147957909) (lf 12147957909)) (node (lf 8486466157489704943750) (lf 900818886352863272) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104396091627) (lf 1826872) (lf 139104396091627) (lf 139104396091627)) (node (lf 3490125) (lf 13556596792) (lf 3490125) (lf 3490125))) (node (node (lf 121506572230805) (lf 98961147199504) (lf 121506572230805) (lf 121506572230805)) (node (lf 16175079625) (lf 927851479636181036) (lf 16175079625) (lf 16175079625)) (node (lf 139104933028083) (lf 990900776048754758) (lf 139104933028083) (lf 139104933028083)) (node (lf 3506557) (lf 1044946171204288568) (lf 3506557) (lf 3506557)))) (node (node (node (lf 2617319431) (lf 981891931620196380) (lf 2617319431) (lf 2617319431)) (node (lf 96218744414351) (lf 1008908581313396760) (lf 96218744414351) (lf 96218744414351)) (node (lf 1567320846287716428) (lf 1117002666804346952) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 1056863) (lf 666609716570521612) (lf 1056863) (lf 1056863))) (node (node (lf 1140973579) (lf 927848737702264884) (lf 1140973579) (lf 1140973579)) (node (lf 1126002723126591642) (lf 9297969746852769595420) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16040911015) (lf 122604674023432) (lf 16040911015) (lf 16040911015)) (node (lf 3309863) (lf 107762072190996) (lf 3309863) (lf 3309863))) (node (node (lf 14429642887) (lf 131956429316208) (lf 14429642887) (lf 14429642887)) (node (lf 15638012103) (lf 109956263641128) (lf 15638012103) (lf 15638012103)) (node (lf 16175194343) (lf 15839518828) (lf 16175194343) (lf 16175194343)) (node (lf 3178841) (lf 115462009143366) (lf 3178841) (lf 3178841))) (node (node (lf 778255) (lf 1117002666804314128) (lf 778255) (lf 778255)) (node (lf 16309248211) (lf 1080977167783411756) (lf 16309248211) (lf 16309248211)) (node (lf 7986667575) (lf 122609640079442) (lf 7986667575) (lf 7986667575)) (node (lf 13086588944) (lf 8707809066472044118084) (lf 13086588944) (lf 13086588944)))) (node (node (node (lf 13745036271623) (lf 117660831105064) (lf 13745036271623) (lf 13745036271623)) (node (lf 8929061900174174208146) (lf 1008919576429838360) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1843423) (lf 981902372551442508) (lf 1843423) (lf 1843423)) (node (lf 8658034801) (lf 8707610877302113878028) (lf 8658034801) (lf 8658034801))) (node (node (lf 1224996691971784716) (lf 1080971125167358006) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 614467) (lf 1080949679992700956) (lf 614467) (lf 614467)) (node (lf 136905372803301) (lf 1004413776973873164) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391797) (lf 1062930883168370708) (lf 3391797) (lf 3391797))) (node (node (lf 84122774184073) (lf 1080947480969019408) (lf 84122774184073) (lf 84122774184073)) (node (lf 99740291233317385788735498) (lf 1117010363385823272) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1657395039200706664) (lf 1004410480989077554) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3195235) (lf 129757136912476) (lf 3195235) (lf 3195235))) (node (node (lf 1368227) (lf 702645107438092312) (lf 1368227) (lf 1368227)) (node (lf 134154513055892) (lf 1135030263077634094) (lf 134154513055892) (lf 134154513055892)) (node (lf 66528306077753) (lf 1062972122370768988) (lf 66528306077753) (lf 66528306077753)) (node (lf 119859854393360) (lf 1099008059235991640) (lf 119859854393360) (lf 119859854393360))))) (node (node (node (node (lf 1138821) (lf 837759151089598488) (lf 1138821) (lf 1138821)) (node (lf 10920940896786378440712) (lf 1116976278524985368) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 66526426882121) (lf 8043708256622689763380) (lf 66526426882121) (lf 66526426882121)) (node (lf 16846315739) (lf 127552476479496) (lf 16846315739) (lf 16846315739))) (node (node (lf 5033271307) (lf 119859854393388) (lf 5033271307) (lf 5033271307)) (node (lf 135801968418983) (lf 85767007567900) (lf 135801968418983) (lf 135801968418983)) (node (lf 1925315) (lf 1135030265225117774) (lf 1925315) (lf 1925315)) (node (lf 3457297) (lf 8117450174931155845132) (lf 3457297) (lf 3457297))) (node (node (lf 29139004465157) (lf 117660831105100) (lf 29139004465157) (lf 29139004465157)) (node (lf 98530627489893313900199942) (lf 113254932512808) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16846250187) (lf 990873288258060308) (lf 16846250187) (lf 16846250187)) (node (lf 3162439) (lf 11945836594) (lf 3162439) (lf 3162439))) (node (node (lf 8043618171440365453450) (lf 136347495235600) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1695823) (lf 1116991671687872556) (lf 1695823) (lf 1695823)) (node (lf 16577880275) (lf 122608700555332) (lf 16577880275) (lf 16577880275)) (node (lf 3309941) (lf 9002902918560800620594) (lf 3309941) (lf 3309941)))) (node (node (node (lf 1409359877) (lf 878297595318222876) (lf 1409359877) (lf 1409359877)) (node (lf 59926403964941) (lf 8043591147639215128600) (lf 59926403964941) (lf 59926403964941)) (node (lf 120410684874907) (lf 1116992771199696950) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067245805) (lf 891787498916200456) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 42333143965709) (lf 107214061273134) (lf 42333143965709) (lf 42333143965709)) (node (lf 66524279119897) (lf 123155771654172) (lf 66524279119897) (lf 66524279119897)) (node (lf 15906676933) (lf 666607518017028104) (lf 15906676933) (lf 15906676933)) (node (lf 3440925) (lf 1044912086343942156) (lf 3440925) (lf 3440925))) (node (node (lf 6641530511650192507012) (lf 981902379597906006) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 40136939708425) (lf 1080962874132037672) (lf 40136939708425) (lf 40136939708425)) (node (lf 131957302051044) (lf 14966898758) (lf 131957302051044) (lf 131957302051044)) (node (lf 3457359) (lf 15570108472) (lf 3457359) (lf 3457359))) (node (node (lf 10537312397) (lf 1116991671687872528) (lf 10537312397) (lf 10537312397)) (node (lf 16107962574) (lf 1080973869248479276) (lf 16107962574) (lf 16107962574)) (node (lf 139104933028069) (lf 1099000917913403462) (lf 139104933028069) (lf 139104933028069)) (node (lf 3408255) (lf 129749620555832) (lf 3408255) (lf 3408255)))) (node (node (node (lf 4765048839) (lf 1080971123422527516) (lf 4765048839) (lf 4765048839)) (node (lf 1466419) (lf 1008916277894905880) (lf 1466419) (lf 1466419)) (node (lf 123709890977949) (lf 8043744296414825070664) (lf 123709890977949) (lf 123709890977949)) (node (lf 1007679) (lf 97865930522636) (lf 1007679) (lf 1007679))) (node (node (lf 3154239495) (lf 123157383241780) (lf 3154239495) (lf 3154239495)) (node (lf 16980074677) (lf 837755297698627612) (lf 16980074677) (lf 16980074677)) (node (lf 9076870068535266164902) (lf 1062924286098661384) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391789) (lf 120956211920916) (lf 3391789) (lf 3391789))) (node (node (lf 48929945346069) (lf 138553499082876) (lf 48929945346069) (lf 48929945346069)) (node (lf 13490495625) (lf 1117002666804314152) (lf 13490495625) (lf 13490495625)) (node (lf 16040943791) (lf 945847187588923430) (lf 16040943791) (lf 16040943791)) (node (lf 3391835) (lf 134153707094086) (lf 3391835) (lf 3391835))) (node (node (lf 1826971) (lf 15033008144) (lf 1826971) (lf 1826971)) (node (lf 16443482323) (lf 123159664312364) (lf 16443482323) (lf 16443482323)) (node (lf 16712130743) (lf 1062964968028889170) (lf 16712130743) (lf 16712130743)) (node (lf 107214463729680) (lf 8707854102468317904964) (lf 107214463729680) (lf 107214463729680)))) (node (node (node (lf 40134926016521) (lf 138549404860456) (lf 40134926016521) (lf 40134926016521)) (node (lf 64325255864371) (lf 1008923974476415000) (lf 64325255864371) (lf 64325255864371)) (node (lf 15101313244) (lf 123159932780620) (lf 15101313244) (lf 15101313244)) (node (lf 3227907) (lf 7748434228663000907788) (lf 3227907) (lf 3227907))) (node (node (lf 1812111379) (lf 1135014320695902262) (lf 1812111379) (lf 1812111379)) (node (lf 1663171) (lf 1008919576698273820) (lf 1663171) (lf 1663171)) (node (lf 1117024664621465828) (lf 1004423672578670604) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3424567) (lf 107763280150566) (lf 3424567) (lf 3424567))) (node (node (lf 10268868744) (lf 85764859985936) (lf 10268868744) (lf 10268868744)) (node (lf 1053962173398212802) (lf 131956428636200) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194345) (lf 107758515421240) (lf 16175194345) (lf 16175194345)) (node (lf 3260777) (lf 134156257230956) (lf 3260777) (lf 3260777))) (node (node (lf 30239724216359) (lf 7895909108658213191704) (lf 30239724216359) (lf 30239724216359)) (node (lf 48934106587207) (lf 1008906384169156660) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445950812216) (lf 630578718380752904) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 15033982992)))) (node (node (node (node (lf 1138823) (lf 963859940656201752) (lf 1138823) (lf 1138823)) (node (lf 32438747488267) (lf 837753097467297816) (lf 32438747488267) (lf 32438747488267)) (node (lf 1549304248486510664) (lf 8043744285419708792884) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 16846119099) (lf 747672310840082440) (lf 16846119099) (lf 16846119099))) (node (node (lf 9597722763) (lf 131954482479148) (lf 9597722763) (lf 9597722763)) (node (lf 135252212596902) (lf 1080949679992406044) (lf 135252212596902) (lf 135252212596902)) (node (lf 8929278100447367282850) (lf 1080987070233444438) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195157) (lf 7453376395475658784780) (lf 3195157) (lf 3195157))) (node (node (lf 10182836931263069331460) (lf 131954482479180) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 118211393167559) (lf 131948911886376) (lf 118211393167559) (lf 118211393167559)) (node (lf 1941613) (lf 1062972117538930708) (lf 1941613) (lf 1941613)) (node (lf 3293511) (lf 115460666966066) (lf 3293511) (lf 3293511))) (node (node (lf 51129237020685) (lf 5100634128) (lf 51129237020685) (lf 51129237020685)) (node (lf 16040714443) (lf 123157516566572) (lf 16040714443) (lf 16040714443)) (node (lf 16309182643) (lf 1062957271447494724) (lf 16309182643) (lf 16309182643)) (node (lf 3449251) (lf 909834881834975288) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630683653) (lf 878301993364799516) (lf 4630683653) (lf 4630683653)) (node (lf 1433647) (lf 7379517368183718068248) (lf 1433647) (lf 1433647)) (node (lf 9224371956933029675162) (lf 1008916280176607290) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599005) (lf 1098953083654438920) (lf 16980599005) (lf 16980599005))) (node (node (lf 81000834017453136196747268) (lf 981891932828155950) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11585104751532957909018) (lf 783712102170083356) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7047274567) (lf 122604673761288) (lf 7047274567) (lf 7047274567)) (node (lf 3359007) (lf 9003001976861882023948) (lf 3359007) (lf 3359007))) (node (node (lf 5838921751) (lf 1117010368419266646) (lf 5838921751) (lf 5838921751)) (node (lf 57730333745221) (lf 100060658843688) (lf 57730333745221) (lf 57730333745221)) (node (lf 1957999) (lf 14966997074) (lf 1957999) (lf 1957999)) (node (lf 3195219) (lf 111063828348996) (lf 3195219) (lf 3195219))) (node (node (lf 990878240020267148) (lf 1116992771199516688) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 50033618214931) (lf 117653516156972) (lf 50033618214931) (lf 50033618214931)) (node (lf 136905641205941) (lf 122609103208522) (lf 136905641205941) (lf 136905641205941)) (node (lf 107214463729699) (lf 7453376426261984362564) (lf 107214463729699) (lf 107214463729699)))) (node (node (node (lf 11208302727) (lf 95668450738216) (lf 11208302727) (lf 11208302727)) (node (lf 92487031301390908245950482) (lf 927825091357147160) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16980386013) (lf 1080987069293920328) (lf 16980386013) (lf 16980386013)) (node (lf 2056431) (lf 111060070252556) (lf 2056431) (lf 2056431))) (node (node (lf 13892706443) (lf 1135014320561684532) (lf 13892706443) (lf 13892706443)) (node (lf 2072733) (lf 8043681221830785957916) (lf 2072733) (lf 2072733)) (node (lf 66528037642281) (lf 765688908842614796) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408175) (lf 765693304271880212) (lf 3408175) (lf 3408175))) (node (node (lf 48929945329673) (lf 83565568262160) (lf 48929945329673) (lf 48929945329673)) (node (lf 1663051) (lf 119852807847976) (lf 1663051) (lf 1663051)) (node (lf 8855513644349823500462) (lf 1099000915765919782) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3539291) (lf 129755928952906) (lf 3539291) (lf 3539291))) (node (node (lf 122056126677134) (lf 963883575726948368) (lf 122056126677134) (lf 122056126677134)) (node (lf 16443400341) (lf 1080983764853276716) (lf 16443400341) (lf 16443400341)) (node (lf 16577781943) (lf 122610311200856) (lf 16577781943) (lf 16577781943)) (node (lf 109962102112272) (lf 1044943972181147718) (lf 109962102112272) (lf 109962102112272)))) (node (node (node (lf 79791760605869319544422404) (lf 107214463729708) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1387172460663054386) (lf 8855419023669752184856) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 942187) (lf 131956428636236) (lf 942187) (lf 942187)) (node (lf 3490055) (lf 891789696731381772) (lf 3490055) (lf 3490055))) (node (node (lf 10134659219) (lf 1080971125435793466) (lf 10134659219) (lf 10134659219)) (node (lf 11953832472922519257092) (lf 1008926173768138780) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1117024664621449416) (lf 9932890132) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3440955) (lf 129753513033766) (lf 3440955) (lf 3440955))) (node (node (lf 3959644179) (lf 927827290380009488) (lf 3959644179) (lf 3959644179)) (node (lf 8634058124478159274122) (lf 1135039055815114792) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974509) (lf 122609103093816) (lf 1974509) (lf 1974509)) (node (lf 3309933) (lf 1044926379995103270) (lf 3309933) (lf 3309933))) (node (node (lf 88859811120682653817520134) (lf 9150287705672744402968) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 65426915254295) (lf 7896107282434980642868) (lf 65426915254295) (lf 65426915254295)) (node (lf 136905708437736) (lf 8559919828922833928200) (lf 136905708437736) (lf 136905708437736)) (lf 138549404860432))))) (node (node (node (node (node (lf 90117) (lf 107212584615960) (lf 90117) (lf 90117)) (node (lf 1035923583015338118) (lf 837753097467265048) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 135804116164759) (lf 9298059832039456702516) (lf 135804116164759) (lf 135804116164759)) (node (lf 8389615707) (lf 91268592222216) (lf 8389615707) (lf 8389615707))) (node (node (lf 109960357789828) (lf 10939367468) (lf 109960357789828) (lf 109960357789828)) (node (lf 16443154581) (lf 9150666008041444212760) (lf 16443154581) (lf 16443154581)) (node (lf 1876163) (lf 1135043453861691468) (lf 1876163) (lf 1876163)) (node (lf 3326217) (lf 1044912086343680012) (lf 3326217) (lf 3326217))) (node (node (lf 14161207443) (lf 981894683016511560) (lf 14161207443) (lf 14161207443)) (node (lf 13490495621) (lf 9298275991627431346204) (lf 13490495621) (lf 13490495621)) (node (lf 7181262891) (lf 891794096455729172) (lf 7181262891) (lf 7181262891)) (node (lf 3547567) (lf 108863060230186) (lf 3547567) (lf 3547567))) (node (node (lf 10537361547) (lf 100059182333968) (lf 10537361547) (lf 10537361547)) (node (lf 51132458688525) (lf 819754091852234796) (lf 51132458688525) (lf 51132458688525)) (node (lf 7852679219) (lf 891820484734795844) (lf 7852679219) (lf 7852679219)) (node (lf 3457393) (lf 1062947375842525234) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1335435) (lf 1080971123154092056) (lf 1335435) (lf 1335435)) (node (lf 129205167055019) (lf 1080947480969183256) (lf 129205167055019) (lf 129205167055019)) (node (lf 51133398278219) (lf 1080987067951743028) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329366109) (lf 74772696727560) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 13624270987) (lf 810743601377476654) (lf 13624270987) (lf 13624270987)) (node (lf 31339772813337) (lf 819740897712635932) (lf 31339772813337) (lf 31339772813337)) (node (lf 7852630117) (lf 1135030266030424154) (lf 7852630117) (lf 7852630117)) (node (lf 3375385) (lf 7748542315054057996300) (lf 3375385) (lf 3375385))) (node (node (lf 10537345173) (lf 963883583041880142) (lf 10537345173) (lf 10537345173)) (node (lf 7896134315035445444742) (lf 123156979630120) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 68726792233005) (lf 14966734898) (lf 68726792233005) (lf 68726792233005)) (node (lf 3260747) (lf 134152364916786) (lf 3260747) (lf 3260747))) (node (node (lf 10478164982626875768844) (lf 138546786959376) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 15101190345) (lf 1080966172666970156) (lf 15101190345) (lf 15101190345)) (node (lf 13724918087124272316468) (lf 945864779774967878) (lf 13724918087124272316468) (lf 13724918087124272316468)) (node (lf 3391869) (lf 1044943972181000248) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13221601413) (lf 107212853313564) (lf 13221601413) (lf 13221601413)) (node (lf 16040452267) (lf 9150404799263056248856) (lf 16040452267) (lf 16040452267)) (node (lf 51133398229021) (lf 981894675969966152) (lf 51133398229021) (lf 51133398229021)) (node (lf 1139548161054703836) (lf 666609714423037964) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 85771370446980) (lf 819754099167117364) (lf 85771370446980) (lf 85771370446980)) (node (lf 12550758555) (lf 1008905283046899740) (lf 12550758555) (lf 12550758555)) (node (lf 15638257863) (lf 945830694914506760) (lf 15638257863) (lf 15638257863)) (node (lf 3162407) (lf 93468420816916) (lf 3162407) (lf 3162407))) (node (node (lf 12282159251) (lf 1080983770423492698) (lf 12282159251) (lf 12282159251)) (node (lf 13490512069) (lf 1135007169977434152) (lf 13490512069) (lf 13490512069)) (node (lf 7449960527) (lf 15570108511) (lf 7449960527) (lf 7449960527)) (node (lf 3359063) (lf 129755526299716) (lf 3359063) (lf 3359063))) (node (node (lf 221199) (lf 981894675969933328) (lf 221199) (lf 221199)) (node (lf 14698602707) (lf 138546787221548) (lf 14698602707) (lf 14698602707)) (node (lf 2023543) (lf 1062972121162809418) (lf 2023543) (lf 2023543)) (node (lf 107212852920336) (lf 8117477227315245695044) (lf 107212852920336) (lf 107212852920336)))) (node (node (node (lf 13355901063) (lf 10939367464) (lf 13355901063) (lf 13355901063)) (node (lf 6863008549520194945170) (lf 1116976278525280280) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 778331) (lf 981897974504865868) (lf 778331) (lf 778331)) (node (lf 137455464202462) (lf 129751768203276) (lf 137455464202462) (lf 137455464202462))) (node (node (lf 10035172900632860393480) (lf 981884785264377910) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1597507) (lf 963856087936237596) (lf 1597507) (lf 1597507)) (node (lf 108807751456828358694338600) (lf 891789698409218060) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3277107) (lf 7453367392674450538516) (lf 3277107) (lf 3277107))) (node (node (lf 84626873552489231146975240) (lf 963853888912556048) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 99739700883462732043010058) (lf 123159127375912) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1657386792662171752) (lf 122606955724842) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3318163) (lf 15838576728) (lf 3318163) (lf 3318163))) (node (node (lf 319523) (lf 131956428636176) (lf 319523) (lf 319523)) (node (lf 134155184259268) (lf 1135039055815114796) (lf 134155184259268) (lf 134155184259268)) (node (lf 66528440393817) (lf 134155384815704) (lf 66528440393817) (lf 66528440393817)) (node (lf 113262784528400) (lf 8707854105766852788298) (lf 113262784528400) (lf 113262784528400))))) (node (node (node (node (lf 286739) (lf 878300893584719896) (lf 286739) (lf 286739)) (node (lf 57728185999399) (lf 981868287690604568) (lf 57728185999399) (lf 57728185999399)) (node (lf 1108007568553951382) (lf 1080962874132234292) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599019) (lf 107761266884616) (lf 16980599019) (lf 16980599019))) (node (node (lf 1138699) (lf 117658683621420) (lf 1138699) (lf 1138699)) (node (lf 93696104730989123407855638) (lf 810733698323644444) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1892547) (lf 8855419053356566134862) (lf 1892547) (lf 1892547)) (node (lf 3375377) (lf 7453367388276404027404) (lf 3375377) (lf 3375377))) (node (node (lf 1220629) (lf 1135017070347386952) (lf 1220629) (lf 1220629)) (node (lf 47834058006599) (lf 102258474057768) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906726059) (lf 945837291984273428) (lf 15906726059) (lf 15906726059)) (node (lf 3260741) (lf 127554758180906) (lf 3260741) (lf 3260741))) (node (node (lf 12550627467) (lf 119852807553040) (lf 12550627467) (lf 12550627467)) (node (lf 59928551661581) (lf 963869282075574316) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846332147) (lf 945863680263340100) (lf 16846332147) (lf 16846332147)) (node (lf 3178869) (lf 7748515314347014651954) (lf 3178869) (lf 3178869)))) (node (node (node (lf 7158066364012550996100) (lf 89620667007004) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1053944579064422562) (lf 7379508360984463310872) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 121510733439179) (lf 9298239976024551850036) (lf 121510733439179) (lf 121510733439179)) (node (lf 14020102025499227553884) (lf 1098953083654176776) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 7453250302387237781643) (lf 837765199141748782) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 66524279136281) (lf 927827290380140572) (lf 66524279136281) (lf 66524279136281)) (node (lf 16443580645) (lf 9298276037806919712880) (lf 16443580645) (lf 16443580645)) (node (lf 3244315) (lf 9002920912068589207564) (lf 3244315) (lf 3244315))) (node (node (lf 10537312389) (lf 1080977173353726030) (lf 10537312389) (lf 10537312389)) (node (lf 1646665) (lf 98961147199528) (lf 1646665) (lf 1646665)) (node (lf 139104396091621) (lf 13154115652) (lf 139104396091621) (lf 139104396091621)) (node (lf 3359055) (lf 14093533240) (lf 3359055) (lf 3359055))) (node (node (lf 10537361549) (lf 981883680853491728) (lf 10537361549) (lf 10537361549)) (node (lf 131956429406408) (lf 963880277192015916) (lf 131956429406408) (lf 131956429406408)) (node (lf 16712114419) (lf 1044943972181205062) (lf 16712114419) (lf 16712114419)) (node (lf 3539325) (lf 1062960569982206008) (lf 3539325) (lf 3539325)))) (node (node (node (lf 4764803079) (lf 123156242333724) (lf 4764803079) (lf 4764803079)) (node (lf 1071952929991475342) (lf 900803493458673688) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1567303803656044572) (lf 1135017065582264392) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 1056831) (lf 8707529812508821061644) (lf 1056831) (lf 1056831))) (node (node (lf 3154255887) (lf 963877534721294388) (lf 3154255887) (lf 3154255887)) (node (lf 1532085) (lf 819740899189112860) (lf 1532085) (lf 1532085)) (node (lf 16577781959) (lf 990866691188293640) (lf 16577781959) (lf 16577781959)) (node (lf 3375401) (lf 108861583835156) (lf 3375401) (lf 3375401))) (node (node (lf 14429905047) (lf 136354475565176) (lf 14429905047) (lf 14429905047)) (node (lf 13490512009) (lf 927851479636181032) (lf 13490512009) (lf 13490512009)) (node (lf 16175194319) (lf 16375513183) (lf 16175194319) (lf 16175194319)) (node (lf 3211609) (lf 13288276038) (lf 3211609) (lf 3211609))) (node (node (lf 86441664369572614215221262) (lf 1135017065582231568) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14698569875) (lf 1117005965339246636) (lf 14698569875) (lf 14698569875)) (node (lf 16712130803) (lf 990907373118521426) (lf 16712130803) (lf 16712130803)) (node (lf 95668450738192) (lf 990899676335767620) (lf 95668450738192) (lf 95668450738192)))) (node (node (node (lf 22541666164741) (lf 15033720872) (lf 22541666164741) (lf 22541666164741)) (node (lf 8929061901273685835922) (lf 9150512885654113337368) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1827035) (lf 123159664312396) (lf 1827035) (lf 1827035)) (node (lf 3162371) (lf 9002758782482003574796) (lf 3162371) (lf 3162371))) (node (node (lf 1224996691971784712) (lf 1116992774085738550) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 680003) (lf 1116978477548535836) (lf 680003) (lf 680003)) (node (lf 136904835899593) (lf 1004418175020449804) (lf 136904835899593) (lf 136904835899593)) (node (lf 3424565) (lf 93469628776486) (lf 3424565) (lf 3424565))) (node (node (lf 84122707067016) (lf 1116976278524854288) (lf 84122707067016) (lf 84122707067016)) (node (lf 129207314800843) (lf 123159932780584) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507192107241) (lf 97862910935090) (lf 132507192107241) (lf 132507192107241)) (node (lf 3309923) (lf 134155183489116) (lf 3309923) (lf 3309923))) (node (node (lf 1400995) (lf 702645107706527768) (lf 1400995) (lf 1400995)) (node (lf 1098999269451923604) (lf 7379517383576880857140) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 66528305946681) (lf 1062977062656868447) (lf 66528305946681) (lf 66528305946681)) (node (lf 15032672272) (lf 8707908158857985982556) (lf 15032672272) (lf 15032672272))))) (node (node (node (node (lf 1204357) (lf 89620398833688) (lf 1204357) (lf 1204357)) (node (lf 1333122668064743432) (lf 1134990677302902808) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 48934106505241) (lf 1008919578308886580) (lf 48934106505241) (lf 48934106505241)) (node (lf 16846315707) (lf 129751499767816) (lf 16846315707) (lf 16846315707))) (node (node (lf 2885804043) (lf 15033720876) (lf 2885804043) (lf 2885804043)) (node (lf 135801968418967) (lf 927827290380107804) (lf 135801968418967) (lf 135801968418967)) (node (lf 1925283) (lf 1008926177660452950) (lf 1925283) (lf 1925283)) (node (lf 3490065) (lf 8560172032700990390284) (lf 3490065) (lf 3490065))) (node (node (lf 10182836931263069331474) (lf 119859854393420) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 98531217785703672605851654) (lf 117653515894824) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846250155) (lf 1004423673115541524) (lf 16846250155) (lf 16846250155)) (node (lf 3211591) (lf 107764085456946) (lf 3211591) (lf 3211591))) (node (node (lf 1286173) (lf 138546786926608) (lf 1286173) (lf 1286173)) (node (lf 12322920488879339945998) (lf 1135006070465789996) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577880243) (lf 990899676537126980) (lf 16577880243) (lf 16577880243)) (node (lf 3252619) (lf 9002920932959310135346) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630585349) (lf 810737553593761820) (lf 4630585349) (lf 4630585349)) (node (lf 164929764409356) (lf 1008905282778464280) (lf 164929764409356) (lf 164929764409356)) (node (lf 138003407790235) (lf 1008926175512969270) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105067245789) (lf 8707754990291166740488) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 42334217707533) (lf 927848737299611694) (lf 42334217707533) (lf 42334217707533)) (node (lf 66524279021593) (lf 1080949679992438812) (lf 66524279021593) (lf 66524279021593)) (node (lf 16443547845) (lf 9127583752) (lf 16443547845) (lf 16443547845)) (node (lf 3473693) (lf 1062926485121859596) (lf 3473693) (lf 3473693))) (node (node (lf 1237015) (lf 123159664943190) (lf 1237015) (lf 1237015)) (node (lf 57730333745223) (lf 1116991671687872552) (lf 57730333745223) (lf 57730333745223)) (node (lf 138554573168874) (lf 13556768842) (lf 138554573168874) (lf 138554573168874)) (node (lf 3490127) (lf 15838576696) (lf 3490127) (lf 3490127))) (node (node (lf 121506572181645) (lf 1135006070465789968) (lf 121506572181645) (lf 121506572181645)) (node (lf 131956429406408) (lf 1117002666804314156) (lf 131956429406408) (lf 131956429406408)) (node (lf 16980582645) (lf 945866978798223434) (lf 16980582645) (lf 16980582645)) (node (lf 3473791) (lf 1062970465587003448) (lf 3473791) (lf 3473791)))) (node (node (node (lf 79187223900077411688054791) (lf 1116999920441557020) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 32439284441139) (lf 8855337958876459368472) (lf 32439284441139) (lf 32439284441139)) (node (lf 16980353243) (lf 1008923977697640520) (lf 16980353243) (lf 16980353243)) (node (lf 909407) (lf 9395699724) (lf 909407) (lf 909407))) (node (node (lf 5301723143) (lf 123158390014004) (lf 5301723143) (lf 5301723143)) (node (lf 16980074653) (lf 900805692481929244) (lf 16980074653) (lf 16980074653)) (node (lf 1908841) (lf 1004384090159480844) (lf 1908841) (lf 1908841)) (node (lf 3457325) (lf 127553281785876) (lf 3457325) (lf 3457325))) (node (node (lf 31337759301641) (lf 1135039058432458864) (lf 31337759301641) (lf 31337759301641)) (node (lf 128106595131529) (lf 1135017065582231592) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911055) (lf 91265841168422) (lf 16040911055) (lf 16040911055)) (node (lf 3440987) (lf 115462277578826) (lf 3440987) (lf 3440987))) (node (node (lf 1237135) (lf 131948912148496) (lf 1237135) (lf 1237135)) (node (lf 14832787605) (lf 1080981565829988396) (lf 14832787605) (lf 14832787605)) (node (lf 16577880279) (lf 1062972121699680338) (lf 16577880279) (lf 16577880279)) (node (lf 100066497314832) (lf 9003074065242245660740) (lf 100066497314832) (lf 100066497314832)))) (node (node (node (lf 40134926082057) (lf 138551552344104) (lf 40134926082057) (lf 40134926082057)) (node (lf 64324987412501) (lf 8855401009271242670104) (lf 64324987412501) (lf 64324987412501)) (node (lf 843877) (lf 1080983764853276748) (lf 843877) (lf 843877)) (node (lf 3285391) (lf 8707664920497642422284) (lf 3285391) (lf 3285391))) (node (node (lf 3422724115) (lf 123157785894970) (lf 3422724115) (lf 3422724115)) (node (lf 1728707) (lf 9150512887853136592924) (lf 1728707) (lf 1728707)) (node (lf 1080992019110461640) (lf 1062926485121654796) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3506487) (lf 11140792358) (lf 3506487) (lf 3506487))) (node (node (lf 1269787) (lf 810733698323546128) (lf 1269787) (lf 1269787)) (node (lf 981897982089117834) (lf 136354475212840) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1974511) (lf 122608700391480) (lf 1974511) (lf 1974511)) (node (lf 3309929) (lf 882796790993584166) (lf 3309929) (lf 3309929))) (node (node (lf 56628540153895) (lf 8043483061248158040088) (lf 56628540153895) (lf 56628540153895)) (node (lf 65426915254355) (lf 1008908583192444980) (lf 65426915254355) (lf 65426915254355)) (node (lf 113643749955258445145505848) (lf 7231754255613330292744) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 131952334995472)))) (node (node (node (node (lf 1204359) (lf 963877532842246168) (lf 1204359) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 900803493190008856) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1549287205854838808) (lf 1008923976355463220) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 9298289549712696230074) (lf 765686707202113544) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10403029131) (lf 136350381572140) (lf 10403029131) (lf 10403029131)) (node (lf 135252212596886) (lf 1116978477548240924) (lf 135252212596886) (lf 135252212596886)) (node (lf 1876069) (lf 1117015867252473942) (lf 1876069) (lf 1876069)) (node (lf 3227925) (lf 7748524300655548481548) (lf 3227925) (lf 3227925))) (node (node (lf 86321931657363) (lf 136347495530531) (lf 86321931657363) (lf 86321931657363)) (node (lf 127008023060679) (lf 136347495268392) (lf 127008023060679) (lf 127008023060679)) (node (lf 68727060930667) (lf 1099000914557960212) (lf 68727060930667) (lf 68727060930667)) (node (lf 3342663) (lf 11946098738) (lf 3342663) (lf 3342663))) (node (node (lf 10477894764999764770828) (lf 113254932512784) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 13893197967) (lf 1080963973643681836) (lf 13893197967) (lf 13893197967)) (node (lf 2007157) (lf 1062972120760156228) (lf 2007157) (lf 2007157)) (node (lf 3506553) (lf 107758045659192) (lf 3506553) (lf 3506553)))) (node (node (node (lf 9463472261) (lf 837759151358033948) (lf 9463472261) (lf 9463472261)) (node (lf 11142328850567594852366) (lf 819738700165857304) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9224371956933029609626) (lf 123157785182266) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139104664527069) (lf 8707908112678497615880) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 85771370446980) (lf 123156980588590) (lf 85771370446980) (lf 85771370446980)) (node (lf 11585104751532957843482) (lf 7379508363183486566428) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7047274535) (lf 882780300131205128) (lf 7047274535) (lf 7047274535)) (node (lf 3408159) (lf 8707908114877520871436) (lf 3408159) (lf 3408159))) (node (node (lf 10268893331) (lf 1135024766928781398) (lf 10268893331) (lf 10268893331)) (node (lf 48933166948361) (lf 963870381587218472) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584211051) (lf 778328) (lf 7584211051) (lf 7584211051)) (node (lf 3227987) (lf 115461874925636) (lf 3227987) (lf 3227987))) (node (node (lf 270363) (lf 102259682131984) (lf 270363) (lf 270363)) (node (lf 12470512453668972421186) (lf 119852807847980) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16712114357) (lf 990902975072010314) (lf 16712114357) (lf 16712114357)) (node (lf 15033720899) (lf 891820484265033796) (lf 15033720899) (lf 15033720899)))) (node (node (node (lf 13355786375) (lf 107214463729704) (lf 13355786375) (lf 13355786375)) (node (lf 92487031319405306755432466) (lf 963853888912982040) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 15101304989) (lf 1117015866312949832) (lf 15101304989) (lf 15101304989)) (node (lf 2056415) (lf 115458116829196) (lf 2056415) (lf 2056415))) (node (node (lf 11745222791) (lf 837769597188259894) (lf 11745222791) (lf 11745222791)) (node (lf 138550948823196) (lf 1008916278163341340) (lf 138550948823196) (lf 138550948823196)) (node (lf 62129453998121) (lf 76972189745164) (lf 62129453998121) (lf 62129453998121)) (node (lf 3457327) (lf 801722101290909716) (lf 3457327) (lf 3457327))) (node (node (lf 48932092846101) (lf 83565836697616) (lf 48932092846101) (lf 48932092846101)) (node (lf 50033081294923) (lf 15033008168) (lf 50033081294923) (lf 50033081294923)) (node (lf 1974385) (lf 882798991828877354) (lf 1974385) (lf 1974385)) (node (lf 3178845) (lf 129756465823826) (lf 3178845) (lf 3178845))) (node (node (lf 2214830105) (lf 123159127375888) (lf 2214830105) (lf 2214830105)) (node (lf 16443482309) (lf 131956428636204) (lf 16443482309) (lf 16443482309)) (node (lf 16577650871) (lf 127550328922200) (lf 16577650871) (lf 16577650871)) (node (lf 109964249595920) (lf 1062958370959065158) (lf 109964249595920) (lf 109964249595920)))) (node (node (node (lf 110511187370119) (lf 100066497314860) (lf 110511187370119) (lf 110511187370119)) (node (lf 11363716797751741530132) (lf 9150566928849641881624) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 106994141370981130044981282) (lf 136354475212876) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178761) (lf 909804095509299212) (lf 3178761) (lf 3178761))) (node (node (lf 10403094675) (lf 1116999922454822970) (lf 10403094675) (lf 10403094675)) (node (lf 97926681079912863791333380) (lf 1080987066341130268) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925227) (lf 14966489108) (lf 1925227) (lf 1925227)) (node (lf 3473723) (lf 134151559610406) (lf 3473723) (lf 3473723))) (node (node (lf 6107127827) (lf 123155771523088) (lf 6107127827) (lf 6107127827)) (node (lf 51132458688581) (lf 1135043453861691432) (lf 51132458688581) (lf 51132458688581)) (node (lf 1974505) (lf 122609640030264) (lf 1974505) (lf 1974505)) (node (lf 3285391) (lf 93464394399786) (lf 3285391) (lf 3285391))) (node (node (lf 100617059360903) (lf 9297861658262689251352) (lf 100617059360903) (lf 100617059360903)) (node (lf 65426780905495) (lf 8043681235024925491252) (lf 65426780905495) (lf 65426780905495)) (node (lf 16712122612) (lf 8707493781512778776584) (lf 16712122612) (lf 16712122612)) (lf 138551552344080))))) (node (node (node (node (node (lf 155653) (lf 783715955561054232) (lf 155653) (lf 155653)) (node (lf 1035927981061849222) (lf 900803493189976088) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 135804116066455) (lf 963869282075770932) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615675) (lf 93467615510536) (lf 8389615675) (lf 8389615675))) (node (node (lf 900803497552822404) (lf 13086851116) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 134152566751380) (lf 9298239960631389061144) (lf 134152566751380) (lf 134152566751380)) (node (lf 1876131) (lf 8043744299713359953998) (lf 1876131) (lf 1876131)) (node (lf 3178765) (lf 1062926485121597452) (lf 3178765) (lf 3178765))) (node (node (lf 12013756563) (lf 123158725419080) (lf 12013756563) (lf 12013756563)) (node (lf 15369543813) (lf 95660598984744) (lf 15369543813) (lf 15369543813)) (node (lf 16040960235) (lf 1004411578487455764) (lf 16040960235) (lf 16040960235)) (node (lf 3178821) (lf 115460130095146) (lf 3178821) (lf 3178821))) (node (node (lf 14698127515) (lf 109955994943504) (lf 14698127515) (lf 14698127515)) (node (lf 59928551710733) (lf 900818886352863276) (lf 59928551710733) (lf 59928551710733)) (node (lf 8255332403) (lf 1004411581708681284) (lf 8255332403) (lf 8255332403)) (node (lf 3482023) (lf 1098976173398360114) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597579) (lf 1116999920173121560) (lf 1597579) (lf 1597579)) (node (lf 129204361715851) (lf 1116976278525018136) (lf 129204361715851) (lf 129204361715851)) (node (lf 104575551798932480008470554) (lf 1117015864970772532) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 114852675792889672658419804) (lf 990866690986672136) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 11476885643) (lf 878300895061114926) (lf 11476885643) (lf 11476885643)) (node (lf 66524279136309) (lf 837755296490553372) (lf 66524279136309) (lf 66524279136309)) (node (lf 7315693637) (lf 1117024664016584816) (lf 7315693637) (lf 7315693637)) (node (lf 3408153) (lf 909804096448970764) (lf 3408153) (lf 3408153))) (node (node (lf 99516071190661) (lf 123159128072270) (lf 99516071190661) (lf 99516071190661)) (node (lf 8486430125394151096454) (lf 1116988373152940072) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 110016382146554406048989228) (lf 516152) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3293515) (lf 13153894456) (lf 3293515) (lf 3293515))) (node (node (lf 86322065875085) (lf 95662612267024) (lf 86322065875085) (lf 86322065875085)) (node (lf 16174932169) (lf 1116994970222805036) (lf 16174932169) (lf 16174932169)) (node (lf 13724936101522781798452) (lf 108858027212870) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 3416479) (lf 1062958370958917688) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221666949) (lf 927848736091652124) (lf 13221666949) (lf 13221666949)) (node (lf 11745419407) (lf 9297978751853001097240) (lf 11745419407) (lf 11745419407)) (node (lf 68725718605853) (lf 123158724706376) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056891) (lf 7231790286609372577804) (lf 1056891) (lf 1056891))) (node (node (lf 10470137988) (lf 837768497676632116) (lf 10470137988) (lf 10470137988)) (node (lf 16845856939) (lf 8855247889082935050268) (lf 16845856939) (lf 16845856939)) (node (lf 15638257831) (lf 1004418174752014344) (lf 15638257831) (lf 15638257831)) (node (lf 3211559) (lf 97866467393556) (lf 3211559) (lf 3211559))) (node (node (lf 14429642899) (lf 1117012567442522202) (lf 14429642899) (lf 14429642899)) (node (lf 128106595147973) (lf 102259682132008) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449731119) (lf 15571083368) (lf 7449731119) (lf 7449731119)) (node (lf 3424599) (lf 134153572876356) (lf 3424599) (lf 3424599))) (node (node (lf 778263) (lf 123158724673552) (lf 778263) (lf 778263)) (node (lf 16309215443) (lf 981897974504865836) (lf 16309215443) (lf 16309215443)) (node (lf 8121147479) (lf 1099000918181838922) (lf 8121147479) (lf 8121147479)) (node (lf 10939072528) (lf 8707773037675025088580) (lf 10939072528) (lf 10939072528)))) (node (node (node (lf 13356032135) (lf 13086851112) (lf 13356032135) (lf 13356032135)) (node (lf 8929061901273753084066) (lf 1134990677303197720) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 778327) (lf 123159127375948) (lf 778327) (lf 778327)) (node (lf 8658067577) (lf 134149814779916) (lf 8658067577) (lf 8658067577))) (node (node (lf 10035172900632860393480) (lf 123157517459510) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 565315) (lf 981870486714155036) (lf 565315) (lf 565315)) (node (lf 136905372803303) (lf 1004411577950584844) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326259) (lf 8707745989688981749780) (lf 3326259) (lf 3326259))) (node (node (lf 84628054252200188107210772) (lf 981868287690473488) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 99740291179273090748661770) (lf 1135020364117164072) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1657395039200723052) (lf 1044928579018416170) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3514795) (lf 16375513176) (lf 3514795) (lf 3514795))) (node (node (lf 352291) (lf 136354475212816) (lf 352291) (lf 352291)) (node (lf 120960373522580) (lf 1135043453861691436) (lf 120960373522580) (lf 120960373522580)) (node (lf 70926621122649) (lf 1044956066809110620) (lf 70926621122649) (lf 70926621122649)) (node (lf 117660831105040) (lf 9003074068540780544074) (lf 117660831105040) (lf 117660831105040))))) (node (node (node (node (lf 77978150488493595035746308) (lf 819744752580083736) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 123155503185944) (lf 57727112241161) (lf 57727112241161)) (node (lf 1108007568553853078) (lf 1116991671688069172) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599003) (lf 108860778528776) (lf 16980599003) (lf 16980599003))) (node (node (lf 1006739467) (lf 117660831105068) (lf 1006739467) (lf 1006739467)) (node (lf 93696104730989123407757334) (lf 819740897712603164) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1892515) (lf 9298140911126400680014) (lf 1892515) (lf 1892515)) (node (lf 3408145) (lf 7748515293456293724172) (lf 3408145) (lf 3408145))) (node (node (lf 29139004497941) (lf 113260637044812) (lf 29139004497941) (lf 29139004497941)) (node (lf 47834057990151) (lf 109955994976296) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040943819) (lf 81370236518420) (lf 16040943819) (lf 16040943819)) (node (lf 3293509) (lf 129753781469226) (lf 3293509) (lf 3293509))) (node (node (lf 14698111115) (lf 15032713232) (lf 14698111115) (lf 14698111115)) (node (lf 59929625468941) (lf 123157382332460) (lf 59929625468941) (lf 59929625468941)) (node (lf 16443662547) (lf 1004418178778546244) (lf 16443662547) (lf 16443662547)) (node (lf 3195253) (lf 9002893911361545863218) (lf 3195253) (lf 3195253)))) (node (node (node (lf 1089541) (lf 107212853051420) (lf 1089541) (lf 1089541)) (node (lf 1053937981793255562) (lf 810731500911099928) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 138003542139083) (lf 9298276004821570879540) (lf 138003542139083) (lf 138003542139083)) (node (lf 14020088513050675347548) (lf 882780299661443080) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1155085) (lf 900827139535339566) (lf 1155085) (lf 1155085)) (node (lf 31339638497305) (lf 963856087935975452) (lf 31339638497305) (lf 31339638497305)) (node (lf 15638241477) (lf 14965997631) (lf 15638241477) (lf 15638241477)) (node (lf 3375389) (lf 8707809035685718540300) (lf 3375389) (lf 3375389))) (node (node (lf 12147990677) (lf 1117005970372755534) (lf 12147990677) (lf 12147990677)) (node (lf 48933166964805) (lf 981883680853491752) (lf 48933166964805) (lf 48933166964805)) (node (lf 1135039063399416036) (lf 14966882372) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3408207) (lf 720952) (lf 3408207) (lf 3408207))) (node (node (lf 121506572230797) (lf 123157382332432) (lf 121506572230797) (lf 121506572230797)) (node (lf 15034073288) (lf 981894675969933356) (lf 15034073288) (lf 15034073288)) (node (lf 136905641320629) (lf 1062958370959122502) (lf 136905641320629) (lf 136905641320629)) (node (lf 3359103) (lf 1098989367538040888) (lf 3359103) (lf 3359103)))) (node (node (node (lf 2617368583) (lf 123158389817372) (lf 2617368583) (lf 2617368583)) (node (lf 1974447) (lf 7896107267041817853976) (lf 1974447) (lf 1974447)) (node (lf 15101305051) (lf 7896134315027861192776) (lf 15101305051) (lf 15101305051)) (node (lf 1007727) (lf 91268860657676) (lf 1007727) (lf 1007727))) (node (node (lf 5301739535) (lf 981883680853491747) (lf 5301739535) (lf 5301739535)) (node (lf 1532061) (lf 8855256896282189807644) (lf 1532061) (lf 1532061)) (node (lf 16577781927) (lf 1004423672310235144) (lf 16577781927) (lf 16577781927)) (node (lf 3424553) (lf 115458653700116) (lf 3424553) (lf 3424553))) (node (node (lf 7896026202252887867526) (lf 136354475827320) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 128106595147913) (lf 123158724673576) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175194287) (lf 16376389748) (lf 16175194287) (lf 16175194287)) (node (lf 3277145) (lf 127556637229126) (lf 3277145) (lf 3277145))) (node (node (lf 1269911) (lf 113254932774928) (lf 1269911) (lf 1269911)) (node (lf 8929206034056095482002) (lf 1135020364117164076) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130791) (lf 1004423677276291154) (lf 16712130791) (lf 16712130791)) (node (lf 107214061027344) (lf 1044942872669519940) (lf 107214061027344) (lf 107214061027344)))) (node (node (node (lf 22541666230281) (lf 15033983016) (lf 22541666230281) (lf 22541666230281)) (node (lf 1482805) (lf 9298086838244058185752) (lf 1482805) (lf 1482805)) (node (lf 1827031) (lf 1080981565829988428) (lf 1827031) (lf 1827031)) (node (lf 3187075) (lf 801717703244398604) (lf 3187075) (lf 3187075))) (node (node (lf 1224996691971768328) (lf 1116999922186387510) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1614019) (lf 1134992876326453276) (lf 1614019) (lf 1614019)) (node (lf 136905372803273) (lf 76972190007308) (lf 136905372803273) (lf 136905372803273)) (node (lf 3359031) (lf 97867675353126) (lf 3359031) (lf 3359031))) (node (node (lf 10268885140) (lf 1134990677302771728) (lf 10268885140) (lf 10268885140)) (node (lf 120410416439435) (lf 1117012562409111592) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194349) (lf 122607492595762) (lf 16175194349) (lf 16175194349)) (node (lf 3178857) (lf 129757942218856) (lf 3178857) (lf 3178857))) (node (node (lf 1466531) (lf 7379400274593406222360) (lf 1466531) (lf 1466531)) (node (lf 134155184144532) (lf 819754093328646196) (lf 134155184144532) (lf 134155184144532)) (node (lf 66527500640313) (lf 5460866824533992112136) (lf 66527500640313) (lf 66527500640313)) (node (lf 15033720848) (lf 9003074085033454960744) (lf 15033720848) (lf 15033720848))))) (node (node (node (node (lf 1335429) (lf 107212584878104) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 810731499300421656) (lf 1400875) (lf 1400875)) (node (lf 66526426882073) (lf 8855364995867386429492) (lf 66526426882073) (lf 66526426882073)) (node (lf 16846250203) (lf 134149546344456) (lf 16846250203) (lf 16846250203))) (node (node (lf 5033385995) (lf 15033983020) (lf 5033385995) (lf 5033385995)) (node (lf 135801968320663) (lf 981870486713860124) (lf 135801968320663) (lf 135801968320663)) (node (lf 1990851) (lf 8855419057754612645974) (lf 1990851) (lf 1990851)) (node (lf 3522833) (lf 8707745985290935238668) (lf 3522833) (lf 3522833))) (node (node (lf 10182836929063844724740) (lf 15033983052) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 98531217821732469624815622) (lf 119852807585832) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15772246187) (lf 1044916484390510612) (lf 15772246187) (lf 15772246187)) (node (lf 3227975) (lf 108863597101106) (lf 3227975) (lf 3227975))) (node (node (lf 15944730714125) (lf 98959536521232) (lf 15944730714125) (lf 15944730714125)) (node (lf 12322920488879339913230) (lf 900819985864507436) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846315731) (lf 1004423676336767044) (lf 16846315731) (lf 16846315731)) (node (lf 3375481) (lf 9002956961756329164850) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1409392645) (lf 878300893853155356) (lf 1409392645) (lf 1409392645)) (node (lf 1351139264859291660) (lf 8855247886883911794712) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 9224371956933029675210) (lf 9150666024534118629430) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599029) (lf 1044909887320686600) (lf 16980599029) (lf 16980599029))) (node (node (lf 42334217805837) (lf 963865988708352046) (lf 42334217805837) (lf 42334217805837)) (node (lf 1531963) (lf 1116978477548273692) (lf 1531963) (lf 1531963)) (node (lf 1099008067021611204) (lf 14966390792) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3490077) (lf 1098955282677694476) (lf 3490077) (lf 3490077))) (node (node (lf 3691192343) (lf 123159665205334) (lf 3691192343) (lf 3691192343)) (node (lf 48933166964745) (lf 1135006070465789992) (lf 48933166964745) (lf 48933166964745)) (node (lf 138554371817700) (lf 14966931530) (lf 138554371817700) (lf 138554371817700)) (node (lf 3539279) (lf 16375513144) (lf 3539279) (lf 3539279))) (node (node (lf 14832345237) (lf 100060658843664) (lf 14832345237) (lf 14832345237)) (node (lf 16107962568) (lf 1135017065582231596) (lf 16107962568) (lf 16107962568)) (node (lf 139104933028021) (lf 1004418179181199434) (lf 139104933028021) (lf 139104933028021)) (node (lf 3506559) (lf 1062977062656868408) (lf 3506559) (lf 3506559)))) (node (node (node (lf 9597689991) (lf 1135014318951071772) (lf 9597689991) (lf 9597689991)) (node (lf 32439150206995) (lf 9150485864056349065240) (lf 32439150206995) (lf 32439150206995)) (node (lf 14832853149) (lf 1008926176720928840) (lf 14832853149) (lf 14832853149)) (node (lf 115457138689183988937637950) (lf 107761535320076) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 5301985295) (lf 1080962877555081268) (lf 5301985295) (lf 5301985295)) (node (lf 1482909) (lf 7600959364060951412764) (lf 1482909) (lf 1482909)) (node (lf 62129454227497) (lf 9396019212) (lf 62129454227497) (lf 62129454227497)) (node (lf 3506477) (lf 129752305074196) (lf 3506477) (lf 3506477))) (node (node (lf 48930482233365) (lf 1135043458626453624) (lf 48930482233365) (lf 48930482233365)) (node (lf 15638012041) (lf 113254932774952) (lf 15638012041) (lf 15638012041)) (node (lf 16040911023) (lf 990883183862710310) (lf 16040911023) (lf 16040911023)) (node (lf 3473755) (lf 120959835799626) (lf 3473755) (lf 3473755))) (node (node (lf 1826967) (lf 136347495530512) (lf 1826967) (lf 1826967)) (node (lf 16443400389) (lf 1117010363385823276) (lf 16443400389) (lf 16443400389)) (node (lf 16577880247) (lf 1099000918718709842) (lf 16577880247) (lf 16577880247)) (node (lf 107214597963792) (lf 8560199086184591867974) (lf 107214597963792) (lf 107214597963792)))) (node (node (node (lf 79791760533807327459983364) (lf 95668450738220) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 64325255864341) (lf 9150548914451132366872) (lf 64325255864341) (lf 64325255864341)) (node (lf 942181) (lf 1117012562409111628) (lf 942181) (lf 942181)) (node (lf 3318163) (lf 9002812825677532119052) (lf 3318163) (lf 3318163))) (node (node (lf 5570207763) (lf 123158390063162) (lf 5570207763) (lf 5570207763)) (node (lf 1613893) (lf 1008923974744850460) (lf 1613893) (lf 1613893)) (node (lf 1117020816129425608) (lf 1062972117002059788) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3359035) (lf 120957419880486) (lf 3359035) (lf 3359035))) (node (node (lf 3959660571) (lf 900805692213133328) (lf 3959660571) (lf 3959660571)) (node (lf 1053955576127045770) (lf 138553498501160) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175177961) (lf 108858027065400) (lf 16175177961) (lf 16175177961)) (node (lf 3244397) (lf 891803990382542886) (lf 3244397) (lf 3244397))) (node (node (lf 56628540137479) (lf 1008892088638734360) (lf 56628540137479) (lf 56628540137479)) (node (lf 48934106587159) (lf 9150422829054728552500) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905775554793) (lf 7305541231908302716936) (lf 136905775554793) (lf 136905775554793)) (lf 131954482479120)))) (node (node (node (node (lf 1335431) (lf 981891931351760920) (lf 1335431) (lf 1335431)) (node (lf 90068884532266470469812234) (lf 83567984345112) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12691900403601495359512) (lf 1008926175378751540) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2072701) (lf 801715504221143048) (lf 2072701) (lf 2072701))) (node (node (lf 11476770955) (lf 136352529055788) (lf 11476770955) (lf 11476770955)) (node (lf 135252212498582) (lf 1134992876326158364) (lf 135252212498582) (lf 135252212498582)) (node (lf 7315726437) (lf 1135030265761988694) (lf 7315726437) (lf 7315726437)) (node (lf 3277077) (lf 891789697939456012) (lf 3277077) (lf 3277077))) (node (node (lf 99516071190675) (lf 136352529055820) (lf 99516071190675) (lf 99516071190675)) (node (lf 127008023109831) (lf 138546786959400) (lf 127008023109831) (lf 127008023109831)) (node (lf 68727060930637) (lf 14966636582) (lf 68727060930637) (lf 68727060930637)) (node (lf 3424585) (lf 120958225186866) (lf 3424585) (lf 3424585))) (node (node (lf 10478164982626875818004) (lf 15032746000) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 16040714439) (lf 1116992771199516716) (lf 16040714439) (lf 16040714439)) (node (lf 68727597867061) (lf 1099000917779185732) (lf 68727597867061) (lf 68727597867061)) (node (lf 3187075) (lf 990899676335603768) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000343173) (lf 900809546141335580) (lf 10000343173) (lf 10000343173)) (node (lf 11142328850567594819598) (lf 7896026202248525037592) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9224371956382669815962) (lf 1135030263882940474) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980549869) (lf 9003056017858387312648) (lf 16980549869) (lf 16980549869))) (node (node (lf 85771370446980) (lf 123158389964846) (lf 85771370446980) (lf 85771370446980)) (node (lf 12550824107) (lf 810733699934355484) (lf 12550824107) (lf 12550824107)) (node (lf 6912794663) (lf 891787499385962504) (lf 6912794663) (lf 6912794663)) (node (lf 3473695) (lf 9003056020057410568204) (lf 3473695) (lf 3473695))) (node (node (lf 10268893319) (lf 123159933378650) (lf 10268893319) (lf 10268893319)) (node (lf 57729259970569) (lf 123157516566568) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584211047) (lf 1826904) (lf 7584211047) (lf 7584211047)) (node (lf 3277139) (lf 13154058308) (lf 3277139) (lf 3277139))) (node (node (lf 270351) (lf 123157785034768) (lf 270351) (lf 270351)) (node (lf 12470404365078690807826) (lf 15033008172) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16980549861) (lf 1004423676739420234) (lf 16980549861) (lf 16980549861)) (node (lf 131952334995523) (lf 8707755023276515573828) (lf 131952334995523) (lf 131952334995523)))) (node (node (node (lf 11208351879) (lf 102265520603176) (lf 11208351879) (lf 11208351879)) (node (lf 102816619602099) (lf 981868287690899480) (lf 102816619602099) (lf 102816619602099)) (node (lf 139103322218653) (lf 1135030264822464584) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023663) (lf 9395961868) (lf 2023663) (lf 2023663))) (node (node (lf 13892706439) (lf 900827140072210486) (lf 13892706439) (lf 13892706439)) (node (lf 516155) (lf 8855337961075482624028) (lf 516155) (lf 516155)) (node (lf 66527500509225) (lf 122604942196748) (lf 66527500509225) (lf 66527500509225)) (node (lf 3506479) (lf 7305712375291212873748) (lf 3506479) (lf 3506479))) (node (node (lf 31338296188937) (lf 810731499300257808) (lf 31338296188937) (lf 31338296188937)) (node (lf 58829174317131) (lf 131948912148520) (lf 58829174317131) (lf 58829174317131)) (node (lf 70926084186217) (lf 891806191083634730) (lf 70926084186217) (lf 70926084186217)) (node (lf 3244381) (lf 134154512400466) (lf 3244381) (lf 3244381))) (node (node (lf 2214830097) (lf 123159664312336) (lf 2214830097) (lf 2214830097)) (node (lf 14832672917) (lf 136354475212844) (lf 14832672917) (lf 14832672917)) (node (lf 9150697582724241866934) (lf 129749620555839) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 10939367440) (lf 8707809069770579001418) (lf 10939367440) (lf 10939367440)))) (node (node (node (lf 110511187370117) (lf 102265520603180) (lf 110511187370117) (lf 110511187370117)) (node (lf 12148170901) (lf 1080987066072694808) (lf 12148170901) (lf 12148170901)) (node (lf 1892581) (lf 138553498501196) (lf 1892581) (lf 1892581)) (node (lf 3211529) (lf 945832893065134092) (lf 3211529) (lf 3211529))) (node (node (lf 12013707411) (lf 109962102145096) (lf 12013707411) (lf 12013707411)) (node (lf 11953940559313576148996) (lf 1117015863360159772) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449976939) (lf 801722103908155412) (lf 7449976939) (lf 7449976939)) (node (lf 3506491) (lf 97867943788586) (lf 3506491) (lf 3506491))) (node (node (lf 6107389979) (lf 1116978477548142608) (lf 6107389979) (lf 6107389979)) (node (lf 59928551710789) (lf 95662612267052) (lf 59928551710789) (lf 59928551710789)) (node (lf 1990771) (lf 14965997624) (lf 1990771) (lf 1990771)) (node (lf 3375473) (lf 1062942977796014122) (lf 3375473) (lf 3375473))) (node (node (lf 127005875364007) (lf 83565836828696) (lf 127005875364007) (lf 127005875364007)) (node (lf 103367511432038939215151126) (lf 1008916279773954100) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712122600) (lf 81372987424776) (lf 16712122600) (lf 16712122600)) (lf 878287699444989976))))) (node (node (node (node (node (lf 155655) (lf 878297595049787416) (lf 155655) (lf 155655)) (node (lf 8486322024707295297670) (lf 83567984312344) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1108007568553951430) (lf 981883680853688372) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8255135803) (lf 97865662087176) (lf 8255135803) (lf 8255135803))) (node (node (lf 109961364447366) (lf 113260637044780) (lf 109961364447366) (lf 109961364447366)) (node (lf 1499191) (lf 9298275989428408090648) (lf 1499191) (lf 1499191)) (node (lf 1925351) (lf 1008923978100293710) (lf 1925351) (lf 1925351)) (node (lf 3244301) (lf 1098955282677432332) (lf 3244301) (lf 3244301))) (node (node (lf 14161240211) (lf 123158725681224) (lf 14161240211) (lf 14161240211)) (node (lf 1026930679425286276) (lf 98959536521256) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16846266603) (lf 909808494965243924) (lf 16846266603) (lf 16846266603)) (node (lf 3195205) (lf 11409227818) (lf 3195205) (lf 3195205))) (node (node (lf 12550627475) (lf 5100601360) (lf 12550627475) (lf 12550627475)) (node (lf 59929625468997) (lf 98961147199532) (lf 59929625468997) (lf 59929625468997)) (node (lf 7718199347) (lf 909834883244310596) (lf 7718199347) (lf 7718199347)) (node (lf 3506545) (lf 7305793456577180106802) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1335443) (lf 1135014318682636312) (lf 1335443) (lf 1335443)) (node (lf 129205167022219) (lf 1134990677302935576) (lf 129205167022219) (lf 129205167022219)) (node (lf 104576584825608357357961242) (lf 1135030263480287284) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14020102025499227619436) (lf 1044909887320424456) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 13624369291) (lf 819750800632234030) (lf 13624369291) (lf 13624369291)) (node (lf 31339772715033) (lf 900805692213264412) (lf 31339772715033) (lf 31339772715033)) (node (lf 7852564549) (lf 1135039062526099568) (lf 7852564549) (lf 7852564549)) (node (lf 3490073) (lf 8117477196528920117260) (lf 3490073) (lf 3490073))) (node (node (lf 10268876933) (lf 123159128334414) (lf 10268876933) (lf 10268876933)) (node (lf 8486466154191170060422) (lf 819754091852234792) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 110016824868412175078228012) (lf 778296) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3391821) (lf 13288128568) (lf 3391821) (lf 3391821))) (node (node (lf 10537361557) (lf 900818886352863248) (lf 10537361557) (lf 10537361557)) (node (lf 16175079631) (lf 109956263641132) (lf 16175079631) (lf 16175079631)) (node (lf 13724936103172250566708) (lf 122608834773062) (lf 13724936103172250566708) (lf 13724936103172250566708)) (node (lf 3473789) (lf 990902974870536248) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1105927) (lf 963877533110681628) (lf 1105927) (lf 1105927)) (node (lf 16040452263) (lf 7379535382582227583000) (lf 16040452263) (lf 16040452263)) (node (lf 68725718491165) (lf 1080973869248512072) (lf 68725718491165) (lf 68725718491165)) (node (lf 1056879) (lf 7453151215494289850380) (lf 1056879) (lf 1056879))) (node (node (lf 1171471) (lf 900827139937992756) (lf 1171471) (lf 1171471)) (node (lf 16845856923) (lf 9150395794262824747036) (lf 16845856923) (lf 16845856923)) (node (lf 16040911047) (lf 74773166751752) (lf 16040911047) (lf 16040911047)) (node (lf 3260711) (lf 9932570644) (lf 3260711) (lf 3260711))) (node (node (lf 12282159239) (lf 1135026965952036954) (lf 12282159239) (lf 12282159239)) (node (lf 110514274869385) (lf 123157785034792) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175194347) (lf 15838576735) (lf 16175194347) (lf 16175194347)) (node (lf 3539287) (lf 111063962566726) (lf 3539287) (lf 3539287))) (node (node (lf 516111) (lf 1080973869248479248) (lf 516111) (lf 516111)) (node (lf 14430134419) (lf 123159127375916) (lf 14430134419) (lf 14430134419)) (node (lf 8121147447) (lf 115455096979538) (lf 8121147447) (lf 8121147447)) (node (lf 10939105296) (lf 9002920942854914785348) (lf 10939105296) (lf 10939105296)))) (node (node (node (lf 1122313) (lf 113260637044776) (lf 1122313) (lf 1122313)) (node (lf 8929043885775664726162) (lf 7896134288639582126104) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 778319) (lf 1117005965339246668) (lf 778319) (lf 778319)) (node (lf 8658067569) (lf 747674507715854348) (lf 8658067569) (lf 8658067569))) (node (node (lf 1224988445433233416) (lf 123158390030390) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 581699) (lf 123155771916316) (lf 581699) (lf 581699)) (node (lf 136904835915977) (lf 909804096918732812) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375413) (lf 8707773011286746021908) (lf 3375413) (lf 3375413))) (node (node (lf 84628054252200188107210760) (lf 123155503054864) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 99740291233316286277107722) (lf 123159664312360) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1657395039200723048) (lf 882803389875388466) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3162467) (lf 127558113624156) (lf 3162467) (lf 3162467))) (node (node (lf 417827) (lf 138553498501136) (lf 417827) (lf 417827)) (node (lf 134155184259220) (lf 9150395804158429397038) (lf 134155184259220) (lf 134155184259220)) (node (lf 66528306077785) (lf 1062970465587028060) (lf 66528306077785) (lf 66528306077785)) (node (lf 119857706909712) (lf 1062977062656868440) (lf 119857706909712) (lf 119857706909712))))) (node (node (node (node (lf 1106053) (lf 878301993096364056) (lf 1106053) (lf 1106053)) (node (lf 57728185999369) (lf 1080947480969150488) (lf 57728185999369) (lf 57728185999369)) (node (lf 9076798001593970114710) (lf 1135006070465986612) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980598971) (lf 9127526408) (lf 16980598971) (lf 16980598971))) (node (node (lf 2885787659) (lf 119857706909740) (lf 2885787659) (lf 2885787659)) (node (lf 100617327796375) (lf 900805692213231644) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990891) (lf 1117015866715603022) (lf 1990891) (lf 1990891)) (node (lf 3440913) (lf 882782498684698636) (lf 3440913) (lf 3440913))) (node (node (lf 29138736029701) (lf 113262784528460) (lf 29138736029701) (lf 29138736029701)) (node (lf 98531217821735768226848834) (lf 5100634152) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040943787) (lf 122605479329812) (lf 16040943787) (lf 16040943787)) (node (lf 3342661) (lf 134151828045866) (lf 3342661) (lf 3342661))) (node (node (lf 14698373275) (lf 131948911853584) (lf 14698373275) (lf 14698373275)) (node (lf 12249124504285601153036) (lf 1080962874132037676) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16443662515) (lf 107758515585092) (lf 16443662515) (lf 16443662515)) (node (lf 3277173) (lf 7453376416366379712562) (lf 3277173) (lf 3277173)))) (node (node (node (lf 872488965) (lf 783715955829489692) (lf 872488965) (lf 872488965)) (node (lf 1053944578863022218) (lf 7896017195049270280216) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 121510733373595) (lf 123157516746806) (lf 121510733373595) (lf 121510733373595)) (node (lf 14020102025498824900700) (lf 8707745983091911983112) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 24740957921293) (lf 95668450983982) (lf 24740957921293) (lf 24740957921293)) (node (lf 66524279119913) (lf 981870486713892892) (lf 66524279119913) (lf 66524279119913)) (node (lf 16443613413) (lf 1004379691844468744) (lf 16443613413) (lf 16443613413)) (node (lf 3391773) (lf 990868890010189836) (lf 3391773) (lf 3391773))) (node (node (lf 12147925125) (lf 1135020368882270286) (lf 12147925125) (lf 12147925125)) (node (lf 57729259987013) (lf 123157382332456) (lf 57729259987013) (lf 57729259987013)) (node (lf 1135039063399416036) (lf 13288333382) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3440975) (lf 14764703800) (lf 3440975) (lf 3440975))) (node (node (lf 14832345243) (lf 1080962874132037648) (lf 14832345243) (lf 14832345243)) (node (lf 16107815112) (lf 123158724673580) (lf 16107815112) (lf 16107815112)) (node (lf 16980549875) (lf 1062972120894373958) (lf 16980549875) (lf 16980549875)) (node (lf 3383707) (lf 1062964968028782648) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2617434119) (lf 1080953531236483100) (lf 2617434119) (lf 2617434119)) (node (lf 1966254) (lf 8043681219631762702360) (lf 1966254) (lf 1966254)) (node (lf 139103322218715) (lf 8043708267617806041160) (lf 139103322218715) (lf 139103322218715)) (node (lf 1007711) (lf 93467883945996) (lf 1007711) (lf 1007711))) (node (node (lf 5301723147) (lf 981891933230809140) (lf 5301723147) (lf 5301723147)) (node (lf 2072763) (lf 9150404801462079504412) (lf 2072763) (lf 2072763)) (node (lf 15503777959) (lf 1044909887320743944) (lf 15503777959) (lf 15503777959)) (node (lf 3162411) (lf 9932832788) (lf 3162411) (lf 3162411))) (node (node (lf 1253401) (lf 138553498820732) (lf 1253401) (lf 1253401)) (node (lf 15638012101) (lf 1080973869248479272) (lf 15638012101) (lf 15638012101)) (node (lf 16040943823) (lf 882796792805621798) (lf 16040943823) (lf 16040943823)) (node (lf 3359067) (lf 129755660517446) (lf 3359067) (lf 3359067))) (node (node (lf 1269903) (lf 119852807847952) (lf 1269903) (lf 1269903)) (node (lf 14832787653) (lf 981902372551442476) (lf 14832787653) (lf 14832787653)) (node (lf 16712130775) (lf 1044950569250971730) (lf 16712130775) (lf 16712130775)) (node (lf 98966985670672) (lf 1062957271447437380) (lf 98966985670672) (lf 98966985670672)))) (node (node (node (lf 40133852274697) (lf 136352529055784) (lf 40133852274697) (lf 40133852274697)) (node (lf 31339638579221) (lf 8043744270026546003992) (lf 31339638579221) (lf 31339638579221)) (node (lf 1827023) (lf 1135024762163740748) (lf 1827023) (lf 1827023)) (node (lf 3219847) (lf 7305712370893166362636) (lf 3219847) (lf 3219847))) (node (node (lf 1204243) (lf 1135007172595253302) (lf 1204243) (lf 1204243)) (node (lf 1630403) (lf 7896134290838605381660) (lf 1630403) (lf 1630403)) (node (lf 9150666052579048063176) (lf 122604942458892) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3408183) (lf 11140530214) (lf 3408183) (lf 3408183))) (node (node (lf 10268885128) (lf 85764591550480) (lf 10268885128) (lf 10268885128)) (node (lf 129207314768011) (lf 1135026961187029032) (lf 129207314768011) (lf 129207314768011)) (node (lf 16175194349) (lf 1099000916571226162) (lf 16175194349) (lf 16175194349)) (node (lf 3211625) (lf 134155988795496) (lf 3211625) (lf 3211625))) (node (node (lf 1368103) (lf 702645109854011416) (lf 1368103) (lf 1368103)) (node (lf 1761367) (lf 7896026217641687826484) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950943288) (lf 76974940848136) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 15032934416)))) (node (node (node (node (lf 1597573) (lf 927848735823216664) (lf 1597573) (lf 1597573)) (node (lf 32438747504683) (lf 819738698689380376) (lf 32438747504683) (lf 32438747504683)) (node (lf 66526426767385) (lf 9150512901047276126260) (lf 66526426767385) (lf 66526426767385)) (node (lf 16846250171) (lf 747672308692598792) (lf 16846250171) (lf 16846250171))) (node (node (lf 5033517067) (lf 131952334995500) (lf 5033517067) (lf 5033517067)) (node (lf 100617260679318) (lf 123155771621404) (lf 100617260679318) (lf 100617260679318)) (node (lf 1990819) (lf 9150566962934502342742) (lf 1990819) (lf 1990819)) (node (lf 3178773) (lf 9002893890470824935436) (lf 3178773) (lf 3178773))) (node (node (lf 10182836931262867980292) (lf 131952334995532) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 98531217821735768159698950) (lf 15032746024) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9224444023324234301610) (lf 1062930883168428052) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3260743) (lf 111062620389426) (lf 3260743) (lf 3260743))) (node (node (lf 18143888187405) (lf 109955994976272) (lf 18143888187405) (lf 18143888187405)) (node (lf 13893198023) (lf 100060658843692) (lf 13893198023) (lf 13893198023)) (node (lf 16846315699) (lf 1044942872669577284) (lf 16846315699) (lf 16846315699)) (node (lf 3424633) (lf 891820483057057848) (lf 3424633) (lf 3424633)))) (node (node (node (lf 4630618117) (lf 819744752848519196) (lf 4630618117) (lf 4630618117)) (node (lf 164933992292364) (lf 9297969744653746339864) (lf 164933992292364) (lf 164933992292364)) (node (lf 8191345281055680184474) (lf 9298276005921082507318) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599021) (lf 1062924286098604040) (lf 16980599021) (lf 16980599021))) (node (node (lf 81000834017446539126980612) (lf 963877534318641198) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11585104751532957909034) (lf 1134992876326191132) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1892455) (lf 74773166489608) (lf 1892455) (lf 1892455)) (node (lf 3522845) (lf 8707854071681992327180) (lf 3522845) (lf 3522845))) (node (node (lf 5838675991) (lf 1080981571400237142) (lf 5838675991) (lf 5838675991)) (node (lf 57729259986953) (lf 900819985864507432) (lf 57729259986953) (lf 57729259986953)) (node (lf 138554573168868) (lf 14093639762) (lf 138554573168868) (lf 138554573168868)) (node (lf 3162451) (lf 108864805060676) (lf 3162451) (lf 3162451))) (node (node (lf 14832345229) (lf 123157516566544) (lf 14832345229) (lf 14832345229)) (node (lf 1728595) (lf 113254932774956) (lf 1728595) (lf 1728595)) (node (lf 16712114405) (lf 111057050468426) (lf 16712114405) (lf 16712114405)) (node (lf 3539327) (lf 1099008059235991608) (lf 3539327) (lf 3539327)))) (node (node (node (lf 10134560903) (lf 10939105320) (lf 10134560903) (lf 10134560903)) (node (lf 92487031319406406334308386) (lf 9298059816646293913624) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 139103053766813) (lf 8855419050058031251528) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056439) (lf 108861046964236) (lf 2056439) (lf 2056439))) (node (node (lf 11745222795) (lf 1080971125033140276) (lf 11745222795) (lf 11745222795)) (node (lf 2072757) (lf 7896107269240841109532) (lf 2072757) (lf 2072757)) (node (lf 66528037642313) (lf 14966423564) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359023) (lf 134150351650836) (lf 3359023) (lf 3359023))) (node (node (lf 31337759285257) (lf 702645106632753168) (lf 31337759285257) (lf 31337759285257)) (node (lf 1044945627757707400) (lf 117653516156968) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040714415) (lf 1062940778773078054) (lf 16040714415) (lf 16040714415)) (node (lf 3490139) (lf 127556905664586) (lf 3490139) (lf 3490139))) (node (node (lf 1826959) (lf 138546787221520) (lf 1826959) (lf 1826959)) (node (lf 14161584277) (lf 123159932780588) (lf 14161584277) (lf 14161584277)) (node (lf 16577781975) (lf 120952655151192) (lf 16577781975) (lf 16577781975)) (node (lf 102265520603152) (lf 8707773038774536716358) (lf 102265520603152) (lf 102265520603152)))) (node (node (node (lf 79791760605864921497911300) (lf 98966985670700) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1387139475112869908) (lf 1008926173499703320) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 942183) (lf 1135026961187029068) (lf 942183) (lf 942183)) (node (lf 3326211) (lf 882782497342423052) (lf 3326211) (lf 3326211))) (node (node (lf 5570453523) (lf 1080966176089964602) (lf 5570453523) (lf 5570453523)) (node (lf 11953940561512800755778) (lf 9150548916650155622428) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1117024664621465800) (lf 1099000914021089292) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3391803) (lf 127554489745446) (lf 3391803) (lf 3391803))) (node (node (lf 6107144219) (lf 85767007469584) (lf 6107144219) (lf 6107144219)) (node (lf 1053962173196812426) (lf 1117024657037197352) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175177961) (lf 111057050353720) (lf 16175177961) (lf 16175177961)) (node (lf 3260781) (lf 1062940778772758566) (lf 3260781) (lf 3260781))) (node (node (lf 88859811084653856798556166) (lf 8855139800492854706200) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48934106488855) (lf 900818886621462580) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905708437736) (lf 630578720528236552) (lf 136905708437736) (lf 136905708437736)) (lf 136352529055760)))) (node (node (node (node (lf 1597575) (lf 123156242300952) (lf 1597575) (lf 1597575)) (node (lf 90068884532267569981440010) (lf 963853888912719896) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1549304248486395928) (lf 8855419039062914973748) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 68727732084845) (lf 882780298319167496) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 13624254603) (lf 138549404860460) (lf 13624254603) (lf 13624254603)) (node (lf 1107986125593821334) (lf 783712100156801052) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 7852597349) (lf 1080987070501879898) (lf 7852597349) (lf 7852597349)) (node (lf 3293461) (lf 8560181039900245147660) (lf 3293461) (lf 3293461))) (node (node (lf 10268876947) (lf 138549404860492) (lf 10268876947) (lf 10268876947)) (node (lf 127008023044231) (lf 900815587817930792) (lf 127008023044231) (lf 127008023044231)) (node (lf 68727060930605) (lf 11409285162) (lf 68727060930605) (lf 68727060930605)) (node (lf 3162443) (lf 127555295051826) (lf 3162443) (lf 3162443))) (node (node (lf 10478164982626875817996) (lf 131948911886352) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 13893165199) (lf 1135007169977434156) (lf 13893165199) (lf 13893165199)) (node (lf 13724936103172250681444) (lf 909835982755938374) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3219847) (lf 1044942872669356088) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221568645) (lf 900827138327379996) (lf 13221568645) (lf 13221568645)) (node (lf 11745452199) (lf 1008906382290108440) (lf 11745452199) (lf 11745452199)) (node (lf 1810525) (lf 927851479636213832) (lf 1810525) (lf 1810525)) (node (lf 16980549853) (lf 9003074032256896827400) (lf 16980549853) (lf 16980549853))) (node (node (lf 9463480452) (lf 1116988376039227438) (lf 9463480452) (lf 9463480452)) (node (lf 12550824091) (lf 7600869292068403839004) (lf 12550824091) (lf 12550824091)) (node (lf 16040927463) (lf 909801897895477256) (lf 16040927463) (lf 16040927463)) (node (lf 3490079) (lf 9003074034455920082956) (lf 3490079) (lf 3490079))) (node (node (lf 12282175639) (lf 123159933640794) (lf 12282175639) (lf 12282175639)) (node (lf 57730333745161) (lf 1080963973643681832) (lf 57730333745161) (lf 57730333745161)) (node (lf 7584211023) (lf 14764728412) (lf 7584211023) (lf 7584211023)) (node (lf 3293523) (lf 120959433146436) (lf 3293523) (lf 3293523))) (node (node (lf 778273) (lf 109956263641104) (lf 778273) (lf 778273)) (node (lf 12470512451469747699730) (lf 131948912148524) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16980549813) (lf 1044946171204460618) (lf 16980549813) (lf 16980549813)) (node (lf 107212584452112) (lf 7748542345840383574084) (lf 107212584452112) (lf 107212584452112)))) (node (node (node (lf 13355835527) (lf 109962102112296) (lf 13355835527) (lf 13355835527)) (node (lf 133602945179827) (lf 123155503480856) (lf 133602945179827) (lf 133602945179827)) (node (lf 16980353181) (lf 9298239987019668127816) (lf 16980353181) (lf 16980353181)) (node (lf 2023647) (lf 120955675049996) (lf 2023647) (lf 2023647))) (node (node (lf 13892968591) (lf 107214598144054) (lf 13892968591) (lf 13892968591)) (node (lf 516151) (lf 9150485866255372320796) (lf 516151) (lf 516151)) (node (lf 108807751488355205487820872) (lf 882782499154460684) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3522863) (lf 7748434233061047418900) (lf 3522863) (lf 3522863))) (node (node (lf 48930482233353) (lf 900803493189845008) (lf 48930482233353) (lf 48930482233353)) (node (lf 58829979639883) (lf 136347495530536) (lf 58829979639883) (lf 58829979639883)) (node (lf 13577380161132323242088) (lf 945849386612178986) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3277149) (lf 14764703832) (lf 3277149) (lf 3277149))) (node (node (lf 2214797329) (lf 1117010363385823248) (lf 2214797329) (lf 2214797329)) (node (lf 16443482261) (lf 138553498501164) (lf 16443482261) (lf 16443482261)) (node (lf 2039929) (lf 129749620613208) (lf 2039929) (lf 2039929)) (node (lf 13086851088) (lf 990902974870650954) (lf 13086851088) (lf 13086851088)))) (node (node (node (lf 83572078723204) (lf 109962102112300) (lf 83572078723204) (lf 83572078723204)) (node (lf 16443154611) (lf 1117015863091724312) (lf 16443154611) (lf 16443154611)) (node (lf 1925349) (lf 1117024657037197388) (lf 1925349) (lf 1925349)) (node (lf 3260681) (lf 76971719983116) (lf 3260681) (lf 3260681))) (node (node (lf 14161191059) (lf 109964249628744) (lf 14161191059) (lf 14161191059)) (node (lf 11953940561512599404548) (lf 1135030261869674524) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7315742795) (lf 81370236256276) (lf 7315742795) (lf 7315742795)) (node (lf 3522875) (lf 11408965674) (lf 3522875) (lf 3522875))) (node (node (lf 85232590957988797898440714) (lf 2953117712) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 42336231399437) (lf 927837185984806956) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986913395) (lf 127550328922168) (lf 7986913395) (lf 7986913395)) (node (lf 3408241) (lf 882803388063350834) (lf 3408241) (lf 3408241))) (node (node (lf 819750800901554310) (lf 810731499300388888) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 103367511432038939215052822) (lf 8855337974269622157364) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712106216) (lf 8559955857719852957704) (lf 16712106216) (lf 16712106216)) (lf 107212584583192))))))
set_option maxRecDepth 524288 in
private def p28372 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x410602d9040a0bf0b7482f507185e241c2828c2e720a1415e1769056a0430bb4810506588d641921d0c46f074108a60f58228845b07ac116422b83d608aa183c2ed060d10d6235843486f30bc41bc437385e20dca1b8c2f106e108160f48204840307a4100420783d2081a117c1eb045d0926050824884c707b4131426783da099a1e6c2f3079907fe0f481fe864f0bbc193440f88da103a206c46d0819102e236840a84d707b4135426583da0992134c1ed04d10ca61778328864b0bbc192432185de0c82191c2ef06450dd6178837486ef0bc41bb440788da101a204c46d081110f6235843c887311ac21c443788d610da21dc46b08753fd61788ff4a1a30bbc86850a183d64282816c46d205941560f69054a1eb010c80250f3807a42ac09850f1895617027fbc1dd015e3fdc0e1819aa1df3fec10284c506ad1aee35d81caa1db00e417e50eba11a0bf2874c0f52175439e25584f109121702366c7990d9943960368e088de31e6437850e380ba0762870c5a321bf0bf486ec70d0f21436e07990baa1b30904050822ca1af133426285f8a1ab063480d50d380b201941ab50d180ca133c19450cf81b6035c01542fd85ca0bf2866c48b003e080a865c5d1219304fc14d447188b211c2863c17503391ade38186b68a8f15242a38498a18b04fc14b47978f321e5a861c4c509e1430602c803d00fd42fe11f822a9d570df41c58eaaa17b195c32150bb85ca00e408a908d05f942e617982ed07d142de437882500da1fda4e4ca5500da272285ac2f10a2a1262859ca7f16e601b44f250b188d211c2857c017003e01fa856d0a7215142ae00d807ea153016410250a7899a1324331425983ce09623b9c4b90096138c03c87730d031d8c34050a583d2131410050a3819608f2850c515015208ba7ecc6650b3a18a27ddc4a109c515562aa8551093110761f8841c9c930d5c1ce832895bf26fc56980af174d277e7ec8fcd066e3eea4b1c96315be277c20b8c41138202cc5d54adf882a104c56f8bb3016a31224b1ce4912c61044525895f0166286a10ec23104393f6619e83311fb12bde20b8c5293bf2bdc5ea80af13bd3dee20a841318b5258e4f88963015e287a724c9f912d602bc5124e439c9205840ac8e429c9339fc0ab8e489d4f30a4610908718593a461528a629d173a2c7538e9106fa3ada753ce8b1d4e0dec74a4ed9867a128417e4ea787023a2e7548ea7070e3a2a70dce1b1db205647bd509f8cae17f284ec6670c51426e0a0840a9fa30e0c1bf8fd0a13300dc17f5097839a05aa17fc4a505fd08761c584a50a020b940f2808f006e0872386c7630e1942560e6816e8d3f1d8c34f50938ae2198a848c1ed027a0404102848904cd423e257863d0b81423638786a18e021a82845c4870912186a844c47f0902186a7fdc4cf1ff5421e33386030a3a11043158565210b1e8c3d2877ea1070314331508185de11bc2368328a0ff092c05180df06e91b863ce86e0a0fb41f428f852118f941f65de851d17bd41ee79282091de141e67a184a31e8941de08483cc85170b7c145507585de017c06f8328a0e7027c1b95013830a060c1b946d78f5e1b5a357c7a50d5d182e0a0816e8c13404c39540c58c16182424c40c181820044062420383d2080a838c09f06e93fee0f48ffaa0df14441ba83710046184424c506d895616cc278506b838603a2834c1770851419e04f8376a0cb18441e48438a0c712a42848530a0c304fc0b7505f8c0e05f415c505d8c2e151c331505b88d2116c238505988d618643315057808a0c1a82ac5990212099a829c27301e6045a828c4bd00a20c5233ec79f0cf9413e1aa8082a09b00ec05e504b8a3e2f023a1c7430f5e1a8a824c623071a149a823c7110e0941162bc90438c8214ca17bc2e505ed4106241847d06960c9281fc03b017d40f617282fea07714041188524a07302ec0d281d8a06f0bec29387758e121b3e3c987748ce7156c127466d8ce61e3c2d2421d843a1b3c336870505fd40d62ed814b053540ce04d90328e3f1c7c3ce8704a06700640088099010240c60b481d8a05f129c01c82fea05b176c0a5840aa0570bac2c080f5078140a6314902781d61e8c3d2868c8d3b1dec34e502583961d443d286baa04717d4331502180860c1a2f9c1370b8a059c2f9901f8d4e1d943cd501d85be04d42e3828d0be61bb43d78794a037183421c408983d63812043c089001e021a807c2f10a2a02a41ba40fb826203e607d80f903b11b0e80786c2a03311bc2ab83a09f4f07b41408fa6a02f1b2438cc7630e31405632a85670f5a404e3d7877ca0231e7438f47118cda1c42807c79d0ed940363ce86cea01705040ec473d8ce61cf2804c4b906251dbe271866f8cde1dba802c4ad20091b8e33986e28e2719bc38950078e421e4c39d46c58f3e1b12802c2ed069e0c1a392c57b09e519d633a8724a0071e7436146918f0a1a4229bc145029200aa299c53708fe14ca800c147028600aa7ffc13d027600aa7fec52301660e3a7fdc06504093fe637a87af0f413fde05780e2849307a412482289f4f03f42c782669f333e647ce837f1f4d3e661c183891f313fd60c1818506ed3fce7f98fab07163e627f9c38506fe3e82718c32f067a0ce47184ff18bda058453142f985ca0be27f7cfef1fe200bc7204ff19bfa3fbe01880351bdd) (q (ReplayFast.packedGroup 6 0x3a2c3d18fc307163f8a081c107020607627f0cfe11d660dfc7e7517f8a4214745f2517d8786101a8bdc51d1fcd45661aa84f6a26701bc899512b8272456238ec1dd0cce02c438e44f98d7e44aa27bc4f708fa13e2835c1dd0d261ad48355179823e049c015512fa25e03a28bbc3c3081545d602481f8a2e7144c1175171821a076c0ce516f8c0618aa379c1670d4e1bca8b6d14b033945ae28e8b32a2d32bf42238c7aa2cf00f40405165852e1754134505f84a6417a8b1c7870ac9458607e8262a2bf052c206515d828210328adc2f305e210da8acc5c90515455e0409155803604c28a9d1070335454633381dd0a3e02bc83743ff87fe1cba8a7c6790e6945363d5819ea2971ad437e4b3382ea1814599819ea2931a2438751478c9a18aa8a2c66f0e0d450e01e90990055450684c807ea27f132c193513d876e0fa289dc70102ee180c0e583f5084d44e609f816ca26f077c03680eaa26b0334074471d8a3a1c720c0c181030600aa899c13502cd44c626d80710ac61e24076428f83b20a3c125512f8d221aaa896c7510e5944ae3be8564a253048c0b651278ba6198a892c35b224715141c951218b26198a11dc545047519d633a86b8a23f00dc05c471d8196150483743418e3a0d0288ec0cb01d144460ba86050575402e236900a9ffb048408d802a8e8b085c15d43ff8e8a0ffa7e8c12302e130b636b868a984b181c1ad84289843400414e4c1781aa0e52606c78901d1300630c843c97eb14fc8884be7808202f25c8c51d0cce111c0bb860306b618ac7e88428966718ac3d5c6b70f552b1e0cf90ef01d126c609f829c8ad3016410140e5984a039416c8ac7059e2fd40ba8b910ad22ccc1d48c0d1362300405a81dd00e203b434686af2212067a072c0e5185908d6262820281cb2ccc2b48c0d13620ea460083a7182e03340728ac700e20b345c88bf50a4602cc073868d0da208d410b8be681cb01c422381dd0162039434686af0e4e067c0b9817702ea30845fa861917223ff41ac844d087541a634986b520d1038e87780e2a0d341a40715119830a10ea88bc53f0725442e30184289fa31c043d44ea78c7a0fb2614c12303711ca60c78619087515a67e88729222e2ccc6148c0109b630345c88521016a158c3c386931362077488545638ad2191c2b14729984a30347e88c01166630a426d8c2d0a3a199c2b487870e521dfc3bd9119158e4424315864d1d4e446e22890b0a23330a4616851d0cce111c31586010c9a18147538bf5031e2e4405a838f06b210ec2268c249fa33f44612511785b22b1a7e8c4711fa14456315864d0ac9444e22e90b0a22303341c9510f82ea067a886c60d0875442e03880eca21310fc85851078d5e1a92882d0990105440e22d81b8a20314fc2b350ff8e561a2a87ec545047943ee26290a8a1f303ac3c48566a1ef067c07690ef8d221aca870c73d0e1542fe842862aa15b074c0b750a38e1a1ae284cc05500ae0762848c4a909e141ae835819ea0ff072c3604be7849a2f9a837c0e90aca1e2634a8788a0d3070c0cf5053803201fa824c4a721c140e60f88eeea06f0c64206501d8c061e12804c0cd01d53f46858844d07460ea460b8c0d185214fc7534ed98212166413447b7808240e23dac2e5206d1ece0f490ee8ee70cdc3b947b183d242b23d7c2f120fd17ce20a85f28f5b0aac80e47a589464122238c46908e11e8e1c28fd08f3f0e2c84c479d80663b623ccc1e9217d1e4e17090a28f1f04fc84842ff85ca0bfa3c2c46320d11d9617390088ec70bc483747578072414a1b4c03b209d08ee170823a843f079410f421b83ca086a174c2e906d10c3e173830e862b0b9c18a428d85be0a320fcc1e303f107de0f181f6847b0b8411e436585d20d9215bc2dd056d096e0f3825a84af079c12b42fb85ca0bea381c03905f10efe17583be86230b9c188431385ce0c4a18bc2e7062d0eee17583ba877b0bac1de442588c61092214c46308510e4e23383928cf31c0c33c46ff8e061bfa36fc7030dbd1aa638186a88d2b1c0c34a41cb8eca072a029c76500a51ad63b286b48e531d9439447338eca1cca380c7650ead1a4e3b286928d4f1d94353400d8e020032344c7010d111a0e38086828dcb1c0437247618ec61d8239fc7630e7d1e0e3c287828e631e1439846db8f0a1b6a369c7850da51bae3cc86ea8e8b1e643a2471d8f321c723bdc7a50f451d463d287508e4f1e9439346f78f4a1bda374c7a50dd11b463d286d08d7f1ebc35f46778f5e19da3a7c7af0e9d1cae3d7872a8deb1ebc37a46ed8f5e1bb23b5c77b0f1d1d7e3bd875e8e9b1dec3a6417f8f2605fa3aec7930eb91c863c987208d0f1e4c343474b8f3e1d2a35ec79d0d7919ae3ce866a8e6f1e7439b46558f6619523b4c7b70ca91d9e3d886548d831ed432a46bf8f5a195223dc76908f51af63b3847a8d731dac23d41cb8d7e072a355c6bd039519e636081ca8cef1ae40e5417f8d5605fa029c67900a5003633b800c8ce319c4006466b8cd6003215cc2dd05710aee16e82ba884f118c21343fd88ca0ff21ffc46507fd0e56233839486c70ba41b1436785d20d9a1b0c2e906c10f0617583c0a1b307ac86c50d588d6435280dc46b203542a60f490a8a13711b484d50b583d642d2809c2f1202541ce1789072a0ef166483b506785e2419a817c2e5205d) (ReplayFast.packedGroup 6 0xfc464b47b588d211bc8ef477586660cbc6c840ff84ce0b22049c0ff246a33ec6a480ff06f235146908d591a821dd469683d71a7234f404983e11a99024e24e85e70b021e940498db08eeb34f43ba8d4d006e0e342808231011e127419c87b505f60874382870f056a1cdc3448de90172348c22283c107b234e26acc3791a421404118808f093a0f746968037071634f419c8d588a37146c26f4d598f6a18746ac4db18c46167a3bac2e50f4a1dd43cf4da18b02168a6cac0210261360607e81309adf451417e4d5988d211ac2308193207a452405c4d1ba4d21c1a689c3df19f534261ee8d2c81ff344c07f8d4880f30cf403c40ff99f603fc1ee80ff19f6351424e8d1b07a611a42358d2d1a7206d423083df0c3a34246a6870b1ade16049284d1b87ba00dc6964d1399f603fc234846b036a497a684c46908de0bf419583ac98b7452417d40ff9b2a03fc6898d090706346c6a284690cbe343c2fb85e718f503fe6ca8d4101fe316c6ac83830cbe17dc2348c7a9ab336546a28d6f1ab2378a62dcd451b8a360462d85e71b71360632f85f698b735146dc83d71b6a360462d833f0666330492e8da098b711a462d4d8188d211b41a18da107e2326a1afd14f07250c361dc830d0cd503fe696865f1b2a17dc6a08d4506be03fc6b7c5e90bce35f207fc0370942492c383866f191e03fa1afcd451ade12ec25c835e9adf35146f180370942492c383866f0cbe17dc07f8d598bda3602647c4bb097231d6236846f1a3a4344698435f88da11bc6ac90d11b6103fe1c4803709420b94236846b01fe37149258705202237541f182f320ee35bc0f386bd18ea11a4237835f191d3756236846b08f215f48f5923d1ba903fe01b84a124961c2c3b580ff07c548ee07e826881ff1284236846b01fe0f342be848f0902167c30e86230942352469e8339247536566ca8cfaa4d319bc26f4d959a8235141f083d91b2a348469a8d2d0a060e0c2508037207a1c14808926a9bd3163c07e828104d136561ec83e108d211ac9348de924da36346c48d9508461e8c638526d9a820b943cf8705202234d427f926ba3d634e26f4c46908d6370c6f48dd31b360dfc2118c70a4d3142c257863d249d42ae00990aaa4cf0a0c0985265a35a452417f526388d611bc8394753836204c237fc051097a0c4a2c2c231235901362c186a1094e0b94139875701e616942d181db02ee161412d8259088a109c09a87530eb21bc437f8679194e0134888526180b6420292ec46d08de497292fc64108c119b6336870aa4bb016c1a38322a4b70dfc81e47a584621e9292cc46d08d611bc1b983710042495e24783cca4ab0454387437988d611bc054851506f1494e2c78268a4a31dac2cf524f8af214ba926c46d08d648da925c389207949260ea83dd02d908ee06a823aa48f11a423783aca48b106c921c74b0e0d49060d980c0a47f10445b3523d81fe0f3291dc4df0ab614ba91cc415183548de1799076a46b11ac23792338a120dc2918c05b064548be23982fca45b13fc292c4a50a4916162c2860504b548ae19c84a10bda082c27151cda39a27920fbc05103ed48a62bc8532a44f08fc10151eb81220e0c8f552259c0e09cc6fe522389860c92910c2bd2141487e0038314a43b473c1dd521b8c82485290cc5e70831485e3068434a42b142c29a52138a1614c2908c5790a61483e2848374a41b167c28e84dea417179c26f5209845a121c10152078a2a0dda902c2bd04d1480e04884ff070a0d9208ac6a1022948061c582fa881f176c20751ff88fe11f41cb832500320dd21b4c05b06d147ee31e91fa878303dc2c383c0a3fb0df427f8526a3f712bc284853481271dac3bb404d83c6024c026800ca3f3004c01080bea3ef006405f51c78076471a292d03d0eea14928fac6410a6947ce23283bea3e3147483751ef802647b601080bc8f4b14043d251eb88460d9a8f4c5ed09c5479e25c84e0a3cb03d408a51e38e221c1417e4079841e00cc38787070d0619bc03c82ab1f75081e115820704514786243852ca3bf15e41d851dd809601e28edc5e901c9476624785c0816f023c05b51d5a3aa31aa8ebc50306c9475663d841514bd474e2438374a3a303d42c083bea39f1cf438b51cd882a277253ac3f114e9472e27685f6840f121c00c8206a39312b41a79056a38f02048e2c0190179470e0b08078875715ec1d551c1872e403a8dfc4b9061d46f602d8326a377025c2818366a37315dc29951b7896646d601f8351060d46ce084859904d546c6284852ca35f00fc18347698dbe1da28d6c08f017146ae19d82fca353027411451a7866e12e40258314a34b161c07b83bea347056c08a5005807e40128d0c5830b45467e1ef90b0a33b04a40b6519b80b207fa1fec41507f9448616e86050d7d165e2cb9120a33318143155197816207740cf519589664082891c0d52245464e0a0816aa323063c30c8438a31f16cc2fd518d82ea181415c518b8bb20a7a8c4c21722210ff609b85c507f9461e37886f89667111c59951859426147c50751838a7e159263ccc7920fa2f6a653c2ab026a171c1464c79a0fa329c2918c789fdb0f4421e4f7b9ef63ed42f58fec9ef7179c2f68fb695ef2bdc53f8a51082229c257bcf7b15ee326a8c0cbdd175e105c510510189b244027f1c51f0c5d103e0a5840e9f87))) (q (q (ReplayFast.packedGroup 6 0x30a7cdcfb11f360e2c73f52b582520392959c2f305de101a2ccc1ed05e6166424c52b19002200c24c489d9136227424c48959126225424c425f84be4322957c2731e354ab65ee841117a14aae7a683311e814aa626b84dd16314a9e1e28406a54b06140dc52a381c20762950cc45082e31ea94fcc25225a36f21cac0d502720e5294ec60302ee18a494dc7ab03390ade30282b6872b0c2c2e48394a20f115c88c4163a20e058a94cc523088e06843d5862ea52f1a4c37e529581622a9a912c0210036038214fc14b053d043e93d9225066e043a949c1df131949ee769927b1edd4a46165826b05094a3e0868164a4f709cc78f43ff859e0b5c13441f7a4f607da1cac3ff0729454e09a828a93bf04340ed915302c902564ef8094a51b0cf419b8f36a50b03e40a64bd588262f527f9cff31d0a39dc1be8e7aa4fb12f418b501f86fa0bfa2f8c167203e17c28a6c14b053907de25e81f68f5b105c3d64fdba4fa2f727e7c10525093f367f38eb107163f32719c177229a45ba717c1bb1c6e38cc1968e2e837706ec7de83351f9d06ee198833b1fb5068e15e8284834306840dd81a2a5170f448165289859608ba8a2d14505ed000600082faa4970184102520584fe4812912cf511d9609cc78a4f599db20a7a716cf431cc60dfc7ac4c4b8a3e1484625479b831e0b223cad24b1eb23d0c1bd8f688d4f0194101417f8a3e14845b0410fa44a385204ace351c6238b2034c59d0cca033423381df0be21e6c3ca86a70e66072c89086bf02ca059c1c980f1012a180c086810f00d205fc3385287831e061416d5285857e09a2941c521016a3aa61ad8ea8a503171c09a907ea38b003c8e2527f85622c1a93ec41517a147b602091eca4f71b2438c9050a4eb49d493d8e0b065a383293dc33506763cda93cc39d00ca0c9293bc09b0356030a1a0c3410e5d49d67078f3d06623d2a939c2c3045d49c615582b316112e4e5c9851d170d49be0db80c0a4d3117c0604fe98bd23fa28f6c1b123da04c292dc1030799492e9258f3f07023ce2925c37d070e3d52911c34d00b6488a91ac355010d1e5e3cb8780a45b48b479c83851ca948b61c5837d1cb13f9604e80be9fa73f4c7f2837f1d7d48ae58c8b5d0a462de2838c39920e1489e2c19048a3fb016c192425b8b0603cc12d51eb81e613828efc019045936c62518db0a3570df49164fe38cce3f8a899c1df2265299e0828a66a2bf12bc8ef5125806e496a05cc4a10171438e25d922a9bb300dc9254dcd894a47f26dec0d5224930960be8c249b7308c46dc479f85ca1e7a3cec2e50f3936e6047821b8a02086a6dac4a7235535ee21583769ac7176c8af4cf1897e13043314ccd898a489a145c5c705150c8e0318322999307340dc4cc5898e0c9202fc05f03b133068538205027a438a533c1d11037165c13448199032206c24c4a5b84a609ea4f8c54f0931159628f86670ac91ed6066853f07291a16053842f06ed1a0e2dd85fe89c3160c12c430d84e6348a05cc32f21d901d663a82e703a211ac23784d309c20f543da807519de3724049803502160f6c0dc8dd9033229bc3418db906f20dcc91a8d63011637840f28231071a02e45728ae1061a1a12341c42307062b9203ac4e107aa299c03a83db1b9901d663a83f1191e31d427087b50666299c25981d508da07441ed83e119f606e43418075236a05ac666815913e11a0e67d81d508da46d40b58ccd02b2296a03accf1006a02c403a91b5199901d60258159062a1a0c03a4a6798ea1ed4270846908da0744235843f14ce0fc41f081b914de31ac2218c9294df11a42368af494cf10fc3da84e107aa12cc0e884d319d6024c08581b9021606640ea8469236a05ac8f58cc48f6b138425991b509c20f546648c7507c229bc67d81d508d205ac662815914be138463a83d507b633241f08a6f0966299c9318db507021ed46e94a6f89660f541ed83e114ce33ec93183f1236a0f840ea846908da05ac5378cc11a3b05645384a6f88d211b423584231925299e67d926303aa11b4235846f1b9a36f41f891b502d633340ac8a5b14de0d6c5334cc989c20f546e483e119f60f6c6ec84b319921ed46f04cc9a4c636e421181d508d60e048da816b199249a452e4cb98e6e0efa64bc3f12349138626984e10126335c6948c7509a6138467d83d924c634f432f85fd1a7234d464b84230eeb0f7c6a044e19a7a138468e8cb900b234b463a8775094200e417e870b0e9a042c20d83f1083e17b40ea816d1af601fc009926c8ca3109c3288676a4db11b4235858d8b1a0f32270cd2d18ea1dd4250803905fa1c1c337926d24d6323c26f84e1056635f2936cd2d18ea1dd4250803905fa1c1c3378c8f24de1054936526f82b6053c68e8cb900b234b463a8775094200e417e87050e22323c234846d08d611bc1878c9318d601fc1ad801106e635e2936c4df24d7156c92fc46908de0ec265cd25f24d6056c0ac8cb8a4d73324934c1571af9497e08581d502d631d418484d306ae1dd42348a50a4bb163c2e05251a11a045a91ec03b00b201fa91cc2bd05b5487e00082fca3d705644fa51df8c7a14ba38dc34b0e35468e0d88be6a29f03d48d151498076020a3a9c0fd00821d4a83bc579049d3756388921e8e3711b423792308d071a0c38d4dc588d211b46acd2391465325e236846b0bda) (ReplayFast.packedGroup 6 0x199c5af8b5d049a0ea41d38b21169216d45aa839516ad16d62e78c25274a17ec5ae85b50cce2d82612c987216230940668b55074e2d74333845916c130969a28987216211645b0866716ba0ea45a48a0703be192c324813316560a8c82d92fb22662a446128b58a74f17449d2c57b0bf94e8e2db85ab09314e6613f9034831b06349cc537b80764dea9d0c711061d4e7e257852ca73b184424c836b08754e6e26191bca71b0bc4257938ca7330624015436f878648fc8be84090cae175c0e6853709320dbc21e5397839e10f2600c18f18011846308861509314e561e18c709bb3129c6ec5393a39e0c429bfc4a726fd4e4628e8d988007119c231800288974dac0cc87230ebe112a9c7c5070a1210d29b9d37326f94e362848498a7170f0c6315389806e4dac38f82fa812f119c23180970a060ba2644c46708c61194649831919114d861b0936108914e1e04f903ea70b1d343b8521988ca48629c1c09f23450d8e04f80be80071c5438887210e0a0d8c00182faa6d7119c231936aa70308e412750e1a1c20bf29bfc2fd21c24df62c0846308ca0eea224c46308914dee04f802aa6f3118c232858126f20bfa224c62308914de687083baa6ef1cf49b2537588ca056420d936526e71cdc3a45371a39e4d929b7c74d0e2d0d86233846309fe0d828dfc46708ca46fa9b6c74d08354dae0488362a6d300e417c90e126c94d9e0cc844aa6cb118c23280f507794d8e1b19361a0221d6a8bac04b06210d9e27f836680f312ec024870500f2400c8ba411981aa04629afc5d10cc54d7628f8f32a40f02a490344cf80ca133a955c4e909ca126294ac015004602fa74ece8f1d3a0cbc758528d81664a52708ce11251a4aaa267c4cf064938467088e0b065e38324e5c9cb00da295a9adc07300e225729acc5d7081945ce1629172a6af121c23f84f484cb165c132514b82ea44448a591968b2316542c88662a6ab1314102535383b607744b05351858a186a9a7c58b0b12198a9a6c1dd015e067a87ec0d521f935f66be81d88f2715140f88792a69717342e58498a69313b42fe534789ce13ac06253458b9e05048ae860b02da00f49a1c34b267949962e7840c89df0e2c93241838996198a090ccf109dd046e090811b219e07640c18ffca68307a4125533f802a0074041458da142092a11ec3ed0b1a0f9208cc5452246046411e476988ce0b842a287690479478623e91e08f2f1e5c2b342b983da04ec09f82b8a67b016c041530583ba02bc71952a78a220dc27acc14b1ac640b43538f588abf08ec89181198e661b7203ac0751a89044e08c8005022510a6261834d09e50e4e1ad853f0cce147422086030abe1e1c38087330852070e0e18392a0f3136c2b145d38a3241e21e2c5d30789454e1559152a47f174c9534c178a8a305a6dac0331b69097e2ea825ea20f1834883514d8bb64532353c4cf0d4d41c62869070a277118c89d435f88ce0d7a724d3051c91331691f8b4c873b0e746624fdf9ec2082c7794fdb9fb628827e5cfcb1d5e0dfc7ef4ef584163bd299dce5504623c02042c015003a021299ccb7316ce105450653378632358a98dc05926354cd6224875d8eba1c22999c0a70862064286fc4a70072437c2d35311a6222d32783cf071ec54cbe9978f328993132410053318b0600dc824532f9dfe08c4729532d825205c2995cf331c26082477c4e059c0a37ba783cf0704623972702c2311c094ca66f8833d1ced4c9e6fa832f1bf14c9626e84db1505475e04b91d6a647082477d53219cc2083472652278066489a98fcef71c22380c1058e089def4c7c10782091ded4c7e777820d1e614c7625284a11ed94c6e2648202a63313241238202a62f00cc82453158b061692989c4a909e548fe91f8b72a623283420b8b72a61f137426d8c7ea61b3b3c0ab8f2ca6173ffc0b753098072412283cc4a520f11bee37d86db0475181e4738927109a245447a893f0b8e110c303530786623a7a982c2ef05da0d5a084c10907d14c0e302817525354c063018177088a109a94dd29b0c553f168bb84608573099c24a8ffe851707340e980ab1ffd070614581c105713a2e22986428f473a2c7e187a3071a0e247e252ff882e0252034c2b1082a171409b8068a5fb01440fc4165882a042c0b252fb889a42c27fccff922214be62278642a5ef042c142527d80a249f297ac03b01014bce333916aa5e3005401180bca5df3ed4741838b1f3d4bb69298ed907d1241620b8904a5d7329453e841519314ba626383289dcb0dfc77252e78b1e099a972c3c708154b8e6b18af6a5c33d2c70783371ec14a869508a5e8b33163c2cc52dfa5be2532724ce49098e0d5a96fc9350822241a96ec447088a31c296dc50d06e94b6604d809903b14b5e11082daa5ab041415f8262a5a7143c11652d184a644aa967c0a503b14b3617982ed07c516662cc83e8a59717a471a52c9867a37da612cc250d453fe67fc9198a58f006419247ab8c0611140bb87aaa58b143c11552bb8a3e1484607487f910221fc24c5279898e49e27ecc4bf09e530960bb86768c0f119c612860725751eae0ce87ab1fb11d0e3a183fca5870a6c14c814704050f161e2840aa583010409852bf8a0a14ba95ec1e903da0a6295dc7510ecd4ae625f84f0a2db46340ba916ca56f141429849f18aa627c27d8c017004a)) (q (ReplayFast.packedGroup 6 0x45617982f11802233c1768f3b11b2180c2e8843f05e20bcca1688c72692235c84e87a91e56396c7a98ecd0e02056c01b93c5084e1c3c0bd8114a85b501446584132272202a78bc27f0c970bb47898f19285a192c762832d05e23c447288f17229e42349e2542d85de3c5278cc2f31e3150ae0e88662a85318fc2e05427836a04c2a12c5d10531508e80887052249508609483e8a49f3d2c1978f609fc3218400f8017010522164308025207e22127d8c951088224fa464c0cd284623249ff88a4910b0bb4178888511323ec42418491249e0bb4178845f1f953ec644282ed05e23f847d8889905e60bb41f18483092247d27f0c885004a0bb400b82f328420f94061848309220bb417888991f8318ec29a48999fc222647e083851d1d508617682f107be3ec47e5cfcb28423f041c18e8ea847032c3e8489986fa2262a10c37b07123a9244cc38b1d49218644c848305da122c17788610e4a0252430ce0f11323cb443084830916083c3928f60a8230fa431f83e4a45b150429f88f991624ffc48748a18cae17ea44cc2ef05da0d5c2bd922d110a120c24885311132125401282ed0916005c17880bf0f463f8447c889508b22282a06c45d049d4bf625e92fca45b1c9c17782ed06ae15ec9168f07004a124422e822c8e4f009400b80be88a7114ca0943f387e6109a1c7c35b0e5a1c9c1c743f98d820fcc1fc9025084d50062bc93aea50750344a8486f855a0ac4437522d89061244298445da8221174126922d08b65002916c24d004a005c05d848309220bb417888430a6238b247cc51f0a3a2212444c669019a14fc26c90f88f9309341d8445da8221f2422e88f9111202c44424889a7fe222406688a103ba093444c853f23e2221247cc24d09061244297845d015e064c01280170176077421f93ff05e20bcc916892b019a03a434686af269a443c0bb88f91802250a916c45d015e0bb41788e63245a147c49047c9a822093422c940088bb4ffc24180250922005c17887e30fe209343fa87c908ba1f0c05d9421089e1f7c29892830fd150863fa94210ff5117629f845d08a21f7c3fd90870fd1508622687df17221fa2a0dc51f23315046a0890b10fe15046a0d9410a83f048c1f2541d929a19a44a4540b892a120c17682f307ca502c1f1541ba7fe0934a0cd05b07615046012801701765042a0bc02905da005c17983e507c616ec09854159ed63c741388f2ea8270bc41799216a82350442418491049a14c2a08d3ff05da0bc43d1890f1086033412689190a7e22148a8892108e20ec2a07c0cd0a7e4542a06c84d088a24fa896d117225a1e12a05c12d0b81502617782f3280f050420454058b9e4acaa01c7870d26039aa00d3ff07614b362d992cca7ff155c17782f101be0e829fec7d100da216a7e1c2ed05e23f0c48a515b830a456a80cc0df2031406e9298ed9020a406a98cc5d105360a640ea81472632198a716d22d1c594fee0a0816ca7f32ff420b8a32a41f0e5c9075287a50e0b1c84553f7853a4fd626585db23790d061a08c16a7e7396401b8f38a7e3132c2e791bc8a0b14142838662a7df4b6495153ed816238ca9f5c5d1231d476623f91d8a5cb173c97253e98cba17f298ed31d1e8612747a045b18b5216c424c53e79ec217a47b24fe99fd23f9a9f2c11b02d94f8e06b80a703b14f8626585cf06514f7e79885e71e69494601c838924a20bea9eec1410b9e102a9edc4c527b304fc92550eba1d6044a8c3d18727b225fc039895aa7b301c403789fca30f2c344cb806d14350a7e2ed829ea257094c82f91872255470e02491c2a7574eac868521da43a469a8e1c20923854a369468996a7af0e5c19153d58a2210b41bb44e989d24d2a9e9c0a90a2a08b29b6d36d0e2d4836051839b06e547fe21692a68a3715ec27b400b87e212e417385e70b0248340058007062a1c5c38887130ed61db423d851b0b3d474e8ff8397060e003c00891d3064948362c084b909460fc42f383bf0e721cdc337878b24194f4600c801101054f3e2bd83b4a727012c19a83f127260ef2719c4451c6507d637081e30b0603cc35e866b03ea13829e6c489090213d2893c46d224d4f2e2cb826aa3e3199c8f853c9890214b26bdc3ed1af60fa29e3ca87088e27e29e2c37f05f14f0e1228202837b101419440ed857e09aa073c0e7037a03b29e0c0b50a4608da9dfc2290456008496151df840207fc24391dea59f08a405092cea77b17442fe52c3890e123c13492c2902b205407282b31655205615682b116bd204e40a881300554eee32e931b05394a1694281d8a773124c2428534a76f147c639517f89524ed42964caba2fe2f842918caaa76b121c23f84f0a767123424284f0a763124c242852ca75f1244241852ca75b11f4193534183d64d029d5d02d1ff54ea66b186a722994cee2e889b0a2674cec7a14c25872e488a590c46908de0d541d546ed87e2469a373c4a90aee14ba325c0391d89191e25891b084f309341d741c1854a094c302859d03821b9c13c41c18dda1bd40e044cf8d4e037c267439596b60e542388b60872b19943338b5f16ba192c3248645026630945b08b5b049a416c5908a9121620e9c4c380cb274e10fc2268b5503ba2ce45ac839502ee19e43ac8735084e305c1db830907e2191a612c47116b5191e5ab85b58b9e101a1cac6470cca) (ReplayFast.packedGroup 6 0xbcc21e82e305da24fc493894902ee0d6c29f93f3001a181c3ac82d10d6e45c446940d3819e0fd4069845925660bbc17984090cba0bc40e983a1039a195c21e80d105be170c82d8849108a214442a87c308c60d6c333853f0c0603343608733222d034e22c83f500a6033c21292b305de0bcc20481cd05e2195c21e813301a210fc32880d3128e250c3f486ad8e3a117445c465185de4acc32e82f105e610240e983a10c9b24ac49787e30e3a117445940d383b60b7c069442585de4acc32e82f105e610240e983a1039a195c21e9409103a205c4118b9108b2209a067c2ef07ea4acc32e82f105e610240e983a1039a195c21e80d105be04cca048053087e1944067881d102e1efc0ee80d2819f0fd417782f30812033c1d480530ca2034416f8133087e076c21280d305de0bcc20481cd05e24acc32b843d280a251420b890281a70bb4178835b27e6034a212c2ef2566197417882f30812074c1d094051202105c49640d382ee118c171800d0eaa1d6439886792246033422e87cc819f014c1fa865105de4acc32e82f105e610240e983a1039a195c21e80d1281210fc410813305da0bc449f892706b64fcc0bb846303b60b7c171800d0eb219e406687f0801b05dc0f38785084a193407b91a506be1d0406780d300191946328867785e6501424a848305da213422f82d50b8206d41f44651a81250141d485590ca2105c22d87fc8ca3116c429455988b620fa1fac559127610fc49a845b089a211c488893107ea05dc491835b203a1d6435b91970fc9156617682f10ab1192e09685bb2171140e17782f105e63f741f88fd6884f16eca1043f5a7fe0e9c45b87e50e3a24da1f9cfbf07e23ee21dcc46303961aec360875107e50ae61ad82e11b7a151406a872d06be1d441fa8424843f116c421417b86b64072068c2ef05e65024a02840f101e23b420b88dd11ce0ea482d845911d21f5441c88df11e21c7422e88a880a70bb4179805304da0344a029409077205ec31f83e882f7125424182ed05e617041f440d180a609b424a848301a2177c0bd9429217105ee02983df01a205ec24a826d0052099c10f85eb1e21087e24a826d0052099c7c2864b054a23820bdc26d002e06d4014813107be12540bd83ff043e24ec2ce8f35055e21a20bdc45d219a431208ac45b10910346029826d092a00a424184910916034408a817b04ce087c49c88190ba244e41ef85fa843f1254136802904d20b0415e82b504ce120c10f863f0b820ae417682ef1e6e3c0c72b821d1e9e0bbc69885d109061244297909327790ae6241849105da0bcc1f88f3b1cb63c1410e85351eb5087e24a826d005209a415e82b51f9e0094176801705e60fa409882b9043e109c1f88f5c884f0bbc7a8421f884e007c01282ed05de0bc479b8f471a623c0c72b84a701220dfc28191250e0a4034808821f23ae08e41c892a2884f120c24882ed05e60fc479d8e5b1e0a08748fa8f5a82f705ec213464b85de0bcc7ca83f11f2115663208e2d1221109e08a8e51108e223405787e4822b014c136845b022a05ec49a4115892a00a4166826881a3014c13684950052120c248848b029e0ee485c859b0c7e1704068811520b6254448a82cd112a14d413485231e410456209826d029e0ee421381150ab20bbc1798edf07e23b722acc2f102b6043433b442784da053c1dc90b9092a120c31f85c10052099c13482c10ab2043442a84271099156617982f1092a09b401482691802053c1dc90b9090618fc2e082670ba2166c21f8559109a24fc4a8890703b64a749a4866712911566136814f077242e424a84830c7e170401482670ba20bb417885591242242c9a493af10e60ab47f94559892a09b4014826704d20b04213c46926be14e4248848b08ba4e9c2ac83a30fb6220441f8909115a032c8a843b98052005ca1340d180a609b421f849500520bc417980d104ce09a42e893eb18020b0449d8931277a0b34423810d03b64a743338937126a11a484940d180a60344423905b126903460a7826d0052005c0c9810d02623b6c156886880a710fc17682f100a603440da83b9084e09f4328864b1f2639d43dc8f8c8c9703440da843f0772109c328810b0922122c0948483092a206442386ad04fa0bb478982ef0e9e192c1968e6f0f730dfc488474f894e3c642c085a320921e2c0028cb88d5b076c21f82ed05e224d42268459122224c449d81770c06199494d929d0a3217ac7f9465181a2014c0da843f0772109c094827d02160bb417782f105e6103ca02865110a61ff441c82ab1efe19de7368f8106fe210a328d4051e220b2c16b86510bd63c8a328c82512aa23ec0ed916c8c970bb417782f11f120cb47c744278052005c098940911950ee624a802905e20bcc0bd827d106a09a460083b9119d0fde2e885fa8773109c0bb846502161f440ee88c9033a1ab41dc867707ea0fda213c2e108ba22921fbc2ef05e63d221dcc74f08ca0fc41fb865082f70bbc78c83f11e29045617682ef05e63e2c1f88f8681a342e4029c4950052120c2cd863f07be3c5c2e0864b04ce09a415e88d905e60bc460088cf0c060ad4a0288cb0f7210fc17182ef022a0fc41fa83b902f63c9c72b8ecb1e8e3c0c01b815b01220874281914f101618b434b817126761ea4806866b00ce07bc02980d1043d05ee17682ef1e6d)))) (q (q (q (ReplayFast.packedGroup 6 0x1c64340870d0dc611ec37f91dd00ee0bec27082570a860d74066815d02a605e41af42f3841a3bca178ca350a3e28da176d3f513610b8e2a693ba85a3173426842bb807e020a0cec0bd17ce00ec8c9402988c208f2012c1ed03d61864164401f895214b200bc4a705f900360ce800d003e005c012808310c10096a06802909da003400f8483004a1244176848b002e0bc49a485ff0ba2081405f8fdf10ca22647e08fca8573381470941c38ba20a72068cf991d01014e7e98eab1f8e0e1474b4029805211c4a068453127e014c0068fe080a71fc40068025002e0bc41d28885124e24541ad80b3017e3a92014c02901a223644aa8053104e0ac40ce402981a2014c24a84830b8200a424882ed0916005c17981c302620fac15c88791006227441681db021a22543d5844d11210ae60e180250922117411680530906005c06884950b8202eca0090af05760ae479982d1216e381215cc2b910de216a168cf351e6616749fe8e048577209440587ff055e167479a42b9843e2094157880a843f0ab415980e48387125424180d10b820bb417983e9036a0f8a029c02509221174116805301a2125424185c1024642e20cec00d1e5905f6399870106b6070c88540538906124402940d185aa120c012849108ba08b4029c535001a22144308025209a3c1a006c02905da005c179800d00a650241f183e524ce0034029940505b2502a029c00d004a0bb400b82f3043e0344858884d07c60f94171859b021625440299283127e180c0be86b50f5218b428c80bb1f8505f60bb819d03ba1fc2029c00d02fa034485882e312a2087c426805311a60bcc17683e502160f8c2cd849500520bc460088f504d2432c4738253231a1be43758a5b054221b2068c17d01a2003417682f302520f92068c0d10576234a068c2d105f2171400682ed05e60f8c15d859b10da0abc22e88bd05722524a0e80d109b21e5c2f742b9892a120c2e0800d282624fc96f821f109a1fc40ee817705a20e9448a892708860ae217cc2bb12990bbe150903885c7003496642d1857624d210fc17d001a0bb4179941e82fb00340be90b1126905f6006817d282e087c15dc00d216105f6006817d043e444ca05417d801a456c24a848309220bb424582f32162208449f83e30c96104c2cd85b311a611744838951117a180c166889511ea085c0be82bb0dea1e841688667129213b49de88e7054644aa168c93f12a2180c3148fb11229087e410841512990036393800c826707340b6411587be17fa067c41f24860be2029c2ed05e6109a006c053001a033c24184910a6200340298579019d034e1858c1681a314fc2a0892727fe22f2029c915001a014c1d48459275e033c1688459001a014c1d493af019e24843ef8919245a199c22689130c060344232843f08b6210c0ee817722760fe2068c0cd019623e2067c2ed05de0bcc06780d307e60e141fa8e8c819f0bbc17982e30a060dfc75683f11d41014e00680cf00a6034422c825111fe104421f845b089a210c48e89131242432c46f87df02720b7c301817703ba045448793ff074e22c448c85410196199c1dc411583ba04e416f817708ca033418586790e6a305c10f40d1801a034408a80cf00a610fc22c844d02650fd61f88e8887e70bb417782f105e60fca069c38b06fa034a171c2ed05de0bcc7e483f11f7904ce23282510fb61fd41d787fb0fd210449ff851d0cce180c3fb87cd21960b842a087d50b921afc3d0916e822b124417682ef05e20e9c3ed87e30616116422687e906b6034c7dc838b0672140c3738fd481a30344226813305c60e9c22c811485c7116c4224115822a0ebc9ff845b10aa21444188541210d04ce068800d09220bb417780b101a6116409982e307e23a241be83391d421b9c74f42e385da0bbc1798e9b065a3a32099c90112164ffc1d388ad0e3a2422068c44d001a034408a835b01a60e4417682ef05e215641858fb9075e0e2c19c85030aea3f52068c2ed05de064c05880d306b6240c22c830b01a23a241be83391d4215d474f40cf85de0bc406783a70752116c226813305c6104c3fe881d102e1efc185835b01623a62171c0cf075204cc22683a71206156448087db06b602c406940cf819e116c22c844d275e04cc17184131206242c48485590a3a140c1ad890127fe22b438e87da85c7208c3fe8827103a1474281835b102e4ffc403871d0f7d04ce014801f004a005c47f84131025033e21f83a3019e04dc22d8459089a4ebc0998921108624643ef93531226243c333860302ee48b406683b905a30b8410fc45d116104ce099864d108904ce09987e90fea1fec1ad851d0a0504ce068835b0a06034c05888510a3a2152069c2ef05e20bcc74c83f11d45034642489470d5a250a067c3a30f7e205c00f801700520094409882305e2116c22c844d0ffa209c9d7881d01621474754400d87ea0034067821f1229033e17792b305e20bcc20481cd0cae10f40c980cf08c25024014801f004a005c40980d103b60bbc959865d05e20bcc20481d30742073432b843d05be501448e8913121e248420b846302ee199430188ff075224643ef922d019a4a02067c4591229003617783f52566197417882f30812074c1d081cd0cae10f406882df02665024a02840f00a610fc06780d3283a19dc410819308c225340ed819305e2) (ReplayFast.packedGroup 6 0x173c9fd82830bf50fee2e785bb0bf50bbe0c7808905de21da0c7c08903d221ec042801d002a063c212842711360acc3e3807f01c701b470b40858112038c04282d7113d021601381f101121384042818f892e1214249848d10f61094958408587f60214044801d002a053c159807f031e13b444d44e181c6009c0f8808903da00740f4801505aa21ec3e3882b053e109421381dd1116200403f889b00da063c33284d30be50fee071802703e202240f681e910f6225c14f8425084e0b54445880111364ecc41581db056619a426c8ef70be50fe6242848d0e49021601381f10112121424683fb004e07c404483f903d2021498f43fb89ea109c43d43f9884a21ea071c02703e202240f681e910f60a7c44590c5284a200444d821f082a3cb2044c08907f2009c01181eb002a0b2c16a84250176038c0f887d311b620dc10b80af1c9d038e01180150112009c16a80bb059607a40f58eeb1c9a085c1fd408987f2009c11c81ed004607a400a8607218a093c04481f109c20b3405d82ef0f9e20cc0578e4c8113009c00e81eb002a230c07188db042e3bfc2f88089055e020c27688ea81c7009c3e980cb0046005401282cd059e238c05d883711de17bc0ee80af02ee111403380e326990bbe01381e905dd18b6726862d1df1181e013823920ed138601381f103d207ac7778eeb054213821fcc3f90c0e009c11c801d0046005403f824f0aee17bc05d82cd0112085c27087d7102201b41568e08811307a40f580891dd517be0f4932b03d60a642f782090c5f3934316c2311dd502260f58eff041202221fcc01d002a01fc16a82cb0c0e18b4013802303d207ac00a80bb07f20a642f7821704123baa316c49305ae1b9a313c627101a0ab44614627854e0a8440445f183d207ac2f8460783d2007400a807f263d17c6775820b1e1517be0f5932e8b93195c16445c5806e397a2ccc4ed0abf173c2fe4519890214620bdc44102f515661bf938880f3082403c45438c1a3a2a0dec4cb037903b608280ec8a830d0c8e9452d801a08e401390ce809b118c026451989121662281c0b52531138601388c5042e21da24ac35b0abd1246059852120dd122e058888289074e04013445d9096111449e4453830a1154614442783da07a4a12442583da07a486243fb907602bc3eb43f98fae21f4408806d05310fd601383f3847219ca1f5cfdf1e590ee61048ef2831f07a498f41658b6617fa013c027031e05943e4435f9daa09bc790435d802a008c05d8497090a124c24687d9107a217c43f80af06b90a660f582b882cb009c14c824d02c90d760f482f9a64237ba0b2c493090a4a54298847102ca1fcc44b89530166148c731416585f205940c7835d0fc21fe429f85650f0e1dfc380877b06be416c3e0435f8cce111c0bd941b0fce00943eb435d8166398a0b2c2f9031e125c2428493091a1f1c443889f019a119c29f866723061e1c3be86930e661ed488b830906b6223c012887d2242170c42b9137256242c488d915d087e20ac0b2888a85f3148428e889e8533009c14c929511fa1f7400e81eb002a0be40418863110601c470285791c250be60c783ae85331f7482d829910820be4238891e85f3009c0c7890d0a7e03348a8888285330ea448b418f81be155c9a0416582ea0b740ee84670c0a199c8cc87a90f421ccc0e586bf07f61ed20b1c35b2259009e42c82f9100a009c453818f11560a9c0b2402785f220140f681e9053e22d40138015284a0a6445f85c302c6230416c82d7105e04c4451810d05623b1a0b1c2f9100a22fc20a81370cca0be440281630f9621640ef806d056617c217cc1ed03d20be486288a685f3058c0c788ab004607a400a83b906ba228c16b82d5118220bc43a82f9231a1f2c05d80af10b20d7c14485bb1cd50be60c788ab06ba228c16a882f02ea21d437e86b505f21f2a1f2c6670a3e189a17cd34d087e0be21aec18f06ba22aa1dcc859117e0aa41afc18f11560596011801510ea1f2c0b288a305aa20bc05d8257815e394a0b2c25304ad058e0b288a302c623042ce88bf031e22ac0f681e9284a229c1aec25310b2095e0f682a11e21058e0b182d9105d05960b182d5105d058e0b188c102ca0b5c451416584ae20140b288bf0326009c00a826d056204340988ec684af059445f81631182063c45581ed03d20b5c45190c5114e0a941298f1082cb166c0b188c105ae063c4558193004e00540b288050262095a0b2c16311820b5c451818f115607b40f4933b114e094c78882a110b1058e0c981ed003a008c0f4801502c605944029425114e21d442c87cb017601fc15380af00da37c217cd0b11175095e0f681e9284a0a1445388a30546094c0868eda82cb18742cd8164833f199ca0d4165831e064c16d81ed02c9058e2cd81ed117e16744518163100a0596094828482c7058c22388ae82c721640ed88bf0cca063c45581ed03d20acc43a819f02c6229c14f88b5050a04dc0b24163831e22ac45f82b303da04d412b92f702c5067e30281750d461a9437a86af0ef644440cf82310c55058e0ed8163218d095e03687ca831f0b341678875118220bc45792f12772148c05a8e62804b063c01241798aa2092a0aed15d0282182c0b68153807a4cf203bc62f0c8a18b2024c583066212f4253803305ca01240f1827105124bf436486c70d8a)) (q (ReplayFast.packedGroup 6 0xb3c66b86e70ce11c960ea846f029e05bc9118d310e3b0cb432d936f08391c6632091b88e1b1bbc364826d0df735142f6810b012605ac6a083d30cbe07540f7829d1a72335c6918041036603f46c08267029e05bc92484891a5a498419c90e31a624e1420e46ef82d61dd2374c27d0ea51b8e13990da8db734e48f28cfa8d8f11b423786c68db3056c85d46c984e23532363c4c306511b161f8865b239e469235fc4c509e51aee647920a8d6f06649284661807243aa32dc3f120a116e61f88c528b5b11b423784c30b59154e2c085830aa634e22d6c34906410a662c182988aa74934691437989ae136c54d430da05e00e492a416b86f211a40b5830d0b710de6234816b061a302416a85ac861b11ac2368553246e0c3423483788aa70c3432d843f0cc2190c2a985ac8cc310fc0e886b70cc20f6493691f903711986186846908d60de60b58c71177a1aec66b866106f235241188d208d7711a4235816b18e211bc83986608d6f11a40b58ae7177a11ac23786bb0d6e41cc4e880af19ad1aee0b5846915ce0f6493691ef19ae066467d46b788d211ac35b430d82d60c3425786bb0d7e1b2423486c70d8a30ba364c65b03a20b4c90a82c88d8f075432f829a8d8b11a461d82531a451afe186863d0b591aee235846d246e11bc91984690d6f05ac63886618d7e34d22a9c46902d6154c92f430d88d611bc919830d0b5a11a4235816b18e2497c69a84231a7249342a9c5530246297c35d8d3c861b497c18686610d6e030466b466188d205ac186866114be048c67d430d88d205ac235846f246631c4236830d1a6a48dc35fc4231a711986234816b24be1aec33082d915cd1986236816b08d231ac09b846b18e2497c08681770d6e19844ef46bb829e11b42348c6b0cbe475420991cb18891ade2bb80928d57093455c467184623522336c03b23ee020a330c469055a2d6a2dcc2d7181116b60b5846908d631f4638844515cd154e67d830d861a35322a2c48f090214c20b5d25f08d611bc0b583711a6a15e41c08d4889072dd42ce8b7282d715e40b5445d801e47da212c5810b0636349268d6882d7198432d816b0a2e109422e84831b860dec6cd4483870e0e046c4445d80863f92212c42519ea0e0c6e14425871a0e04674416b88fe121c235846f24b241cc1b98425002200641839081065605ac22e838d19ca33dc67584a3069e35140058cee88bb109421f8cf5069e024c08583e682d7109421f81d107c206e40b58de11a32374c67a8daf07e20664537416b83aa11a4236838d19ca33bc6698ceb236a0fc40b58d1d195d10962128d9b071a3382212c387071233d21fac65d0aa6153c1aec2b70bf50bfe0bb8463019a40940bd42e18076450215bc5b90b5a0bba14fc0d901ba151a14cc4a7070e188c33682fe8433173c2fd41e19dfa08c4790402584623dc200ec483010a215c012801d090a07ac00a857b0af20e944318307252a020c42f913305320cec19e8fcc80d330a40918132809f0f0c204402587ea08640f08069009e009c44988f3109602bc01282cf03ba447449e894f0d1a05dc22e86af269907860f0821884ab085c37d91888433013c3f641e180d2013c01389251126212c10b81dd015e08ec616911c8223021442b4069809e0b644a782d5059a013c01382e103da07840f487ed124a1eec44988f311a2151410b823b0db21bdc15b825311ca0a7c21284271266207c034894a809f416c1ae89290d56254c3f9884f03ba009c02781111282009447b860502ea225c0578745252e4472088c7f3109e05dc3018445004e0b2c44b88f7015e1d1483586fc809f254c3f9884f0f7a235435b88f7009e02c448b404f82ea0774233802701960b840f080e9225e1a2c34686d70dea1cac357823b21fa4634891910f033608640278255088a111c08886710e4246ea35bc1dd004e00944a0889702ee1114057934d21de4472355c35d0fe6416c42781dd1252009c44b80af223a1a2c36b823b042e0b3c47b435da0b60d7401386ab01960214414886710ae077405780e90d161b5c11d8217059e2172355c0850f890d7682d83a906ba02142bc86ab10ad1ab61968e9e86bb0074246832527724cfc04284d3002a121418392f103d6215c1ae8e3122651aae042857b10e2218c2918f6c80bf018c02f46a589d6139c17746a3888a4c12340c0b120d519e627a81b88cef0374015467380b60aea0bec4410a7e05f2263c6670a3a45ba0c1c4c70305003600693e48b6300342d844e9801a13a2328c00d27451936006937a8c9700349ce4611801a18421b7c00d06dd0636006818c830300340c04645801a4d1a312c00d2695046e006811a8c0f003461045f3801a4aaa2f8c00d26150a2e006828a8bdf00344f84555801a3ff22a3c00d22f114de006855489eb00348a144e1801a151a24cc00d2105031600680c4892f00348004493801a3ffa245c00d0a6d00ae006802a85df003424c4277888214fc28e86670c0605f43d48624831f1bbc374827681c735640724089801a408c28993a2810b0214044801d03d200540c787c705de226c249880100fe0a9c07142ef81121f1c17782d51056008c00a80bb031e02140f482a90916399a249c0890f8e0bbc013823905aa20ac0ee82cb10fa05d4065824f031e0b84249888b08ca04e435586db0f26221c1d388928927) (ReplayFast.packedGroup 6 0x7623dbc11d024a14b23d8c36b0c2a4e5c1d0479d857a3b623cbc01d0dc601042aa80bc889f113c858439d83de00c41ce47858a5a092a3bac23f27a50186030805d03b11d6625390ec8ea709cc8f540fb807a03ea3a7c0a503b117e62e885f88e8b1d0c5d88ba70a3a2ed23a1cc4b188e148c62f4733859e2fca02fc05f0e5b1cb40b081591d8d1cb6704815b1bf9017e9868e0e806300c402f472780624502170c03105c1060e01881828cf300c433c408980620222132c03104c903ee01880fa8e4b00c49f1471d80624fba282c0310a090036018800c8e3700c4942470d80624b3a377c03127951b9e018881a824300c4090411b8062046a371c03125b1164601885908db700c49a746c98062441235dc03126bd1a5e01890308cff00c46604663806233c232fc0312125165e0188596820700c408144f5806213d2147c031051d17de01890988b4700c43db44998062429a237c0310f6111b6018849888d700c48114469806241721d5c031206503e601880f883df00c433141d9806207620ebc0310b22496a0eac6250bf5074678d82891de506ce01881a501f505ae018805f0649059e018850f011103c60788195022d024e25082fc806300c4195924680eb163c902403183660eac01881ef03ae07540e8924706960d546d38d45191e12840b38dc9012643a405c87050e0e400c33785a300ea35f41058fbb05564bf2049c16b1a82343c049924119dd059e923803103660d546a2834b1b4e32b41d5806703de05ac6a0846908da11ac1db83d107a649346f18d0f1ada00e405c846f0b061c14387870b26121b84350876b0bd201348f58757026a076c649874302cd168e1d5810b05ea44f2237c3ab02d635041e8924d1bc619ec6b641b388de06ca2a9c57b22b111be59080308367154c23783ab065a05ac6a08d450cbe06cc1e98cfb01721c1c337816b1a8249a42d141b38cbe0eac2a9846f07e20bd40b58d41018206cc2fb83e88cbf154c23783f102d6350432f8cfb01260f4c675465f8756154c196846f07e217dc6a281ef1a9a179c39345f782d635041e88d388b470eac01c84a1191e07bc0b58d4108d211ac92f84610ab6064c26f841521d5154e698871b006111be33f85a31a6a11bc235855306e60064008807f0061154e33f85a30bee197c0ea816d07560cb40f7846d0aa604a45fc465f829e351432f8cfb01261aec2f686968d7735e49318cdc8d2f07bc95a465f87561284647832d03de02e485d8dd50e0917de1d5832d006207bc236865f0bf617f41aa85bb17f104660f881188b4711a423685a30bee475434b81ef08da30122fbc5a303de11b42fb8697180917de0f7846d180a00c432f85bb246a17da34bc1d52339168e1ad846d08d611a464943ab8b460eaa33fc46908da11bc64345a3806211a4237835107591096165822a87573644018846d08de109419592311b0a1c34212832b0756168a33ec32b0a35168e0ea846908da197c2fd919d15ed10961d5846908da197c21285a30bf62bda2d6c489090213ca2d1c3ab1b3a168c2f58d728b470eac0f781d50cbe17ec8ce80e4884b00c41aa8d450756367424f85e7084a07bc2d1878d0cde49ac35d43ab875605ac6a081d507be05b21d5c6e70dde35cc234846d07562bdc2a98d4500ea082c99c455386aa00c21d5c5bb0dde05ac6a083d11b1a00c40f7846908da197c2378dc501ca17f49118d8507e2306a018c16b1a8200c467d83df006233ec65a8d3d075634a40f7816b1a8235342a985eb07ba4c5c6964031996a34f41d5816b1a82042c33e803107a249343718d4c806332d46948d3d02c219f43928d451a5a00c408583ab03de34e436d80f521d216b434b84750e3a32e233eccb5006234f41d58d2902c207bc33f8d39229e1a6433e874b23861b22393c55326111c960f7816b1a8234b4250833d21d234e41e8924d1a9a19ec69146e39a4633ec69681590cf51a7624084f0875711a4237832b067e0eac6a2467f82d60f3c6a0467b894e1b8a2d6c1ef238619ec33f87110d3a196c8a785ad1a091c360f7846908da11bc609830b18351bee8ec915e8ddf05ac1ed8d408dcf05ac6a083db1b211b2638e841a8d8b0cd436246c786661b120f7c1ef1a5119c6007915480f301e43ce41ef9a7a05ac6a0867107a21b1c0f7871d08de082c1048d451a7232d41f892231a611b1e0f782ad03aa11a423686c702da29c2363c6ef0ce307bc157846908da197c2fd8c9b0dce1b1c338803d04da07bc157816b1a8234f43868d8107ba0f4c3648d391a5a1c7439286fa8e3b34e41f88c748e1b05ac0da8d408ce307bc65a820918ea05ac6a086e707a634e415782ad03aa11b432f8d3d0bf605bc53a41ef8ce21b9c0b58d411a9a07bc63a83d31a7211b432f8d3d0bf60fc42f58b688d8f1b24691467183de05ac6a083d103aa11b4363810b02da34f469c8c7502b619c2363c16b1a263502338c3f1141107be32f81d503de0a74338816b1a821b9c31f83d104da34f469c8cfb02b609bc691858f04ce006c1ed8d2d0e1a12ac363925d1a62177c38e470d8ce2197c0ea8d3d02da11a423685fd267113be11884ee8dcf353413a8cfa8ce3197c3778d3d0bf6197c0ea81ef053a1bbc0b58d4107a61c3469c8d4d0bd62c6c33887251a1119c637786c91a4609b48b082bd1a4203f4133848f0ea6))) (q (q (ReplayFast.packedGroup 6 0x219c64e435386a60fa2486c487215205e241fc631107d06be0d781d887c710c41f1490b8c6a198a484c5bb07d9241e0d581d890af197442b490581ca23ac0728b27055627fa411d271054e2e72400c8231001239e40a8a0681a33e6406888e706f639ea475c2b311d5240e59482b1140923964728f2c91d323a44818bd51449240e2088417143d24065c28411171520465868bb309b22ec2407c80f10220e141c58ee28a0b12bc28286310a5d23fe286837091fb0fa41f68d7b0856495a47dd2e7020b041408081d891b323649878b5d09ae2d7a47cc2a1148523de10f82a3168123d68048789230523ce5308c6d082a31fa478cb1b24fe27f2403c5b3273d1436286880691df1aec41a410981fa0422476cb87161e0ab450e48eb855228a2474cbab143610545d948e79f3239da472c8e51f3e0cb47d148e586660ce47cb486591be2192471d2db27aa07ba2ecc5d90ad123865a48b5f082e281a46fc48708fe13ca448c037112123765e08a1d082a2ee23ecc7d91fb51a76244869c91b740641d8437986f22c0426e8a9891b32d2462484d9188d235e845849891ab077444448d396be281c20a8b5691a3123c9e448cf87da0fa422683cc919713644ea48c9977e2c3c26c8bc0918f128468d82fc918b23144638f3f07063952463c37b06fe397a462ce591e720e247aa482785ea209a005c33300151fa695d8b9281e300d407844c78882131a3d8c447229513be01b84ee8a33123c28c454f8a9e1ec2339c3470ce50d361a6939a837b0d443f44145828a4b92031c0630379230e26681ee809b1b94026400b893e002a460c669220122fe2ed8f58917b004482944e1803a1382052c0a1014a1a5a076c0ed050922ee1518b38909b076c426449785364af424b443d887a0f3c21d48b995b6111c62e481f86e20dcc24386078032080a274cca319222fa494f8c3c89cb4af4303435d9296241440f418d831a07620c5c4e509d20d7207fc021031603fa45bcb2b16c22ce45a281c116bd22d670f838b1c5122ce59e8b75165e2dcc0e08b4690cf111c57a44e189c2219a416c82d03dd22c60538372915f018410142f3975e0bcc51048ad8c1a07ba179c41317a1049670782f31ec10476092811d005522ae22683709153182c3e048a78f723f3c86248a5a0f6387a451c6a727ed227e24c820088d3121c24785dd08d122165de8b81162e2e645e3888517ad20e68098838913b11541b9489b9ee6083470f47bb839a02ac24b418d831a1eea3b4c0d50ed11fb62fb87ec912f2dac2218a96912b182c6624893888e2a5a445c4a11115224601c8e408fb305143ec431ba47e0bbc2eb831a911f082c778488d81f2040c1f4488ba28a137a431c8630be1221e249802b01f205b2317d32f05720824317932a83cf079c2c184bd897a428a442c35b0231220e25983069103083c43fcf6d1cc208c4785487d84520534386487b9ec2083c707485f845608a423f885e90f305042ee46c38a26060c36182c302d521de20183e890eb13042ee46c3845608a424392c68a57479c36192fc818b14a429580c5107d141e31b85070a6921ce9f883a090e31b8c8d1486f9016432240cc1d302d9205e40c881690db02949394869932201bc5a848678a2e0bba3ecc3c70811185e3ec917e8c27185c30986a490cb12a429847d98fb24242431c04102e1218604f83a08b231b6c2c883e890bf004418347c98f9207ba42ec65d0bf5216e2619358905f07bc234882e90b3184c16448578cae215a3fdc7fb0e19212e282852e8a27144c42548578a2e202a3cdc1010f9d186630c879a90ab00ec93b82e090a712ec25c8f7490a320ec35d40c38dc6030a0a6c01902991c760d586e30e3a003c05f484f80620ca2426c10d0f55212e162822a9093150c1bb48479d6217a475a484580620c9a421c06103fd210631c81ee907f202c0f7483b8cae0b0414d48319e6a3c441398ec6867b20c4993833d260d20e60d787a2906f47bc960483589320812419c1dd131920c67448e93066e37ca417c61305dd20b689385d705dd20a633286a2904f208c92748259d9e4abc7b246ad8d5a3a241998e928d5b0ce4356482390463cdc1998f4090470ce41968f4c86370c6c2684821830641d240ec22f090e200a3f8c7f11c02056c71b481b9ef63fa240cce431bda056c6fb48179c8637c2409ce7f0bce3a0a408cee51dcd203e7228e4b06fa391a406c1830649202e2ec85d505dd088611c802704420b0c24981d8901347344b348078a2207ba402c22305b5200e24785dc90033d8479e832f1e951ffe19f83331be90536010814c8ffb39740ad8e408ff70b0c0ec47f98c6e07ba202c06308091fde05a80b312e91fd675892c91d1d1fce9948e828fe305840ab8ee8835b06b40ec47ed829a07623f4c4b1235d1f9e25885308fcb010c05f47e3830207623f0c0fd00551f7e249816c8fbb0f5420447dba7f203923ecc6370cc51de630884348ec31d843bc448b891610223ebd36f08311f563a6841883ab19440ea47d38ca217ea3e8c0a701461a5a3e7c59704cd1f36219861a8f9718340c847c98c22075a3e3ce531e5e066476347c59cae3d3c1188f028f873c2472f82311ed11f069568bae830f062c0c3802a8f7f17ec2e58266880b101489f47bd80821e5e0b486e30f2e02f40d285f68f77029c1bb47b9827e) (ReplayFast.packedGroup 6 0xb9e6118c270a3e26b403685331c5107ce7fd924b24c904260a2810903cb13b449f4109828a07cc0848e09010a093c20e93e9213e4c7c79893bd0abe17f436d823f11de3fec77f801b21a63c9c0f283d504ce12cc17384b91e563c4431286ed07e2161c27d871314e6135423d441d8bea13ac2d9884b14fa4d74540410983e60514450885d0bfe13ac7048f35010a093c35d81ef0c4a107476382731e221f3c1a78108883b3cd442e88a103de173c27d86bb0bbe0cac30c83dd07a63c9479584a71b6a1604385876b0e9a167c20e861d1e4e20847fd81b5100a092a30cc8a110ba1aec2ff86191dde23bc33881a700c107ce0a283f7114221742ff84eb1c121cb4042824f0d7607bc2e781f30c4918663628f3483e713ec0368f350fde27743f589b70c320f741e98f251e56129c6da858107e21c1479386bd1ff607cc7774619936e3cbc4888f1104a626f416782cd0446279c4bd8619088a2782362c911097b3c442c184bc8b733c9c3628f2a897b078c1a783491e4a3c9c17284a7097a36d2297cc790a663cca1fbc1450e5a0fdc9f4909f263e23bc1f090d287ef051427585f50b66212c1e2cc791e6505161e28903078a2c5c1e28b8d028a0f142978f2d126e0fdc490452f828a0f1450d82ad1e5905161e282f30b9e4e941e282f30b9e14bc0a2457198f238a2297c5fb0b6e0f4449785b512564c7a1e2c3c5165e14bc1e2931110d214bc49683c58ae214bc1e287db01ca3cb426784dd0b724d6c4a345b981ca1f6c27b93e6878b14bc1e2891d1e590f1629785b9078a24ca2dcc52f0ae2133c2dc8a55122615ec9ef491394aa133c27b93de8b7314bc26785b88c671cb498f83d3125d15c629785712622253479645718a5e05142b884cf0c661f6c49e857b129118ce10f84cf055e0a8452186331226383a319d28b15ed15c629781451e5a2bdc1ae83d1125e4c7c27b9357279a43c425585710c6620b2297c931165e24a42978931127721744508a0d05461aec59e4931925214bc498885d114228cc15386bb17e124c6494885d114214bc492c6bb124924a6498852f279e24a4597852f12624f3c48b8929925224da498cbfd169a2504297cf2d12662d3429785ff0b7215ec04285ff11be294c2fd862509523ccc2908a4a8b7324ec704452f828a14bc98f83df00be25120a2c1450b72240e8c088f11e5916e648181450b7224c44a183c512922536597894b941a0ac45b94949a63e24f412686a7012a12cc2b9857920421b6c78385c10c6a0b3c0f78207052a1c32498c9430b7224c24a1c1451286133e267821f14aa0abc5154943920605142dc8f2d15ee4c4498f892f07b2017c528492fa05a3fec2038409099a492a2dcc51b028b24bc5d781451e5a24bc5a685b912064c7c497814512862516515909f27d217f436d86bb11de12642e78a3904023fec00d8a4d047e3c9c97383f11e223cac12983cd0c32291a4a1c1451c1224bc49dc06d138916e64978145120614be2bd8f2d095613cc297893b0b72294c28f85b314ad16e62618f270e5a250c1ec85b91e55250e26183d90b6914be2978b4f0b664d745a9492f828a24bc498c9311e5924be796892f1c1124fe98f909f277a093444f41459206051449f8943126f251449b49478af638d24a2c93d128a4c7c9f4909f09321aec7fd8201012a08fc2bc84b320423c1a4a2c57b127924fe49f814512872ff44a0c2ad14a124fe0a293cf125324fc9de85fd0b9e24a249fd3bd124924f6707820f04123d8477984ab0d7d24ee25585f51fb213cc0f784c50a0a4caa0a2c145169924de8c38e0e828b051449b8a0c9273147c2b149379c1e01bc4c649358a3e0f940fed0850ac505164818b4d165e245c00e8b2f141a17d4255841305462d9c59e85ab028a4ea481a914d03fa14dc929882f09e514be25788df0b6614ba48bca0d05464ef459e49039206245c7964149a75207fc353820102924d6248bc917120624b470489331392146c9ef49339c1224bc498ce09067e3cc2496d3111e59240e48b83c51206087c48e80e512ba28ac26e80710a3638d248ec21f055e383c52a891380e225aa481c917078a24b448b83c510d3383c50682b110d123c6478821f144a0abc50a44cf92062d421e2caf726221f6c489821f05420abc52192e3206a052c816914d099e0f143ce92791f9e0a3a48bc9171e5a17fc42e891d122e228432185ff12623cd47048f2f1e66188c4e5892f8af624ba498cb4d1142190c506898d16ea01bc7158e250c4638a2497c33b066a3c9479384ad1257130c27949178bfe217448e89171142190c495892d1ec6383c9ad8f651ebe188c601492d93022ca44ff806f1c1d24ae4508643122e3d8c49582ad1c1e3d947af862312da01c452b492b9ec6228442e89190d76249c5098523140d249e1518b3c923b15dc48e491790ba22844938b2f0bf61aec2e78917125328cc20982a717dd249e42e88a10bf61aec2e78925169a283420982a3167524961568923854228fa48cc6bb1232248649082ad0542285a490c9fd05462c221dcc3b91c1d247e48f82a32309247e59f851f1685247646f84a90a5e13cc26087f89233285458382a71705245e5f58a2b054e2ca248ac10504d105fe0bf922a92272bdc98887db275223e610f82af11f124463e7905501fa0f9a487c57b0bfd10c621883e690cf)) (q (ReplayFast.packedGroup 6 0x2d6c94980b30a42158c3c3869301d2031c1d082d520c6030474240d181a2038c4788f2d031e05141d282d301a2038c58b8fdb263e093449793a9078622120f2d3a92149038e0f280e305e23cb423d82af14650bc60f28a0c81c7063c06882f108f6093424182af11d64ea40714483a6722cbc9d4823488f703440f28a7e85e3063c0f282f087ef204c74342f192ce297c0598e530af20304799852303ef0b6454041e581a2079410f8b7305622cba0f2cf2d031e034417881f707ee0b4c06881e5263e24bc9ef83d900bd07de1fb841505a6063c00e80d1028a4ce4949898d074a2d6c5b180b3019a03a4347868b0de21cac23d832b06120d5c6b1830106062cf41b78ca716d636f40fb447b982e093459143f785a60fdc0c780d1028a079498f8e0900be24bc03683d706ae0c6420085790c660f0c47f879513a90fde0688b7285e3087c99c8b2f046a09349d442d38af6063a0f2d33921ca20220e8cff31779063e0c78a21031e2f6c0e880d1031e23c458b8bdd09b2079471341d1831e2f6c068818f11e23cb40c781d11719094e1c58e5283a3063c0688bdd1fb605144788b170d3a267403681df11122f1c18c9337069e1f641338b99177a185c70e8253116a38a45d08df120fa0b4c060418f83a2063c519425785b203020c7c1d1184603440e880e5031e136410f8f3101a2063c0e8821f135a01b430b8c090a4238a20e8c18f01a2074412b821f055e2a0a12bc1d114fa063c0e88e0900da278a0e8c0d1031e0744157821f14fd07460c781d101a20bc426c8f3107ee0b6430b8f330a422584060825713dd0fde0c782f109b23cc40e880d122fe3ccc9ae852114c90bc60e880d114fd0746068818f03a213647988e0900da185c799852113a109ee18c83b083a3382406890b2831f2cbc068894b1e5a0344597894b01a22cbc99c8145031e4cdc6b18309267240d41288b73141a2dc45b1853f0cd2263494987b50e5e1cd439586eb0d2a1df4804856702b2179c13d418f831e03445978a0d16e2074416c85af152e04345ad8521016a423c77088371d0907465b88b730cd228342cd8b7511661bec28f8e29059a056454b850316b5063e0688b2f16e6283459e81d105b22a5c08682cf168e094c0c7915283a314cc0e84235846a28441528a00846b0ac447b41fb921641b20e8cb7109062dd428f8fb682134ef47fd40d182122cbc0e880d10212245c79640d182122cbc0848b17028a04240fd93490ba20fdc0848a0d03f604240e885ff0b662dd44c680d116b6148c0598e2905e23a12068c109131a07442ff81450b6e00749a485cd03aa172c285938d16b602cc0688e1b102e09340608b23059a085c5a340d187be0f848f680d083f704240e885ff0b66245c084853316ea4d745b841d182122cbc23d823503f6051408481d10b66051408481fb046a11ec0e88a0d0bea13ac276884b09ce135495e850501123c1c70791ed261914162fa92bd09d613b442586592632163c352850f1e0e1ba40bf87f089ab247c7b141d189da228442e86bb09aa0b641678265104a19c49aa81d11679135648f85331ec511ee11a8f2c88db090c969423582122cbc11a810908da16cc49d446d846a07ec0a284ed09d6042449d85f5109628340b084ed16e22dd4213c51f1c250fde4938a0c85e305648f68ee0846b08d42d98109028a13b45b88a0d046a17d40fd84e709d6212c5ba851f1c52056477083df1f6621ac1ec86511f5e14343bc8fab08462daa11ac109165e05142fd81090b9e228442e86bb03f608d45ad84ed09a62dc459e8b670a42158c3c086f125a20b3c5a34235821217ec2e78b75028a228442e86bb03f613b42698b71167a2d9c49c87810de24b445a382cd16ea2dc428f898d018214cc5ad80b31d0907ee0848b16838714745874109828a04240fd85ff27d2427c796931f12324ef47fd8357127e20d40e1824e83f7042479681fb046a248c5194235855a0fda0fdc109046a051479683b903d2139c27684eb0ba217ec12781fb048e08fc12288ef08da1b6c30985051ec63c1c70791ed122a3b3c9868f1b04de0bc211ac109046a3cb20f9c58f0a6d042608481f30bfe4fa484f89190b6624fc29741f383e6042411acb8d055a28820f9c1f30bea051408485b309d613b44258a21133a01b42b841f38212228442e89191c1228840f2c06d1339050e63c932a821305140f28109028a050c2ff909f277a17f42e6931f1ff620d410083570387006411f85b30fca14cc0b3c8810571050e0a1810908f6050c51984d50b6604240ad81610286051426a8c23084e17d4275884b02ce196498c858f0d4a143c15c86e900bd059e21384e709d611ac30881d502ce26b415c8c27183a199c28f86a31c0206c4561414389aa17d40a284e709d6042415082ad0286189c2d98a411096291428f932b1ff642940f982451e9e091c51e87c907e23d6a0a1c109055a13542fa814509ce13ac21386190b5219142d886bb0a6e4c6416783ff046a050c0e14619884e051427586190cb24c642c78537049d18662cd84d308d6180430c46c58a3e299211ac23500364b0a30cca7d126a2a0226ac1091142217435d892508f728cc1fbc2a717e10b9e1ec902c821305140f2810914660fdc173441d9856148c60542e78212051451985ff09da0b9c16c8ac3135a01b405780c11be1) (ReplayFast.packedGroup 6 0x3440dd82f307f646020ddc34f003e03440f281bb07f60bca0ddc1e50af6007c08880d10376141400f80d1162e4cac2dd885d11421aec2878a23177a14be28e82d7144d143e1538b988377079400f850f03762c5a287c57b003e04440688505818e140a1f1c01900c20dcc21783e28a0716ec42e88a109ce13ac47781d50d76006c28b83b106d60b9a0ddc01f01a24cac45281bb1ca60e2c5de41e58af6007c27b8fdb162e140c1a48d6303c9140e00f8fdb07de15ec27b832b162e03441a487d91ac6140c49783c305cd140e99588a5094a38247778f270066478c82841e5904628941548a1682bf198c177412587723cb200fc0d1024a04240688503018e007c78380d10a0607942dd815e8a07034400f81250a050e761ce85cf10890796068812502120792274d213256e092a241c0b5016625ba12bc2570a6510f6241843d1c31079600f80d103ca0c6c09284e883cb049430b8125003e03440f28f070a0a140e79683b909d30b5c0bf8f6286df155c1b7412581a204942bd86828907082c1048e34887b083c1048f78884b0aac59c4125803e034409280c703ca15e4783431b90f63cb2092c01f01a20c6c0f2824d05aa109409285790ae63c1c28982cb03de1c3420292e0824b04944c28a8f015e3972212c24d0aee4d5c2128f0686df037c125431b83ca0c6c00f80d11e5a0ee412682d50af20e94783900f0a260b2c16b8b5b0e1a073421e8461112e3d7a18dc57b003e034479683b906ae15e40dd8f07238222645ad4303854e30c200fc5030906007c068830326724c7c0f280c70b410c0e281801f03ca143c181892f063615e40b383d70a5d0c6e11f93a9084d0c0e00f85790906140c98f80d10ac204b428783e107ba0f5c0f2801f0ae24c441d28b5b06060c0400e857306860c6c1b7848b080e089411390bd16e6225c7bd852309d11586281931f0a5d143e0f285030906007c06885610a1e169c13e90348b4f140c24185a7003d143e00f84830a0607942b085a9275209142a6814b0bb6143c1f68841035e3f122d4c1e5003e120c28185610b4f109c7fd8357262216862bc816685cf0b5c173416782ce4cba2b0d31f26220d5c18c85790ac215c699782b902c228322b0cb5b201e38b2297c72d1419143e9cc80d08a0b08fc6668019031d140e2bd801e89ab0d5c1d28328890703442dd890f003d0b9e16582d505cd11ee2f585ed1edd109e11f91de878b07bc0c185dc85cf0b9c178c01903220182173c205211620d2124c2490bd64c8c70a40738b2e01ca124c26d018e0924135c20920f63bb49138efa804b39940128f0e8493382c6f78e152662381a103ca5309b229520f2c0d103770b5406041a1895613c20afc8a110ba0b548e288ee81b706c406040c7847e0b2c05ec513040e4b1412481ef052a1fea039c6bb00d70414135401f818e034400f806b00e6057c05e8a7d14fe136416b80db1ed902f61598161194a0b5c05e418f859608a20afc47b00e60f120a1c63d0a6504be03681df1111042616b853281771c2c2f387d480d7031c084801f00d612ac861932b017631e206dca7d0a3e2a0205dc06b0b7e0342035c109003e01ac53e8a7f08f62a0428f80bb0bd63dc205dc0c7021201ac53e847b1502147c9958143003e13dc19593b509a603440c787050e1640443a6841b07de02ec1f4828507da48dc2158a5f24de3fca05dca7d1502147c085812f025a27d40a282cb14921e6406d932f1efa11148dd8fab013e02ea035c47b0212007c063806b0566058465280bd884e32a2035c47b0286042400f84d3018e034402f812f025a09f4035903518f24cac0f29355047e006405e932e80d704b408592eb02be147c035841515ea05148ea415f9952105464e41438212007c06384ad2186050a084c617003f034400f868281db042498f40db8cce147c98181dd12cd007e23d801f150229f428f84d3018e034403980db01da057c484843f0ac61dfc3bd819f059629220afc4ad0d7e4caa076ca5101a216ec42e88a114fa147c269810b025a27d499584c509e612b42b187870d6a1a4c35d8ffb03763fdc4b340db80e611ec00f8a8114fa031c273815f1502147c06885bb26560a1442e88a10bf6165c2e888ef01da429492580db03b1057e53e84d301a2042c09689f514be0516333851f016a111c0d086b30d6a1e0c3d491470ac101ce23d8532803f031c06882f105ae007a035ce2900e601ac173401f91be007c63c81451c5201cc0af815918b2311462e8ee10cce04b456d88b926060b2c61c447b85ae0342178c0d105ae0bc21a2c5a708ea1682178c0d10b76031c10c853318f216ec2ef81450a6631e41958e2900d60564770812d05ce0d141eb83dd1f4a3ebc7d983f110ce31aa173cfb704da3e84824858304fa3e0a0c7ce291f6e36d47d040c7818e4ce45b98a0d031e0bc42f585ed055605840ad8dff167a0b9c71e42f181a20b5c0c78b71018e2dcc3348a0d01a22dd428f8b5b0a663dec714859b02b2140c770812d152d0b4e8c186090f69063e50680c72672034416b8b7116e645fc5ba851f1e6617ac15581610fe22cf41738e3e828b058470940c781a21a0c26980c7141a05845ad8b710a42263405994030ac5038e28f86670d45031e0688683018e03445a68a0d08260fec5b340c781a20d244c6801d07620fd42698a0d16e2))))) (q (q (q (q (ReplayFast.packedGroup 6 0xee44ae43c592be0ee60598e52872b292c0878a2c86e307ec1948371072a38b440a80c7263e2d2497f8b5e872b38b4525896113de02bc19e437191ca3fcc56f8e5283f7007c2bd84f721620d3c19481fb1e0e44cc238932f0572058427b832b08b6113414990c30c5e282c507895913d2038c50942938066058424d84ab05fa1c2c3a6841f0bd600920fdc01f0af613dc858824f069e0e8c194823f201e0a4c0fd88990772261c503805f1cba06d40578a9083f7007c238857b003e093c12190b10d3a4ed422681fb26a207ba0fdc01f0af613dc858845b0526093c12093b510da07641d1900f047e085421f834f06561a7419484c109e212ac4468e2d06e207ec467437186e221da0fdc8f311a64cac0fd821f0d890dc62ed8e2d06e20b2c0fd817f16c22a445a283951ff10dc640a89051d2228ea149c01f08e215ec00f824f048642c434e93b506e213c414981ef058a113484442938af6007c9da869d09ee0d248588f2d069e0dc427884ab049e090443681d9047e22341e2814b0526233c1e98504878b15ec27b834f003e093c12093b50d3a0d248588f2d06e213c4255888d10da0764121823f10ea100c1e286ef0a090f1615e850486e3198c162844d0c350ca600f8179a4de42c2042d31f047e059a00fc01f02de04f4830808502f205c400e83290bfe4fa484f863d095e1b6c0f780ff0a161892194c32906e2007c127816f027a41840428637106a182c856854509d211f42ee85b90ff10dc6194853301090ca62bc8085803e3f44194824f02f202142ff85b3003e05e404293e9215a4254830909f0cfe092c2978170810b021458b8371003e418404283c505ae030499784d5965e13545b943c5810a2dcc194837102f202140608f07265e17b40bf8f6c86e3007c0f583710c1641841948179215a02141e28170892b17742d443c5849e090c1d8852f05ae0b3c8509019078a2dcc24a8618878b18d436d83c4892b3314597834309aa125230cd3e71e5914be094812704420b6a26ac2a516790dc604e88628653007c0b881230652152c0bc801f02e2425430c83710bfe427c35d8fa705920a0c2d982da86e3186426a852f010a0dc400f46198652007c26a854b215a09342d4816f27a6185e20283a089ab0e94194c32902f2007c2fe85cf0b9a17fc0b8816f027a13541d64561844e0b6a26ac3e109a90ca600f817102460ca224acff316b50ca62978085003e12542b9832906e32c5c44a8f06865302140bc852f003e4184305816f02e242541948357003a011414585610a1a0dc22b0c1290f360f741f08657217a0b244594329827a00740318329090e0dc60948370892b09342b983ad003e05bc28981ef00c608540b88179010a42541ab83d707ba10e424a44bfa15a093c2ab816f27b6092a135cf0705720cd43e2417984d615ec2b0801f215a0074127906102de04f49aa81790496217425f8650811307ac044449596462d6c5b1849516d509ae2bd83b5003e15ec0b78561049e08fc0f5826b02e1184632b85cb09c103fe094812301fe151a304cb1b16120a9458345618af615842f8c24f0b73155c1d845618ac2007c830816f027a4d542bd90ad0496093a1b8c12705160dc482c88ad05b516a628981ee8ac315ec00f817102de04f412784f706924ecc2b0854681a32d4459b82a516510216042801f212a4184068909f0cfe4c7a2d3c4c31089168693a87428b1b21742558fd881a303449e743b38962415a042c0850b1a034400f909520c205bc09e82490b42109c7fd88432496091c26683b30ff247821d9c31b1152059c431809f20320eca2d0d31f0b1b034428d41f383e62172068c01f02de04f4068858d27d2427c477931e84d7139c2758570841308241358efb04e23bb22c6c0d1003e05bc09e906126aa13b412784eb09ce02140b781710ae304f40e981d50a8e1544180c2250495034600f816f027a41840b880d10252048c5c6850f0ae2092498f87b324960c041ee84870a6203047998f2f177a0e347294571869e007c0b880d1025241845c6850f02de04f49aa81110a8e15ec30b932b114a14bc729879f0e0a40341278239069236e477f85618152236a297c01f02e2048c060450f855e0a845ce40d181a2007c0b8906102de04f41248085212a4c7c21387b31ff6492c4218045090e17c43f38167013e236a124c24d03fe4c7a0fdc62f04fa0922068c57b01a20d240fd45059dde38242dc8f1083f7007c30b816f027a41849aa8171049e1a7409181fb0a0a0ec406085432032481c3174505810a05bc09e81710a8e048c0e9906125ae092c32c80ff81fe0b6a0fdc1fb21cd0346996801f81a2007c58b43c78aae4064084c0df0b1903460688109063509ee4ad82b31341079651182b317c1034608480d10d06007c0688fdb02122c5c98f892f07860f1c0f2918104f60b9c1a18d6284f709ec1ab450394360acc5d941e583ca042400f831b162d079608480d10d060792106d2ef05f2226c45a838b041a3dda0f2c01f02122ef44ce8b171fb6034412682d50292030417c812581622ac2084c12501a215dc08441bb9c463e6c0368998824b4f3c0688125018e06ec276801f0222140a0ddc01f162e06ec2bd81e51e590bce5e082b3143907967b1801f01a2079415989a100da383a0f2ca230a5e2872092c1bb003e049458b41bb803e) (ReplayFast.packedGroup 6 0x88c858824f075e079c0b884bf036a0ee20f3c08501d2007c2bd88df02f2011408891871c4637c470f88b5174e287419684131c422ee426185cf0fa5040e5da8bad17622ea45ca84630c06199c29f82df202903a628d8085869e021206ec0e901622a22042c0450222021427684e709d6093c06e817102de4f642b840dd803e11c404284eb008a044400f81e70bf618942e885cf10ba228427683a302f242c426980dd05f6246416a82cb02060a4c716410390ba2284081880f0a2e22640ad821512b6289c4f587b114310bee02284d3003e021427683a301ba079c0bc8ff3003e17ec2e885cf074642c40818293889a4834458837300321c6a081c5fb0b9e172c858844d241a040a0f9c0b1102d079e27683a302f242c4127811109a618fc06e8e2d216218fc2fa83a309d6139c3b1900f11c623fc286846b014e446c35282b703e6216416d40dd933228745878bbf176e2f0c03681df0a7e033433390f8810b007c1d183a90d3a093c8588179010a42540b890ad02de1ee40da813d26aa11c406e412f97822c3c1548b9681bb42b40b8824f008a044406e824b0cb203fa06ed0ad02e20ee400f4085803e42c421f93b5008a021425580d101ba23c416a82cb03760b5c09741bb915642c2097c053113217ac5128be113422f946558ab5174a077c0ad86672605037685888ab1fe503464cc8a1d17822c3c5df812f176d021600f90b1276a011427890c3257213043318841010a092c3d781d310b6037406888f081bb01147f98a1d161e23740dd4085a1620b1404240d185960216226908a80bf07ec00f40498c7614ca022c01f03f6007c02281e70bfe0824024801f008a05c485881e7022901261498329008a007c0f385fd0b9e173484f93e90bfe4ef402490b107be18fc04280d11c220c9c20283211ff60e7406e81af049e092c10a82c300be280c5038a1312b21ec44f4408583ce021412742938652011400f81e70bfa173c2e68049074e0c8470885ff216224fc1ef8a0516922614059881683cf007c0f3817121620f7400f847103ce05c400f90b1036a15ec85690950f7205bc09e93550092182c2d3810b09a616849958e2f16922d3c547814516a5079e024801f008a079c135c4ad0af60fe446f86250bf608261ed90b083cf012400f857b0b5a237c0bc90b109a601140f385fb0b9e1744104822308e2040c08581b5029a0ae48998f0702c20cec4f68a4b14a6051452b414d90da076438d814d251219c2081c10307d1088e12780df04f1040e08188ce841317ec2e885cf0b9a22840bc90b1265e4364436839d03b205341168279203211341bb41e78092011400f857b0b1a05e485885f5095611ac1ef84f3098a130c039826b0c5e034602f8a0480e70b142d490a1203209e2024c045003e01240bc83a9049e02142ff90b107b617fc31f83a9074617f42e6855f27d24ef41ab806320ea4f847fd81af03b2092c00c801b06e20b0c0c8842f1c590126024804509da093c27584e702de4f640b8801d0ae1012600f804509da093c0bc80d103ce012415c8f0702c2281c4ac8a0f01661484731404983ce007c02284ed049e03441a4834f02f2139c275801d047e090c12080890bf62284312822300e611c482d839502fe37ec6798ea11d7e3a5473480491ce5079e00f804509da093c068834f074605e485884eb003a079c31782470526416c10442938bf6228431288ef07c6145a104c63f08d6184c2dd82da83cf0d241a783a302f2139c275801d0656177c807823f048609049958e2d0112174c2fd88a10c4a13ec11180730412382c6f78e151c06383470382e5006e079c17d40d182f2139c275801d1e5a4cbc11f8243048202242fd88a10c4a13ec11180731c123cd425e8eee80f30ea406091130a65011600f81fb065201e4856816f027a42543dc81710c160de415c932f1e0e0a4c28d816701a209ac19d832727ae44cc24680450515034609480d0852701e40b8832906f2007c856816f027a42543dc860b0752093c85883dd06563c1c99782b90f6644cc1258e4905264ae21bcc079003e42b41bc90950f72109c0b8931f0936133c85881b50805133e0b8801f216206d421f8215074e093436184cf07ba3842267ca8f130a2d2c5a48b1f0d0208ee36e823a893701e4856801f02e242c40da83a90807093c1dcc4710a5d0de603c8171003e42c40da90ad212a1ee4305857b0d3a21d41278243108214ba03cc01f00f207ee82290b0821f0aa451d407983f60ca400f807902ce0ae49978f0702c228442f68f6d140e148c50991130906398203cc1fb00f20c6c194801f021e11c482d817f1d663f9c1ca88d9016a0de454743958746120c1b8410f803e0e9c80783a903f601e418d832921620934361810f07ba0f6c02f86191421043e04a8899169101e608781fb0652007c858847120b601e41ee83db0e5a0e54042931f0a26031c1e282c305b50e560bf8f7b142101e600f90b1089a481c82d8471021e07ec194839500f20ee21e2c499115d01e61278085047e05fc47084831d7639a46fd80791d290ee67f988d91e610e5600f90b1089a481c82d8471021e07ec19483a3049e0214716837196aa2a444c38b61281e2d72087c01f074e403c82d83a903f60ca4858824d0d860dc442f83dd07b60b2c15e872d072a0ee4267810f08f603921dcc3c5021e)) (q (ReplayFast.packedGroup 6 0x7e2111c22310ad169e6018bff0a3a2fda11cc2bd0809009e11c802705a20c0415b4433852e1764864432783060c9a053c0a7086650aa2d0c09106cd0196997887f041618b2015c1e900ca00aa219c43306ed167e86289b10b26229a0e0c1c1160d15c613a91da81bb15c440892a901b910be21788b08b2b124c2a3816c8a7b48c48fe85d72135127e24f853c8b1b12747b684a31edd127624f849d1ee112f65eb84bd177914ee29d8c08845f4644850822f0c2a10d22b8cb1b25522c3229ec5e70b3d14ee5618443183914be5ad851d16e91496120822081ab402407580d516fd145e25082f68a1f0ea429940d5819603544cd41c196162c7458481c11635142e5878b0516162c4494f8b1487c70be41f1882c8a0b11942338c8685cf15a4173919a8a07224c5ba4395872a2b9c57f844115f1132610084c92116230a279d16919510296052854689e3074c3db816c83ab18942fe84e703a90e768e2839c8603035c18044e9887e1e8a0f6c1ed0fc1013601c804c83eb09cc0fa44d183ba2b1a0d5c1ab10710bfe0ee82fe899f14ec29e86bc898302bc56144bf80223652236c46d03dd12f62218ab08213155c084449b81622c3a246d09706ae464c4274483815e2e1a21ec0b312e510b67978f250712394a212cafd08863282209c349074110160828262872b4b741ca440380b20aea0ffcffb203207fa1fcc1a70bed0f8e2ca8406873b00748f7864c872b31f42218ca2824318c40904379953602c44c8437191a24784257938d257e0e820ffc6a703fe132402e83a081b3036433b41498d0a05220d4c1a903b10cf633190908653235c101432389b2158a083c10726650c8605880e6863714fc8f842fba02e4bf217cc6570cba20b2179c36f1ff640620c6c50907360632178c9e501622bf2149c2010932183c14942e788fa121c244923b10dd0a4e10081ff1086126400c801b0f9509ee5c38bc105622872135c1a7212d0496092899c849327440578ae6846b17ac2f68ebc84470dac405420d98f6104463541f381421d3a0f3c6090a1e03941548b8283cb03f437341af835e2b7a0e1cb5f084a281a0d7c7f7251905261cd81d8825f1734308411189062a4405789868207143483340ff81322182076c38b006e1492074c1d30f75017e02f80e907120e2c7d940e99d0a0e1c74040d1902a239c51682af14c50216268882e808b011447c890480e70bcc58740638c823a9a02fcfa11f3a0e3473b4045846a241200fc05f00c601cc02285ff0412007a022c085008902561ee90b0808b018c039801f216208241ee8171012a018c00f90b107ba05c40398045263e0c6c47483cf125d02560228b1b008a2c348c389fd082e388c9658e38810b007c1d4806321620e8c04283dd02e1021600f81792162018c02280d1010a25fc4fe8045003e0f7482d80fe810b0114068824f003e42c421f8179010a23c416a82d7059603a2042c07300c64c7c18d801f02f242c47998e53070a02541ed8471089a32ac04288ff06e60a543924095812a42c2054c01b05e102561ed8471089a32ac04292a706e6006441a40859f52179c7d64063810a01cc0318171003e04548584063812a093c00f8179010a42b484a87b90c16018c0398045075e155c054812f01da2c3458d8b13255210447e640ed82e2007c85890ad01f242543dc860b008a4c7c18d850f0cfe3fec1d0842d05ce240407240a9810a05c400f90b1036a05e40318073008a02a4586897f161e2a2405887f28153021400f90b1215a42543dc8063012a01cc98f8f330cfe3fec31c88e50e890216039809500c6007c0bc8045049e461c1d780850aae02a4022807300c6461c042801f216210fc04a88f120b6116422682cb01da2c644bf89fd161e2c7458a8a8903be147433393ec81db03a417940dd89b62f82031c01f00e60e8c1ab8095049e42c406e860b212a05c4856816f21a200c40da806325d22104297824a81bb007c039809502f242c412783a306ae011406e85ff213e17f42af83df1042018c07681af12fe27f458780ff83e62a2206ec01f012a42c421f81790746011406880dd11e20b5416b82cb01d22c644bf89fd16362a2458e8b0b03be1994058916a81d3079413d80e9056601b455a8cab016237ea074c9eb144e28640ee80b125e50376022801f00e602541d180d102f20d5c7f9835901d2083458c897f13fa2c445fa81df019a1cd434a905b01b903a69d590d10786100447f4095803e011403983a9012a05c485690950f7242c40b7813d074e182c1919241049206d4586897f161e2a24058833c812b011400f80730752461c12681790ae6021404a80a98bfe427c2dd8918812b007c1d4804511e20b54054809501d225fc4fe8b0f16362a2420b80b10fe9025602286a7029223a404a40e9808a09ec17c843d12c64ea40978823016227aa054c503161902167138e1f1c4637c419c88b5174d01ce042801f01d209ac00f80e9010a15ec2c690b100e605c41ef85fb0b8622840b7813d0c1642542d382230f7216b4022811109a64bec238854701fe02a41d08102829b2c640e18b1c80e7079c042801f0af603a40228073049d040e93a810280e742c4226905b0af6088c2c685ad11be044403985fb114222342e785d11232233c173814d049501ce2fa865108d6131426180730495079e042801f0af6) (ReplayFast.packedGroup 6 0xaec31c931d059a053c2ef93490bfe427c2e585cd0ea646a437b8037019d1d4e9e8832b0116064c30886b5270e16dc2704611815a019430845a580fa01ec2aa87de86070aec45e8303059a0b5481f822900ca23b2181d03f04a5043e18182b3021d0c0e1818a6285770d4433991af0576416c23f80550bee3fd42d2441d8fd210745c7474f9e4a0e2c79947458bda4cba081d067090e419c401810283532074236413d85e624341bb400f803a003c00c813d03521f7a129c2530c7112361d18349069612323a1c51f01ce1a34397c6d1046d1cb61db93008e57172c2fd410982821f8c084860a8e4b0d5400f44d182ee134238dc1ef0c1a23fa37fc6671665018603088348d8f39b47418e7d1cf21b1c73346f99c8208c476144239e523cac2118f2e8def1ad472946398c723d02129c2530d6a0e2c378cf6d04163be235ace6104163932129c2531e6518661a8801e8b8f2ec40578adc84d7171c2e886b50c3209ac8c782da8c3304fc86586590c3244e2135d33b0d761264123856904d60f1235ac13f2676432c15f883b03b2126402e461990a207922e3c13f2339125e0f98886801b04fc00642618026098424b4431807e0d448da93d10d9211fc25983770d0a10c22d2c3ad05de0e8227ec63b2371110e08386e2849309245de430d8a121ad2146c23f0a2615441e241638886058a0fac47b0c31072e87183391add065633185fc822f09f47e7408d80720b942c180f3071616943cf830d022e188430f87050e16076c0ca86e10ed61d4c12d91a1026a44442e386f90dfa1bdc37881cb0ece0a3404684fd03e91bee4e988cb130d1bb620a867a8dc7142490845a58946169486e879e868f016c1a380828b534b142d446a58aca147c33390be84bf122412f82048c6f09fc929412d8f7a04b20fecf5707023d9c7ab838524de3982061c3510d4a0f3ca0380c303f906760a086e303390bbe2b983b4825b0d448b391c7025a06ca011c02305dd15460e7863689270d2c249405d80ba4f0a0c6c65d031910362eb840c8603154418043b982460ee21b8d3b106e11ba6257883e85f70bec37f46dd8c1a4be2362c2df0cca171c32a44cb9806269c55d8b8510522fea24dc11100ee126c4bf440b820e484a192c40b0812132c192464b8b6e13ac2ff45b9823a459a294c0e505522fc20d1c285034646ca249c39723f905fe0bf80c08303419432540c3803a00fc02d85b90a520e7c0a0900b0302030a107c20f0bda05843b941ad813e007401d839d0d4a124c0d646bd80b2020a35ac1070a61095e2bc8256863b0c742da46a5a5ea471c02a805703590ca61268328828f051c14b469d867e11dc23a820f23d1045e01c8117211a40f2090c4af02be048234ac695227200740b6817127d217fc84f807d0926093c2fe846f0b9a0c043284695803a1a540b6817100fa124c2739139249613ac12785ab05dd1a560b8881909ce13ac89c90fb003a01ec03e88870bf6172c177824e8d1f0d4415d467f8972231a33bcb7508822d6a326d0ad01420382322cfa70f7d18e64478f248c6f07343fd463384da48e2313c205091201aa29bc5d1277e0b1415e931885df0bbc29b83008c2f427c9f488ee8ad711c43e0453d85f2101a074c0e910ae0a72294c05b068e0202254c059229112160c980c086b7027c90741b380aa003c0d985f686af11942318c68852b00ec36441d38eba40f20c6c1d30c2d042601e816c820f041c2bc81fb0769041e0fd857920ee48a41d8835b20320b3c08490770af248a41d8855709521fe425890d308fa081414a835b06ae406406f8529090a0b3c0ec818d020e00f4a08435b86b6007a29ccf2f1dea3d9a23dc47b27bd10962128c7a8a5315e416c8532823700f408d807e889f111c5ef411b82d2046a0afc4ab0c6214a42b586db02bd0d6e1a583b483fb14f4a0341198b3617fa03bc077156a2ac497d8aaf15522a240fe8ab3074e09342bd8aab153e0d6c08c93bd154507f65588aa925f62abc2388ab7089e14740fe84c6889f113c4f58077156a156c127801f151214e441584d309b617fc9de909f154e16dc237807d00f60754180859480ef177c5448627154e1374558847121624bec55b843f155e2aa4332863308222ab431b8ab30a3a41e43bf877b00ed18de54483a7049a2aac54f835b02324ea4551463395522a9c54486130c660e9c1268aab153e0d6c1a0811906162a8c9d48aac8c672aa455b8ab309ee14cc8bd46278c4e2adc2388ab08c4f189c5448ab315521474558832325f61e1c1d18aaf02fa2aaa317c35b17e91856858863f0bfd113e558814f0c120ea4127814f089e2aac1d18608889f2a241268ab312e2077c03680cd01d61a2c349872b0f0e2fd4554835b155e113c55b86670a3a460a29cc5390ae618541d745398a722acc313c3a9156114e630a8aab0a72156c3138669156242c45548471089a2adc557851d02fa458a313c62709a62acc30a8aab156242c4238844d15522adc1c98aae8c4f4fa455a46158a96155c127461380ce007a03bc07723322a942ce82cb154111b68b9846c8c2300dc62d911e8c1f14248af45bf8b7e150a304c087003d096e139825a8bbb004c00d808281c30154070440d863a10322ecd1130a1d05fe2999113076905360bf814c8ba712b418345b9a75a0c1a2d6ccab1906147c63f41f98976))) (q (q (ReplayFast.packedGroup 6 0xdc1c59379207a1dbc385875f076607146d98dcb1b8e145c6e7857b05f211341da42f988ce118c6218c63065a0e5c6d141c58176352c2ac84a307161dbc00b81c505f20c141e98d06860b118c215840b18860e5c1e98d03065a343217cc03709460e2c81e870b0ebe0ecc69f41c59a96156405d803709460e2c81e870b0ebe0ecc69f8d4b0ab202ec0e2838b08160be4226870c85f3118c6388bbb074e4eda0e2c03709460e2c81e870b0ebe0ecc23181c51a7e10ac63b845918e10716251876f1b6e00dc251838b207a1dbc385876b038a0d142f58d76838b09d46bb40bb817634ac0e28d33076e0c342ac80971a961194311838d07661d7c3bb87a50dba347a0f4c5e7067e10620e2c0bb1a6634ac2ac80171a9611942a08799038a4bec1d6836d03d231ac1c682f91b52352c1f38dd723920d5a17cc46508aa1c8a0f4c3ad0a9e16d4a0381e90812101c2eb81cd0cae10e41ee8d0d06ba14f4182848a83d3368c2258d5103d2103c6e784ad05f1103e3208dc686af19046f241c588ce118c23281c506ae324c64283a7192a14845e741c5a40e15040e2840f08c615040e280ad21620f742049407039a29744b29103016227ca207c79b1abe103c3d2876107651e6e85883dd19f2175e233846301ea34ec69793930c8232cc8028d42881f103c6e58da307ba112c68584071b8e35440ac85d72152330a3ccc7170e7a1d7c9be83b306190716207846318aa30cc2da8ca1280e29dc20b8da5038a1c5c39e86f3a6fa34da0e2c2ab082e06fc0e2864908ca112c3d68ca7234e1bca391caf50e3b02c44ee46dd8e1a481c36e83c318dd02ee6a58559070a119c90187230ebe112405d8d930e7a4df46c5840b070a118c3868459089a0e9c63b93b717751c362318465272a31aa05dc46724061c8c39e937d01760e1423392030e461d7c2248d3e8897119c232927c81230244233846307064d8c225464188ca0ccc3d14559812e351a258c14f010d127e1e18c4e87670e34224404b88ce1194025871707661ed46d543b388ca179c8df841926e6368a025c4650e7a1d349be84190bce373a00bc0971a8e005c1958d4b08ce11941d9849f09620d3c1a88dab199e012c18887170e7a0d3c9be8dcf079e12441c68de489631c946cb449f86860d246cb43b387660d0c6a580171a76179c195846708c6119420c874920221cdc901937d1b0e362c1cb91c10922356c1c682311b2610ac5e243b39a96005c69d85e7065611941d98d8308321d2439b937d1b460f3c248838d1b510ece69d85e7065611943cc430d9a7e02ee1e78d36802f0cac04b8d4b006e0ecc00b80bb1bbe36943be870c802f0ecc18680370656025c6a580170e0a1c44248838b1bd636b41aa861119a11246232840b074a0e8c24883c318d5102e233846308ca4e2c63043b3861a0cac6a584a70ab200dc04b846708c60d2400b840b0e1637ac6df875f071611241cb83b31bc9102e6a584a70ab200dc04b846708c6005c05d870b1bbe36dc3af838b08920e5c6eb83b38856318a186c32b1a9600dc9bf80971ba21c34382871105d2368c1a48dcf0176371a174c32b237e18446e783551985025e6a5825707660ba42bc832b19b61194083840b19da14c466c85eb0a12106467387492022025a174c3b305d2110c186447987861412221c4670e3a0e941d48c650166276a174c5791a960ba422184a707660cac2ac85330c3a1e6c3208dba85d312c41d9832b04ae352c1a1834f05d21b8c3d842e9869e0d0c258832b08ce118c23287b31b4a338c6d580910bce10643a4874b20221e3404b82e91aba11e490a861d093d1ece25891b508ce11943d991bf0f6b0c440258cce8f671c5c38a874d0e42025c3d992190ea635923d9c7531ac11ec62328dbf1b3e36dc3d1c5e70f331f5c8df444387660cac2338465020e110c1aa83491976360c02583110e2a1c842ba921320c617666ad80971b0d110e6c7825719be0ecc6a584671b2e179c22183a30bb217fc5e58af3016a319a221c5ff17ba27940598c7a8767110c1d982571a9634ac253876f19a9145e23285e70672106492185168e33487c188456d8ada4ada221c3b30886095c6a58ce71b0e00dc3cc8dbb1b6e02ec38c8dbe8f330e243cc8037020e36dc05d8dbf0aea24aa05dc4650175112e231838326cd0ece1d98cf904ae110c23187a319aa34cc2258d3e8f5f118c65f8ccb08970e0c22547a388860f3c2588d4b1a6e34cc231902b0e761c8404b921b1a3d1e6e2318dd907124cd23b7c37f28464daa383c4a7002e412438384770edd1e6623284a7006e40f4382870b20221d349b58d771b6e367c2f5832d08310be617c917c8f2b0ce46eb477da08e46fa05dc3390176005a3bcc5330ee7194c23181bf039219248899107193e41bc4f04763865e46fa0bfc57902fd1d768ff880c8ea715e4205471d88ce0ea41d28bc68923194c23181bf039219246388bd713c2124464f470d894a4802308c46708ca012c198831086070df41b042bb85760d5482d93ce85770aec18186f10c72094c1c381b70a710c0e18182cd05aa184481f822900ca2e1c15082af172e4cec5e04611849e4f441d2832b01160aec18182d50c724c74166905b03261d4c11586110d6a1c7409f8c0905420abc618422b845616a43868487091e04fc43c4753849e0c0c7ef93d10656) (ReplayFast.packedGroup 6 0x4849528c7087070cdc00b8463095e18f429a85070a1244641c1433788c61154638846319aa27840598bd6863b0e9429940bb87660cdc05d801708ca0f7c1ec831d086a10dc32b81cd22ee31aa1d9c3370176005c23183df07070c74638433fa00e02e219bd19f002d0c7600a8cd506fe0e246dd40bb81760c74090801708c60f6419b90b1067e0e5c20384090cae073421c8c70867f02ec18e81212162119c6324337a1621194635431d8176335400b84af0a120f641ab84430aee007418e853d072e42c41d6431d802a335423290b118d6314c1c487951bc9048600a8cd507160e246f34091802e119c231846507be0f648c8902d192632141d18c50805f016c8b34015802a005c69584b3005e0cac66a91af07b602446a1801707c20cfc1998cb1197a15043d74091802e12cc19583db235e0f846868cc71bae376c04883371b6e15046d24015802e34ac259802f065611941c18121200a0f542e98011002a0ecc2fa85ab0b66143432885f306ea1afc18e83c1193a32645b3932b0a3a31aa1e0c209002d0ece33e802e824314242e98577002a191c4038120870734ac00b83e119aa0f6c1a3cd3319f2024469f42f991be457a133c4c50aea4c4a0d5c39700b61d72017c017005e099c1d983a5078201246cc8cd5005e0be413381ab07060d1c1d983a507821034231845508be328c28e8c9e881b118c22a8c70878300bc0d5826707660c6400e834719aa0be41c18d01002e364c6649037081a10242c480911b0e4e346cc838d0e190ece1a38cd504ce110c1d8434799aa0be4017826703560e0c233846307460ea4889850f1b320d1c6458c630a3a32321c1cd0108ce118c1c183a307662b846318199089a364a1d9c46707660dc44bc43b388ce02d4058899a8707119c1c18af118ca02c44ed4383802e166c3278463037e072432483191b060e0c4e88c7115ce06646c9863f18fa0f0c314820f204d0e0e1ae897b06e302cc03b435d816a04920d5c26719aa11940d5835d15ea1c74635435d88ce11941d18aef18c202c44ec41ab84ce00bc233846308ca06ac1ae83a308a232121aec46308ca324c2828457074a31ac64e8533272232620d5c267005e0be46c9835d08ce11941d483a3222614cc63081ab0371099e17c8cd508c611941338c5118a631044e080b115ae0d1e22892a484cf0be40178d0119aa005c233846308ca099c1b88d9303322b5456d8ad9107a2b4c1d38383071a361c6cc836b095e46c4306834686e3099c66a8371073b118c2268ad9188602c44e1437185f200bc680846308ca31541e18d8f1b164d9439c874b0836056c6b8426788c6099c22d845518a9099e133802f1b260be466a846708c606e40c28c4f072e310c1c18d8684cf00bc6c982f919aa005c233846304ce444c0dc81cf030a313c1d38c4306e20e346cc426785f2118c1e0402f85f2118c0178267087e0ecc1ce83c1a54a31521cec43f1992005c1a1839c8767416c017439d8fba0d7621f846308ca4a946494267802e0f6c69f41438af2050a017c017096633548da826706860d3c1ea802f196232f4661937103d100be017820f1b4a0c1e9ba8da2841f0d741b0871726ee371a017c02f08c611946868d031a2a342c90e8475041e33fa133c017096646d4231846507b60c1c1ea8013073a0ecc6588d111a1634341e08cfd04fe163c31b8267232240b462843c188ce118c07b83c127261cec68187210a82341c1c1936a876706646eb8ccb26ea372a1cec46315b64bec56c436d87c2360a023c46708ca0d741888cbb008e00f482742f985f234aa1abc60f002d0d1e1da83af22260e644168ad685f30f8400b41e9a37e0d7466741d385f2106c23993a10e9106de1ec801681770f7c00b40b98b0e03dc8f94097a1621c32049c3390125012e19c84a121c24d92021c32f0efa02e200bc01719aa34ec05d81d3079e012c0218d4b03d21d2480880bb012e0d1c2a08d331a8e06dc69f43479a9607a43a5878d0bce1d343b88641012e36a46d68db10d3a35d2021cd4b0176074c1e7804b0c8234bc05d81d3079e025c6a585410086332c65f835719a1010e05d8043068d012e02580bb21ea025c6a58deb1a2a376c6f283571b7e15046d58361270e333a1b0c46502b20cd49b6835c83a702ec87a81d31a8634ec6a581e90e921cdc37941d3817632cc1a8866c809702ec87a8d43017643d409681d306c2352c2c0846308ca0db4025921d1b49012e1db833f00950db605d80971a9615041ee937d0e721d2c0f48db71bae0d5c6ef41e988ca07a21b0cd4b0b0202ec04b8ccf198e33442f3937d0e6e1e2c1ee8db119950d76233846522e9074e69b83d7017506de1c083608177074c05d835d0066025c6a58d3f036e351a1aecd4b012e366405d8d9306ae361c00b8cdf270602ec1f641d38176005c04b8d4b03a6337c6cc8d9319760d5c9c38d8686af0e049b041d3817634fc69d80971a8e352c253838703a6145c3ad875f20221c2c18182f7065a350c6598d33184a34ba0dbc4a7036d074e1c38448836f0e1c0e98448817706dc06080ba861b027c04e85d8836f06dc05d4305806600e4658416b86560cec1968ccf197a0e5c261842f02d50be62338465065a106c3a4874d0e221c2c38c41ad873a06b482d839b07590716181871f203d02ee66a80179a96005c2ac84a30176)) (q (ReplayFast.packedGroup 6 0xc0178015005600740198043034a00c42aa4043800600ac00a8be70067005400b8099013e026c3dc900b1f4e0f6401983db061a362c19f8d668067118c23284372162324a015c015005606c400b8283097d00ae00b803307c2005c1ec80431b1609b41408d671ae200bc00a804101ee161c05c87410dca096414491ef0056353a021c837002900ce0d88014805f00041b680168007005c00183d90006005c1e88015006600bc03c8d170746000c6888387081500be019802f19620004681801508ce32240218d1706b605c467f80c102c2441c18e8a68808700046818c89000611e40008d0308ca0e5c18c8d0706fa31aa019c02f19620cec0008d0300060edc2338465006631341cb8d0700863102019c02f19620cec001846708c6127c0178cb1067600046818003076e118c1cb8d070066310c021c37b024100ce1e18002805f0004681801500764d0a001c00319f100161a5805b25e9000e00284651a8634dc0178cb300660cec001846308ca1d243a687370e160eec23a82fc805f00046978349002a0104017805b24460eac00e839f110d00be0008d2f069600ba002c017000a0a0c0214005800a1ef400a4043800a005402081b300fd001665983390942119401982fd0e161d34001c41b02c2349a000c001000a005c02180031b9e0f6468a4003800a34dc0018047065a1d8c38b874d0086005c23283d900961062023c043000a005c6e383d91a19010e0018001008e010c6ed4047800600042338465065a010c6bf815b03a5000e0238d8f002e00146c580bb008e363c0008d97066646fc09280148003005c02480010aee0be2000c0490002377c0238d99065a0054232800319a212a46ab844b0e2e1d34258841a800700046ef809100050126001800106aa01246ef8cd1012306dc1b08d168093000400a80ad0aee0d5c8dc87730181000e00080051ba215dc1ab80488003134c0238005002a000c04b8d8b1b8e0cb41aa8001012236cc1c381ad1b95025e001801506aa12a4002801707a205ac2528097070e04846eb8d5500720cb48f1844a812f005c1e8809682d700540238d4f0896049638a8721061a40fa001c4d3008e001400b80031b16363c05dccbb07b20d8468040038006001425280bb070e024417b87050e22124417440bb8006001400b80bb060a0bf438287110c22330c1e88cca824302ec00b8d0b07a2344205dc01707be0f646e54091802a02b43298467037e07243248c45187e0e9c62389bf181a159a001c0470006363c19a8cba80070cc41968cc68003119c23284a506fa0c0c001901106221c140004049802a02b46e880c10af21de2023c047002e12cc8108014808f0d4400b800507c20f546858dc706c2330a002c015002e0edc023800509660f848108d0d236a0cac1078cc6800b011c0028d8e808f001400a846500921ce4389874b0896011c05d8d011a9e0d840488cbb083646fc01d8059029e365c1aa80808177012439c8713002a005c25990f5204246d419581e8808f1ce43898005002e0f842258d4f012246fc0238d96812300541958335095232ea024c00508ce118c232936501720ef41dd800708ee0c5c38b87150e9a1c840248333012200540208335002e0f846b3830d017632ea048c0151a0243d468a4049802a119420c80491a0243d468a804b8bda33fa024c01707c2359c7d380911bd10016233846308ca0124196804b077a0eec002816a8097119c23287390e7a1c4c385830f062211cc90f404980961c1438880488097118c232804b26ca02e41de83bb000a11d417e832b0662005400b8d0d198e35ac02083ab01770a043de81b303d9012e39c8713009318442258763002a331c6a98ddb06aa12a200accd5002a02ec024804b02420494686936500861ce439e8ddb0e261c2c308844b0f3e331c6a98ddf06aa099a092c1210092012c66a8015006e119c2318465065a04941de83bb02d7001c23a91e30621049600a804900960cb466a803708ce119439c873d0e261c2c917830e82430124025801704920f4405d80151a16371c1b08043065a330c6e783550355012600b8125049204841e880bb002a0bd466a8467072e10bc8ff803103062034249848d075201240b58d0b1b8e330c6e88159071629620b5c017024204941cb824923fe10bc018880d0752012419580bb002a33540b58d0d1bbe0e2c9b4416b802e04840928397049247fc2178031101a0ea402480bb002a33540b58d17071611340e2416b802e04840928397049247fc2178031101a0ea40c180490656124c00a8cd526d24dd41c58cd08097005c12483d10176335400a80371a0636940b58da3009636aa0b5c0150176340c0b581250242335400b81ab07460ea41aa860f197a36b49ba838b0816368a0d5c1210492335482d839c82d70924090844d002a04941958249067205ac0d58dab19aa005c0e2838b09fa36b2124d0b10241049666a812501760d1a092c121089a335400a8125038a0dfc1c58dc10242005c31d850f08b613f41c1839c838b048400a8cd50ca6119c23181bf03921924631845b074e0e8c1ce8c73139e0ce419d90f8824b335400a8037002e36dc0e2876f1bbe128427e8dda82430494090824919a90496092812106ba33521c1c3391b7d0496090897b19aa048457380b302490cde0928bbc824302ec23183370706) (ReplayFast.packedGroup 6 0x21ca06cc2f9005a007408080d9074e0e8c08f885d0bfe08641a6905b22ae42c412486970742237c342411f81b2467c17c40d981b242ac17c811f01b303642ff83550e5604c42bd88de826300742f983b481b300b408082f9003a03640988697034e16cc1ef85ab07b216dc1f085ef27ba0c0c0a4846b069a0b1c1d085110f99052600e85b70b5617bc9a183a10466016413c865106d60e52098c13107f201fa080c01d05f216ec2ff8355031604040a480590b71062e2dd85ff06aa00741fa802d04b105262dd85ff06aa007417c81010b72015c0f885150316052485883b483e316ec00e839b07ea092c0f885fe823b1f4408e43038b8a3cfa001c16900050be644882eb1fde0d4444882eb005a0be444882eb200a3fba17cc8830bfd0bae72a80351d910ba62a685490a96181c96d408983de427c04485fa85a715bc2a242d18a9a152c912408f85a23cbc729932f0af2030c79283891dfe023c299863d1e6a37643829011020e15e437185311e5213ec1b2839103f60ec2168d045265d0b06026867a850346dc2ff4279a7d20b42133c57904a50966041812580b60492124c29f103108ce3e88546842744e440c88fa830f01ec03e8186842302c41b8420f8ac61e2419040c58ade0312106c001087a01da102c0590d1d080e22393c10d021b52015c0af13a627544e789d7139a26d4334851f0c0614fc16f802a8403038c5c341f18af6093a0f4c4ad069e077e8d7801e83a71be476a41c59da215c47b541bf8cee2daa0dec1ef05821b9a07ac3a1075903ae1c883ac818706f400f40bb908606142644099819603ac87f912280a7014c0df8898810302bc11990690da9002e0058e53200a06f41a8803f232a3ccc06183cf1e5e17fc79680bb010240fc93b8363018202648058f2920b60e0409040c3837a3ccc01f8fe51dfe14048028f3106a2100c77784bb03c6465479a858d1d8e3cac06182eb01ea160479386b90e7e0efc1f88f2c8017002c1e781bd1e66002c0e2835107aa3cd405690051e5e1f1c31180011e5a17fc0fa8c8300d2444c95041c5837a3ccc1e7838d1e5d002e0569005037a074c8da84b31e6a3cac7998f31038a1504793800b1e59074e8db835103923cd420190051e5617fc8da8f2d06a2128c17585811e6207d47778c49123612ec1998f270a824104794839109fe19d490141c9837a3cca0e2cf331e520e1472941bf8bce07f47bd41b7a0760fcc6dc40c3a36a11f41a891bd01860f9a0d9c35510c906c6123931a835b08044219287113d06ae2c182732611046612693d280df076c158928e80032b9c0d5811912ee2a44037800115c60ea456984dd00e2093455c81ad15c20c2c1a041ad874e04620d5c11900022b8c03784110355046657481b715cd00060378001023206c2000c00115a601bc08c81b313dd046608c8acb0bb6052c000806f22ba06b4305824d114504660008ad300de25dc08c8a91049a137403882a915722b9c0f883a704222b8436586d70f25046600081ad00dd0006573807708e2000457640d3829e1822037caeb15ce04642bd897707522b4c1d38ae101a627bc03781df20121a2c36b824d277a2ae45658793152104665758ae715d204640df40d381a62ba40dbc1b7037f11c457640d38d560e9c57083a915a62a444bb934515c609ac0698acb0e6a1b7c3c9400180020ea457440018a3e0e8c570853f0cce046497d8aeb12ee2b948c182d30c061e0c18480011ac62b2a0dbc11915d6156c0d683a321622b8421f853f036e2af42ce80770aca42147f141b782322bac2ad81ad07462b8429f90b1087e0b2c56886050d4a01da08cca9100ee25dc333855b0a3e093c0db877f0ef606fc858801f087e09e41aa81191fc506fe333851f036e1dfc3bd87810d9a0e8c2ab8ad309b601c40df86010c0a1aec5688acb05962af41508212837f147c33391090c5506de8c1907915c20e8c56941b3882e3cb20d8c9ef05662a420d6c1ad15a62ba426b85df09ee3cc20d6cad315d2135c2ef84f7152201dc1578abd05960b5c5688aed0a66181449c851f0efe1dec1f2859b103506ae57383a915a506962f58fde830700f43cb91ec82ff082c77d416b95162c1c4c08b31166a038c596416196f62d0c1528b348177471402b80ba813b15ec04e845d2292007a04ec5ff02c2027481f801e82c316dc2bc9349025e4e1c00f415f8696007a0acc7ff1d3e0cd46fc412580aa0e82090c20d1889040600880190fa2020207bc48f07c502ee02a890681730e6c070409b8b16162432f409780921b9c01080790209024e2c7827f059e09a40808de902da163c13f82cf04d2004c7e780918e4e007a046c499040501e6120822880970a44266820500361bba024c2432589011e0b4801e808718c40af833c80030004362403380020232017c00120fd00ae00084f8802f000432a401580021d9a002c0010d81000e02b9166800334ec0158d43002e000c01c8005067611940ac841b0e9a1c2c17e84a5000200546a3834902fd00160028cb280570014001802f02b2056c65b4005805600540008005029e350c017c003002e00e42328339248a024a015c00106d20052000c0011a5d005e0018001002a005c0158d83096640848da832b197a0f54183402b9a56005401780168007000400a8017000600ac6808d03005f12cc1a190208057)))) (q (q (q (ReplayFast.packedGroup 6 0x2ec42088eb301ba13dc01881fc8313267c5ed905b00ee09ac060817f1632007c080909f08de1bda09acbdb25f62f6409a8a2308e22f8c82d8077268a2f849fd814b933e077408581290f562e3a09acbdb20b601dc09a8b8f021a062c5f18bdb05b6052c5cd82a31d8e4bec8588bd907be213410c8be08297176c0a5914d206a098441d81bd057e091c1e2413597b6062c5f18077026a2e6c0c486fd0e024bec816872d17b104d609a83fb17c104d609a8bdb05962e8c16e818b17c601dc15592fb1e5a2f6420b8bbf133e2ec417f83a3179106260c49034831711c45ed418984a209748c68ba282ff08440578bbe82e71164604415d841a084c1844149906205fc0a440c599560672054c6250bf902562bd80a9003e019c12683a9074e07ec0bc90b1010e025421f905b093605740c580c5163e26145a58a8f042a41ac11d415da46247f418f815d0282100419240c583162c3458f898516962d24547913320d6077436a809906fa08da054d0b10af602a4165801f049a0ea404385dd0ae6031406ad19b0352077a062c01f074e09341d493d101c20254043817901520b2c22d86f707d6099c31c859f035e0ce406a40a988b2113422d82db003e15ec05481cd0752467404340a988b602a416d801f049a0ea414a8095010e1bdc133812922720952056ce4104ea3992054c0a9065102860ee80b103c901be03782d9012310fc858806f014210fc0df8185015a048c04840ad859a06e40568b170a4605cc1269229018905ce58b898d16e2184c3a1412b85620c12062cb17168e2c8c8d482171e19028621f90b116e90246095809080df01bc884850280df10fc1889109112e03144c680b100de283416b8b2f0182028431e82cf026f3b6406f40a1962e0b5c16780a10a860f541ec84e92272428426a808e818b2634058806f141a0b5c597860d10d6435490b9191087207340628b17018208bc09b901b0b7a47ec99784d505360c3c11183ac80df0b5c597886b0c1a053c0378439018a0c141588173021a20cc0cd86b10dd6183421c81cd23222d1c90b90d505ae2cbc4358b17018208bc09b859b203616bc52d932f167a183c9c7938d0dd20ba48c541378c1a10e40c4919105ae150c06f83ff05a6299a062c18905ae16cc05080c101be0ffc96a8489018a1512037c2d7165e0f241e5806f0b6603041ff80de80df28341e18b67026e0c1418b93390e8e1aa40374317876e0f0c1fe8b668623442454b430f82de05b403d8232861b0dbc12742eb8af204ba164c5ed06090a761c0836684e3040427b41e181be009413881e0852f45944d8418183020a72080c355020106562e68194817b08fc05e40a78a1a029a148c89105d502862d9854280f3028403c4261804209820f5c6f11e65046e00e811a83bf04fc21941d58c960752052c1eb014906b612e829683531f3c14881bc82ff09c413a8ec482b33cd40bf8f6e82933b5c791826f1061037e72981491cc9035600080270206030406f824f075206bc0ac824f009e18e41d481fb074e0fac06a832d00ca1b0c7a64159852606b206fc01f0206009c0ac824d03be00042ee824d061242c40fd83af0aae1f3c06f927b1e6218fc0d4830c81bf037c01e8083077201641b741df80020e8c00f806708e20c3a0acc0270206427c30a81df0bfa17fc00f846f05b6056431c82c9075204f412742c9835e4fc4413413d803a061c03e85250591009e0008103003a0b2c16b8255049a04f41d1801f09e2019c03e807b0696221c18793e90bfe185c013430f8a6606a44cc8bbf176e23545e041a9815e0c3c4da89d505523ed209ec2d702060b2c12a824d075e040c16582d704aa037c00f93d125f61a0c09493fb035204f212ac001049e0ea40d783a701aa02bc4d289bb13ae09544e640d593322e5c5be8bb700e207743c98c2d01a90c3e05789d30a3e275a186cb97054a2f02185cbc1015e2752184c4831351084e109820c860f08444d080b512f9084e10880b5132906762d68bc082b33e9c10941038182126c73040318062040c758818b02b20f742184103833a040a182cb73060a11c45bd4305860e0c145bb430796be2c6c1848a9b016a09344c88b2503ba447434686d1060e4f045bd4309a0b62dca183c47116e50c163338b7320b62a6c4c881dd25f62d7c5b6851d06f238ca181c18721290b1e5078a1109ae2812103d325040d07c60f88a5e84f3113475b41f1a0b600041638a4b04f229940f88a610746258452c853f019a454450e42c792c207c4530827914ca416c0009353143a147c0579131140d09e616b8a1d05b2000413c80af12c109e616c80c1145a281c72980d105424fac51d41f194be0ea430441e990fe1d14783404f809e007c04ac3a90d1e021c02b809502d9013e5ad801f03d215cc0f881df06a246d434783ad08064f4423f83eb00ae0494090804f06ed09661a891b50d1e0eb49e8847f0966212409241df8c32077a0abc2b9265e055c0e9424991762caa0efc1e90bfe12cc0ef41f18ce6007a018c397085e47fc018880c83cb147437f41cb84ea3b520d3c4a10395062e3568e9c830343142ea923a829309c472841318cae20ec14d827d03c9047e0c0823c8203021c9e7857b11be4f4400e92fb075e0ddc08085b71fb210a412483a082034f3c04392fb0af6237c9e88377075e007442e85fb0492) (ReplayFast.packedGroup 6 0x177402482d504c609a409f82e30b2d03ae027804902463b1c00e8579021200ec33680bf23f24e1c19580eb01163c9493787031e5e1c1411e90111e663ca4210829c8213093402780490af2156c07680031e4a4cbc195807b051a0b3411585a90bbe13b41d293e1021103b604a8bbc809302542bc8049049a0b3445e885504524cbc5de80870092215445e857906a20e947f9889d085902ee043835506a20d2c19580950af2156c2ef85fd177a17447928f3101da02ea084cf310177214c4454049810e0d441a582d50af60b6419585790ab6093416688bd00aa21541148291021201249de80bb057504262bd85790ab623c443f8f070f8a44cc2f6867e81db48f4213932e81d7048c03d810880233cb49978fda801f023c0e840038af6003c07580870af6000c2ee93d10cda00742bc824d10fe154427a881901d9000e04a80870022000c0c793d102a603ac0c5418f807a4cf4364855105860f1c1d6418b903204cc076c24d045608b480584688007054c001857b002219b407685e90af2019418240ed81da19b42bc802482a703b448740e183e603843fd40ed81b219b4008857b000615e40768065023f0c1407ac5ed1e0d03b607693d1049a063a076d3d1010e0934076822b045a0b3c8ec40ed81d6000c33680110af602542bc806509a903ae043813f002226c407581ad01da025432e82ed00f2428407a4115849a08aa076c011010e4314075827f05da0a1c336857b0af2156c43f80650c5a1f14076849d0a5503ae2bc857b0022021c86282ed050e19b404a802d00ca18b43e280ed01d60bea076c57b0af2004404382ed0cda06fa016c2bd012d004602c91490806004402c823f27a24822008c0030af615e402c80870ab621fc89985730bba020c016824d0ad21a9c02b84b70f8a06a413f832f004a17a446340038cda000c04a80d9010e15e479681331032402c08a87b90016023c66284270af6094a001c011012a0eb42a58087003a000c14f80ec8023054c0438579267a0044997917327f6016c1934115a016048479640ed83b2062c1d040d98af6003a034c03d092d003e140806901b2021c04a809d05de0eb42bc801d0ab617f42ff909f032a4fc408a88190742070c166800f2142185c32884fb023e01940f5863901da1bda08fc801169101a608f803d0bfa172c2e88095013a021c034909f032a17fc06c82ef075a15e400e846f010604942d985b70ca242d41b581d5872a1f0c29c8b0e823f0254043909f032a17fc2af83ad003a04cc2ee85b7023d036604a83ad010e07541cb824d04d6466c04e80d9013a099c2bc811903ae06f404741d790022c320eac09d039b15e471641c3838610ac84f81950bfe00740e1854f0ca1070e0b28460837f21fc78383330f8906f6899887f1e0e069c31641bb816244d20dcc9c7006211140bb8193269a171c35986910c26039a0d9c44704f1042640c8108804306e40108f1f0366007a0dcc0210aee3c7a010c2571ca215e4299802109a63c4416c80010c7a3c8c2f481650615008601082571ca100862bc80c31e260e248218f1c80370074010801b0b2906be2388258834300fc393419d9ed2397c1c58f3e821b07c40868000831b4ef42e880430bf5062e04782c3214100ce139803282ff0d7c79941358bba1b249e8819080db01b4587410f8e9e394a04dc10f038502260f88249055a0a9c5f64043803e48d40218135003d010e044817f003a12ac04d8043003e011c31a807b061e16bc33180a509c2068204dc4ab0252439c04d85c08113139c27685f5049e008c121808882ff0d540b8414b851a3c1a097c2b11e59040e1aa8270809301842bc8061003a0274081824d0af6182432585fd0b320e9400f812f117a42ac0709013009219e2081c2cd049a16a429b85cf10f900ae015826480c32dc4858845b153211c403041018b76040400f406196f200c44c7820316b90126471842f0ba21fb2015c26305a21012013d0b1012a416c0b6813b103204cc0b885f7003a44e4127806102fe01f40a588870516012411286ef004e21040f782db050a1b6c97d861a804f05b409d913902e2206404a806102fe052c00e807d0516012437781330bee221c1278225047e0d541a5868f2016170c1d1809503f642c482d801d25f611640ea81d705b6009c0c58f2d1fe61b1c000802b1191009e82d810304a6009c37b418b831607ac1f585ed0189062e24d814d060a17b4759417f875e06340bf4061812a20640b89139049e01841d1900f121a06ea030c095049e05c409990b1103244e41d793d107324f54030824b25f6481a0bfc24f27a211b4179414b803a01f412782210515008e00f807d0296007c03d807d04d6007487d802310ba05fa011c4e7003e09ac00e802309e2243415b402389da04e427584e7003e09ac87d801d03160084180802325ce16c42c5813d05b5062e00f807b00fa062600e85948297007c135807b029600749f4817f8f0a00842ca414ba1f6185a09cc1230d29040608085fe80af077c8cd4055807a01fc1fc86708033015402b80190b4504d62bd8270806300c430481350326267c0bf8bdb074642c45e4843f089a03342688bd8826b01dc82d8bda81bb111c340403183122f844cf8bdb20b601dc2388be3026a2f4c85892fb01822efc0bf853317b2052c89c8b9b05be04e417f8bc90746)) (q (ReplayFast.packedGroup 6 0x2c17580a9277a00440248683011201f403d8561031100ae0018351001603ac0e6400b80560e94005402b8016186400f800b0752013c01585790092019403b803f010612f42df844e807f00ac005803f075203ac2bd8065009e01ec08e8b1704ce47fc89c846e810703ac2bc819c80cb0124033800100160ea4015835913322edc0eb8099049a2df201fc02b01da007c04a802b009201dc0eb88bd06ea121c033857b06b203ac2bc824d0ad2094c01f404f8016007c1a88067075215ec084802b06b201dc008824d03ae00fc02782e90ad2207c266905905b5013e075804e807f25fc5888099160900ae00f81190af203ac2bd887f012a023c126801100060124051834b06560e941a887c51e0e17b401580590c2e02340e184f323fe397a015c55b0af203ac43f84b9263a3c1c2f684df0eda400c38880ff0c5a0194028802b0cb607e40888305050e17fc1ec828311f639c2005c01f000703ac2bc8049001600fc041810f010602541d6854b01b2000c024800b007e00f42ee80eb049a045c0f3919b05961bbc142804304ce2c5a041c00301d9002e2bd808300b203ac005809500062c5c027c2671779002e041800b009e02541d6404f8a960492005d1af08fe220c041805927a203ac1ba83a701b2002c02781bd0d6a05640d282f0837b036444180eb060a126c0e7418ba65e00942b881d281ff0a440de4037806e394a048c5790ab63ccc8d58f288077007c04880c1003e00ec9a1817907620ed442a818b0be203fa096c1ad003d04860058f2480a7403436781b6803b090400e400b8392007c802835100a617fc1028f2d00160f740968673010e0f5c09a94070242331437b838d0a7107260e4801e83330e142d04035833200d42c241f384da0b6a0b7c6052051045e08b91390c11045e08b8608828f04d43044117a0c200f49e880830d921af427281470b26045a0a9c201180d04d609a804702dd04d609a8697012a054c1d74135812a0ebc858803d0d7a025482d844d026a0b0c18640cd819a0c6a0f7c13f052d06ee10382c68057082c01540b983ba06ea00dc0130035028e05180b880971974025402180423c820f2c50f00c502060ee80808067128c01941df8c6605220ecc0fd0c8904c632c813081ef120407b41d783ba26720a1c4cb01c904de12381a8818707ec031d229028615e41da81d100c60b6416b80c10186041e0ae81cf01c9030e0318579076a041c0a181d10dc6410c06181cf026e109472f413784da485c3948136839f0fdc11a8846818715e41da814303a21d4c0e180c3011e0cda061c2af0935018e2bc83b50286041c2b681d10dc6151482187530762030c2a98413039e42b416c82cf05ae443406081d703b2070c0ef80632829077e25e808f056223140f841d9828615e482183b5020e15b40e883b10dc60b6416b8413039e443406081d7059e151406180df00c748ec03141d782ba039429d8eb91d5e17ac74041d18e4a17fa0e1c307061600020e0cf4504ea3b2209cc52313a1027609c8123013a05c2036c1f100da26620dfced3034e3b020dcc2d90092416c63c41af9dfa08c472841ad8af6040a0d0c51d098e42141914069803e040c798401d803a01a2054c01d0151065600e830283230074187411d803a04720c7c01d0465061e00e818681ef007407b418b803a1692006c01d001903a600e80e8810b00740424173803a221a0a9c01d053d049e00e8678822b0074145405f9fda10ea029c3e10015011646783b080570a2402881f8802309340158043012a03ac2bc82d7059e024c31a8045263222fc00f81df117a08a400888f102a612642b44045803e00ac2d9857900860b641268293059e0b5c31f809501d6014c0228609117a0d44114805f02a62ef2029c02b0b6615e402182d9049a0a4c16782d70c7e03ac115815303ce3cb4029856b01da0d442164053a7f60f640939343280d00ae2bd805305ae02541268579059e03ac00e801f0bfe045401582e702a617fc0fa8bdc82a74cbc7838065059221fa015c0530bfe15e4167801f022a0b6416b8095049a03ac89c816d026600ac149814901ca05cc03e81530cba06bc148815d07ee06f40f3417380062e320a9c01f01d6007414586c90ae60e9438d405385ae054c0c583ed0af20b3c075801f0c1217fc85588bd074a063c0a480e50a8605cc1b98052831f15cc373418b8af2150c16782d9003e42ac45e81910341054e16b801f05b243ca084c049003d03ae00f80918092030202bc3b500ae315c82d8add216211640dc8c5e80af4bec1da4049859a015c04e804905aa0b6412680eb024602542bc835106aa44e4459919b03d618e4129838724de14e202bc2d500920b64126809101d6048c04a80030bba03641d6866d0a961b9c0ef8057171a07040a480430016099a04ec09101d615e41a8809d021d02460758049024615e408482cd01b201ec27683a50c2e17fc1a8809d04ce16cc17c824d0122114c2858e2d201e06f2084c2cd0092048c16a8109049a015c3c7816c8213093416c804905aa02542bc82bb116604fc86282970bba04141d2922481d7012416a857901d6054c0c58109049a0b641668057057622da084c049021201ec07580950af213b430b824d05762d6a0c5c2cd0055054e02481232271042600180eb01b2042402482d503ce09340ef4109859a) (ReplayFast.packedGroup 6 0x7600580868033040400c8011031a42c493780c308e2007c0138619035a002c855909f27d202243e7846f04a603540bf905b089a03aa00cc01100320a0c0e84019a16206d4008818d08e2076400f802b05b6015401182c5027900460a38179004e1822007d0c51362024c85e40098016007a003c35103ea030c2c6800b065600247b08f411da63dbc00887590db24c241a58705000e03bc23b857d1e9a1c44189831507220fbc022400986a2030c2ff800b001209b40e0800f00320e2c1c381c524de02b200cc00b04da052406183e907da1e7482a926f031644e413d400986960d44061858d00160cac1f6926f00120a447648ecf1daa39040df82fd07160a34382870900a63b0a004c35103ea17fc1f6926f01861634005832b00123d947a28e6502b60064330400986a207d42ff83ed24de0a44061858d00160cac00e8e631caa397472b87590db21c1c86f81a726121c1400480070dee1874310861f0afe40343888765051a03dc3b4821b1c9d00761a881f50bfe0fb493782910016030c195801d02b63d8c7a58f3d0972437c1c5904b118d00761a881f50bfe0fb493782910186163419580190cc2044c7a18f370d361a6434f84b90d0e19bc3c884e309be0d1431c851f0a3a0a348d68f008033064c0e140119da609d47b7400b80323b1c033812100720cac0618f33094a0bf43878689001600ec17a810f1ca60d54798834b1e4e00742cd881900f601f4382900d0e120b940088eff051a00ac77791390486078c028817304421b6c045806b0cd603cc788401d8016053c09080191d8e00e419580c31e66129417e870b0e9a3cb40d6847b083d002e005803b1ca5002e09080191d8e030c79982f50e9e002c0dc810c80231b3c25280390a02087481d803509de08c405b85270aba065c008816e8017030c09082f50e9e00641958f33006e048445e90ab00fe3cb476384a500720bf438287370e161dac79a80751e561c243679011201a1c3c692801d0786002c1608f11006606dc77f828d229a068a005cf2d1d8e129401c82fd0e0a1c243679011201a0664794800b050a00bc518400b894a06dc005403385ea1e7402d92ec805f3b1c0a881551e6a00e425282fd0e1e1a84078870b0ed61c14370900d1a4a0b941428f11119a00fc4d581ab0b06096c3ab8033262a133c05785e50bc61814008802e803b3cac79a8d251d8e0bd400e851907920a147888c19009a28ba03fcf2d1d8e129401c82fd0e0a1cdc385876b1e6a01d4795901105ea0fbc00e857d0a324c243768f10803b23f400e83cc80eb43a46d0841523a100de061812121560064763803906563ccc25282fd0e0a1cdc796803707a23cac03a8f11192e0d2c793407584fe494c03a805b856a087477f403785ea1d3c76380391e66129417e870f0d123cbc01a86b71dfe03cc03a8f10803b10840cc8f2880333cb409080c3065600f400e8111094a430403f805b022a3bbc79382f70e0a1c4432d81191e560f6479a8019006e015413e83d31e220a64797411984da0152088c0c31e6500760618f3302420cac25280c3022a0bdc382901100f600740888169007a06240c883df07b2022c7948f2f08460a7208ac12105ea00ec087401d82d221c4015801d265d044608881210656129417b87090d9e01ec6e6818f1e510446090832b094a0bdc385876b1e6a3cb408883550bfe11ec07291a104fa3c42088cf3502420cac25282f70e161d340a78f2d0b3a107a084c0f30db1041e4b6851f0195040e26089ac81a731740698a5700d3416c09a80c1004d000e001806880af000c02b404580060112030c00300c1031600180c48063000c01840ff800606ea07bc0030b5903b600185a681d7000c0b540e980061072070c0032831036600186fa81ab000c0a640d1800631e2065c00312d103260018ac48177000c60a40a980062a0a052c00315f5028e0018a7c8137000c4d740998006308a04ac00313ed02460018c2a811b000c5664085800629e2041c003186901960018b0080bf000c1da404f8006302a024c0031509011e0018c80807f000c60f402b8006093a014c00302ca040c00f401b80060ec2008c0cb0192086a007c1cb1ee1002e9108efe8007007c1268003069602540758579005600fc007800b117a026c06880731ac60b2c8ea82291e0d002e01f824d0022000c1d2835506a2012404a800b01d6006c289822b01c215441658047028204ec014805f03be041a00dc00300fa00ac2b9824d00220d2c1aa83510092025400580eb0af204540b680650596006c06a804f096a0f641ef919103a9019609482da809f01f412680eb0af2065416580d501d202143e785c8801f00fc0158573049a00440018351012a002c07585790242013c01b800f00f60194997809080cb08ac05282cb057a16442e081491811003e02780031e5a00fc0158573049a00441a5835506a2012404a800b01d615e400788bd23aa2d6c146822901ee1bdc16582bd02ba01542e08148809f00fc2b9824d00060d4404a800b01d615e423f804f001e22f4116404f849a11f424080eb00fa01ec0c4804f103204cc9fd9139092a02aa027c12101d615e4052932f006e024201fc02b00060d542ff803f017616dc001807b00fa0d542fe824d00220e94024800b01520bac3268173044e1a0c16d403f8006192c00183550bfa))) (q (q (ReplayFast.packedGroup 6 0xa8c9de8b42801f003c002c05101aa014400c83052162116c008844d01860e8c002843f00c200544c98b6116de2d94058838f0c5d00560288019060a42c422d8011089a030c1d18005007e01843348015130e2d645aa88f501c601b200ac06100aa013c00a8276809f0184027898a80ab01840278988802b180c334853f02f60e4c0b187510bc2071c00a400580c219a40008a9d152a2a4c28e86030a7e05f4002839280a311c416c8a97001f2c5c4c68007815e001c0c980c100c603447314007801e00440578193003e0b3c16b805500a2001c76c835280ab0b5c00180db007a037c0169161004a3602007c0110026010c00f800b015e121437b80630c7e16cc16782d700aa01e402b800f09a9015e0c980fb00ad001613b85e10bce377400240258006004c862813f03de060404991ef0049017616a812f0005016e0c0916080b302845e0405386560042026c32b00bd012e333851d00990096061802503a609d4997403f83ba076c01a40118022017a014c2d70005006e09c89e68027006c2389229003e004c2cd805300b206c4015828d048a00fc35e80870bba00f40148051059644e4313403f851a004c2cd8053035a012c00340138036014c009828d007e0094997919f004e015e3fe802e80ab010c43f811f265d004e00d8053002600fc146919f004900fe0fd801a8027015c00d8209008600fc02a805300260a44061932f10fe44cc0e98f070bda0ce40ad8e2d019d015e01f801b08e2014c914802500ab0af405e403f803611c4914805500a60a3401f81d304de4cba02ac0510006031c029808f05aa006c00c80c70086014c06181c301ea21fa01fc1af02fd006e00d815f00bd006e009803f0035014e00980db02f2007c91e913903fe006a028c2850292000a009c0530056091412380130086030c3ba801f0db601649c3814b265e21fc2f6805500a20b5c31a804108de00bc0c7913880ab00ac16682d50236000c48a81b902fd014e0098043003e016430b40418006087c095401380821dd409680130097030c012932f10fe17a40158247048a03e401482d505ae01442fc90d70095014606181c3018a398a025c0c32152059c24d80d51cc500a6997800303520782009c77501864cbc01281d304ea000c1428013098a00ac02e82cb048e0414377804b014e0a3a009c775018600940e9932f04ea000c01480070d7a021c02c801304be045c948402981861dd443f932f0572055c78385ff02e200a47f84041813e47e405f80c120e2010416a800303520522024c0c509b2035201fd019005500ee120802a8047008c01540398596000a017c1f1005300a40518035005200c405984712452012429180190152199482d80950182111c3518eb7089a0212014c039007e00d4017803b14fe27d402780291501013e333804d888e03743c387a9222900ee01c804d007e00bc0608035042211c400c922913f24f1c01d8eb70cce1a8c2268a7a809b288400c8a24807300e401fc51d0a4228842388a268073177c01a802f0422030401c8063007e283201cd0b1005e00d410884712452113401c8035009a27f450580e313d101362ef80c1007f136475d8553003d00e6238803513f607745098017226229b41d180d2805f416c0fb803f0072148401a80b3005e446c50683230e5e1dfa022c2d5000500be070803f0072148401a80b3005e29dc50583230f0e1a4c07380710746293a017c03f005e0684506402f8072110430e9229007e177c29083a301fe00ba01fc039007e011453f86670a4200d405982370da21dfc2b1918301fe0e8c5354045807200fc29080350166006411b86d30f4e131c01b8a76807f00ec00c81f680772a1c2388a7e8073416c510403592ce256c238896d020e032c333803512ae00e44b2844522de1e9c3c1801912d60c8c4ac403992b6259c238810712da00d44ab81f1018248a405a81b2806f061422a801f05c242ac45e8126806b416c4b3402f8a36116c7f5401781721e244604003805e000c00b905b0192077401a80bb0746015c01b807100c100de00b802f0006416c06492fb007e05dc02780b1216210fc0ee90f6806b005c0278037005e000c1c880e12162032422680b1007e05ec3aa86912269005e0178035000600dc00b90b1089a054a01ac017005e00d4858844d0746006407280370cca000c28e803918221a8c5c440398006005c058803703ba033200bc02f006a42c4226905b074611c40f2801901ca00dc332800300022afc560851d0a7e09dc301862f0726179c39885e11bba005a01ac02f25f600e4017905b006900e60178471245200dc00c80e509b2146c01c80ed17ee2fec2208feb08b6050a01cc003005e006428d80e509b211c491480710072021c0748e3a807301a40174037805e416c017801901ca11c40488b3509b22b240018c0f01d2184c1074035805e11c40754003805e0064072809b1302136401a895d043e000a01ac02f20b625cc23889b30136265428f80c302ba03044d48eb3004e3a1408585ed028900ce84f8043114100be5c68099005e309c4d686130e8602cc604402f971a26b403182d91586040c0ee873302ea00bc2d9801f1142190c033843f21ed00be3998b8d165e26b401782d9158607740818529043e28cc01980e700ce4182019c1750d1a1abc0cd810b227100be00f800b00bd) (ReplayFast.packedGroup 5 0x760078007002a0044001801f000a002c15082ad003a2a1c16c89f8803b005409693bd02ca291200ac00f0022000c30e80150032000428f801d01ed006e15780608003003c0bc80c31cc602bc059905b000100560088003002a006c00ec01f002e018200dc015001e001c0088003003a007c030800b00f60a8400d809d001a020a00dc12d003500760088003005e007c00282ad0015006e03293bd0119005630e800f0022030c001851f0036007c03d8f63004200742ce80148043030c001812322520b34006817f027600f200ec011001e007c03e8007000607cc035802315f9006e007851f0186004c002812d03d500560618f711e66010c015400f801e05e400c84710006004400f800b0082013c82d8027027e005200bc2af0015003e00780110006007c0058bdd055e2c5a007c011001e000c096801f02ca4ef40058b1d05422e7a007c011001e1874001801f00160104027807b227204fc0068015802a04c402e81f2801f1874001805f001e09ac04e803303e6007c011805d00760142007c05f025a000c9de801f1242002a001c00f08e2006402280030186004400f8179003a019c00581ad06a207d40f48037005a009c7698f6102b600ba001c00f0032014c0228471006201dc014801f02f2002c0d683510746000c58e89a317ca2f0c00b8bcc8007030c98e804500ee00c401c8019003607d401b8003004e008428e8072805300c4029847101a6265c0258ba6803b03dc0e18e62803700c44d080591749003e00e801f035a004c008801f0052002c031800f00920fac0f580450036001c036404980c60c1402485ed01aa3db2024c06100c63d840248f62803b04b400f8b17003a003c0268bdd175e07d400582a9173200dc89c401d962e007c510801d054e0acc5cc93bd17b901b603180a515fe2bf428f802b8bda3db200ac02b04da0052012c26d004901ae292802a80d309b40c0405d827a00aa02dc26d012d015e1368160801b0034015405584da167a028c26d0471013e13681e6808309b4478403f81ae00aa001c27f000500f61368262806f0a0c00140219ec600847a181091da900b610a90b10746403c21f8e2d0002020406c401582d201ec0c1803d01fa04dc02d81ed005a064429681870155003e3418002800b00140078a9700c2014429780150cce00fc02082d5006e04b40018b6b277a45bc59e87a10dea417c0274041807e00140078a970082013e1668b4680830c140028b1700560044009806100a214bc0078a97002a199c01782b5033e01743d393390f06460c5b18319078d00fe002806f16b50056028800f153a004401782d50006007c1aa801d0082)) (q (ReplayFast.packedGroup 3 0x7c89c90c500aa01f403d8006800b0044004800f002200040098003000a008400f830500fa01ec15089b92272431402a8007807e07b2002c001000600d415680048003003c0618003002200540038471003200040bc861901ee002c023801b021d002e0078007003211c4008800101ee00540018521003e005c5b04007801e001c00a80110026000c00e85df003e002c15282af000a01ec00682d9059e2a3489c813f00d100360028057001a2a7200ec00f000e005400880130006007400f800b00f6008418282a100460b641678acf004a016c86240239606003461b4021803e01f4001812d013a008c0b2806b03e5) (ReplayFast.packedGroup 0 0x220014004800f00220004009800305620a9415780351306))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28372 : (runProg 6 (evenMask 217) (s28372,get4 s28372 0) p28372).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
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
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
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
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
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
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h48 h72 h82 h84 h86 h88 h94 h96 h102 h104 h106 h108
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u92 := (R u96 (R u94 (R u88 Z1643 88) 94) 96)
  have u80 := (R u96 (R u94 (R u88 Z1646 88) 94) 96)
  have u128 := (R u96 (R u94 (R u88 Z1647 88) 94) 96)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s28372 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4058 u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z965 u84 84),(R Z4924 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2229,Z5549,Z2229,Z2229⟩,⟨Z3124,Z6746,Z3124,Z3124⟩⟩,⟨⟨(R Z189 u72 72),(R Z4276 u86 86),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1324,(R Z5053 u48 48),Z1324,Z1324⟩,⟨(R u113 Z2527 113),(R Z5815 u102 102),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3357,(R Z6978 u92 92),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z446 65),Z4560,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u106 Z1752 106),Z5190,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2707 49),Z6131,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3613,(R (R Z7192 u18 18) u82 82),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4770 u72 72) u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1932,(R (R Z5323 u48 48) u86 86),Z1932,Z1932⟩,⟨(R u49 Z2920 49),(R Z6492 u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3828,(R Z7570 u92 92),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4108 u48 48),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1063,(R (R Z4948 u48 48) u86 86),Z1063,Z1063⟩,⟨Z2295,Z5579,Z2295,Z2295⟩,⟨Z3188,(R Z6820 u92 92),Z3188,Z3188⟩⟩,⟨⟨(R u65 Z232 65),(R Z4312 u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1396,(R Z5074 u86 86),Z1396,Z1396⟩,⟨(R u49 Z2544 49),(R Z5864 u48 48),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3420,Z7007,Z3420,Z3420⟩⟩,⟨⟨Z496,(R Z4620 u102 102),Z496,Z496⟩,⟨Z1812,(R (R Z5213 u84 84) u102 102),Z1812,Z1812⟩,⟨Z2769,(R (R Z6176 u18 18) u82 82),Z2769,Z2769⟩,⟨Z3665,(R (R Z7225 u18 18) u82 82),Z3665,Z3665⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z4797 u72 72) u86 86),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z2029,(R (R Z5359 u48 48) u86 86),Z2029,Z2029⟩,⟨(R Z2988 u42 42),Z6572,(R Z2988 u42 42),(R Z2988 u42 42)⟩,⟨Z3873,(R Z7650 u92 92),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4154 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1158 88),Z4988,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2356,(R Z5755 u102 102),Z2356,Z2356⟩,⟨(R u94 Z3223 94),(R (R Z6884 u18 18) u82 82),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),Z4366,(R (R (R Z297 u72 72) u86 86) u102 102),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨(R u94 Z1480 94),Z5110,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2622 113),Z6000,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3467,(R (R Z7037 u18 18) u82 82),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z545 79),Z4698,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1843 u40 40),(R Z5245 u84 84),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u63 Z2815 63),(R (R Z6220 u18 18) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3706,(R (R Z7254 u18 18) u82 82),Z3706,Z3706⟩⟩,⟨⟨(R u15 Z731 15),(R Z4862 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z2108 u42 42),(R (R Z5388 u86 86) u102 102),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3013,Z6623,Z3013,Z3013⟩,⟨(R Z3978 u72 72),(R Z7743 u108 108),(R Z3978 u72 72),(R Z3978 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4216 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1273,(R Z5026 u102 102),Z1273,Z1273⟩,⟨(R Z2398 u102 102),(R Z5790 u102 102),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3260 127),(R (R Z6914 u18 18) u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z349 u72 72),Z4448,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5157 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2670,Z6064,Z2670,Z2670⟩,⟨Z3553,(R Z7116 u92 92),Z3553,Z3553⟩⟩,⟨⟨Z585,(R (R Z4742 u72 72) u102 102),Z585,Z585⟩,⟨Z1892,(R (R Z5284 u84 84) u102 102),Z1892,Z1892⟩,⟨(R Z2881 u24 24),(R Z6331 u108 108),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3747,(R (R (R Z7284 u18 18) u82 82) u108 108),Z3747,Z3747⟩⟩,⟨⟨Z811,(R (R Z4894 u48 48) u72 72),Z811,Z811⟩,⟨(R u106 Z2182 106),(R Z5415 u86 86),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3073,(R Z6684 u108 108),Z3073,Z3073⟩,⟨(R Z4018 u72 72),(R Z7810 u108 108),(R Z4018 u72 72),(R Z4018 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4066,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z978,(R Z4931 u84 84),Z978,Z978⟩,⟨(R Z2237 u108 108),(R (R Z5555 u48 48) u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3151 127),(R (R (R Z6752 u18 18) u82 82) u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R Z4284 u86 86),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1343,(R (R Z5057 u84 84) u86 86),Z1343,Z1343⟩,⟨(R u113 Z2531 113),(R Z5828 u48 48),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3380,Z6992,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z452 65),Z4580,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1765,(R (R Z5195 u84 84) u86 86),Z1765,Z1765⟩,⟨(R u113 Z2732 113),Z6140,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3635,(R (R Z7198 u18 18) u82 82),Z3635,Z3635⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4776 u72 72) u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1942,(R Z5332 u86 86),Z1942,Z1942⟩,⟨(R u113 Z2940 113),Z6540,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3832,Z7589,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4122 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1070 u86 86),Z4966,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2319,Z5584,Z2319,Z2319⟩,⟨(R Z3200 u30 30),(R Z6827 u92 92),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u65 Z239 65),Z4320,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1403,(R (R Z5079 u86 86) u102 102),Z1403,Z1403⟩,⟨(R u113 Z2568 113),(R Z5871 u48 48),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3439,Z7014,Z3439,Z3439⟩⟩,⟨⟨(R u106 Z501 106),Z4638,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1817,(R Z5225 u84 84),Z1817,Z1817⟩,⟨Z2781,(R (R (R Z6188 u18 18) u82 82) u92 92),Z2781,Z2781⟩,⟨Z3677,(R (R (R Z7230 u18 18) u82 82) u92 92),Z3677,Z3677⟩⟩,⟨⟨Z704,(R (R Z4817 u72 72) u102 102),Z704,Z704⟩,⟨(R u104 Z2073 104),(R Z5374 u86 86),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2992,Z6587,Z2992,Z2992⟩,⟨Z3878,(R Z7664 u92 92),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4172,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1167,(R Z4998 u48 48),Z1167,Z1167⟩,⟨(R (R Z2369 u42 42) u48 48),(R Z5759 u102 102),(R (R Z2369 u42 42) u48 48),(R (R Z2369 u42 42) u48 48)⟩,⟨(R u63 Z3235 63),(R Z6896 u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z302 15),Z4392,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1499 u95 95),Z5114,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2633 113),(R Z6012 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3505,(R (R Z7043 u18 18) u82 82),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z556 79),(R Z4712 u48 48),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u104 Z1850 104),(R (R Z5268 u84 84) u102 102),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u127 Z2837 127),(R (R Z6228 u18 18) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3725,(R (R Z7259 u18 18) u82 82),Z3725,Z3725⟩⟩,⟨⟨(R u15 Z739 15),(R Z4866 u72 72),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u106 Z2115 106),(R Z5394 u86 86),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3037 63),(R Z6656 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨(R (R Z3988 u72 72) u86 86),Z7757,(R (R Z3988 u72 72) u86 86),(R (R Z3988 u72 72) u86 86)⟩⟩⟩,⟨⟨⟨Z146,(R Z4232 u84 84),Z146,Z146⟩,⟨Z1286,(R Z5032 u48 48),Z1286,Z1286⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5802 u102 102),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3269 63),Z6930,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4460,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5162 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2684,Z6072,Z2684,Z2684⟩,⟨Z3564,(R Z7165 u108 108),Z3564,Z3564⟩⟩,⟨⟨Z593,(R Z4748 u72 72),Z593,Z593⟩,⟨Z1897,(R Z5301 u84 84),Z1897,Z1897⟩,⟨(R (R Z2885 u24 24) u40 40),Z6412,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3767,(R (R Z7288 u18 18) u82 82),Z3767,Z3767⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4904 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z5505 u48 48),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z3086,Z6696,Z3086,Z3086⟩,⟨(R Z4032 u72 72),(R Z7848 u108 108),(R Z4032 u72 72),(R Z4032 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4074,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z995 u24 24),(R Z4935 u84 84),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2250,Z5561,Z2250,Z2250⟩,⟨(R u127 Z3162 127),(R (R Z6761 u18 18) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4296 u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1382,(R (R Z5064 u84 84) u102 102),Z1382,Z1382⟩,⟨(R u113 Z2535 113),(R Z5834 u48 48),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3395,Z6997,Z3395,Z3395⟩⟩,⟨⟨Z476,(R Z4600 u102 102),Z476,Z476⟩,⟨Z1787,(R (R Z5200 u84 84) u86 86),Z1787,Z1787⟩,⟨(R u113 Z2743 113),Z6155,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3642,(R (R (R Z7215 u18 18) u82 82) u92 92),Z3642,Z3642⟩⟩,⟨⟨Z669,(R (R Z4782 u72 72) u84 84),Z669,Z669⟩,⟨Z1977,(R Z5338 u86 86),Z1977,Z1977⟩,⟨(R u113 Z2952 113),(R Z6552 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3848,Z7604,Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4132,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1086,Z4974,Z1086,Z1086⟩,⟨Z2339,(R Z5623 u102 102),Z2339,Z2339⟩,⟨Z3208,(R Z6851 u108 108),Z3208,Z3208⟩⟩,⟨⟨Z262,(R Z4336 u102 102),Z262,Z262⟩,⟨Z1410,(R (R Z5084 u48 48) u86 86),Z1410,Z1410⟩,⟨(R u113 Z2573 113),Z5959,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3454,(R Z7028 u108 108),Z3454,Z3454⟩⟩,⟨⟨Z506,Z4676,Z506,Z506⟩,⟨Z1822,(R Z5232 u84 84),Z1822,Z1822⟩,⟨(R (R Z2802 u86 86) u102 102),(R (R Z6200 u18 18) u82 82),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3684,(R (R (R Z7235 u18 18) u82 82) u92 92),Z3684,Z3684⟩⟩,⟨⟨(R u94 Z714 94),(R Z4824 u72 72),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u104 (R (R Z2080 u72 72) u102 102) 104),(R Z5379 u86 86),(R u104 (R (R Z2080 u72 72) u102 102) 104),(R u104 (R (R Z2080 u72 72) u102 102) 104)⟩,⟨Z3002,Z6600,Z3002,Z3002⟩,⟨Z3882,(R (R Z7680 u92 92) u108 108),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4180,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1235,(R Z5017 u48 48),Z1235,Z1235⟩,⟨Z2378,Z5774,Z2378,Z2378⟩,⟨(R u63 Z3240 63),(R (R Z6904 u18 18) u82 82),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4406 u48 48),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u94 Z1533 94),(R Z5129 u102 102),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2645,Z6023,Z2645,Z2645⟩,⟨Z3528,(R (R Z7049 u18 18) u82 82),Z3528,Z3528⟩⟩,⟨⟨Z569,(R Z4720 u48 48),Z569,Z569⟩,⟨(R u104 Z1857 104),(R Z5275 u84 84),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u127 Z2847 127),Z6271,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3735,(R (R Z7264 u18 18) u82 82),Z3735,Z3735⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z4872 u48 48) u72 72) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u106 Z2168 106),(R (R Z5404 u48 48) u86 86),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3051 127),Z6667,(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨(R Z3996 u72 72),Z7764,(R Z3996 u72 72),(R Z3996 u72 72)⟩⟩⟩,⟨⟨⟨Z160,(R Z4250 u84 84),Z160,Z160⟩,⟨Z1292,(R Z5043 u48 48),Z1292,Z1292⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R Z5807 u48 48) u102 102),(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩,⟨Z3321,Z6965,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z411 1),Z4468,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5168 u48 48),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2695 u84 84),Z6088,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3575,(R (R Z7178 u18 18) u82 82),Z3575,Z3575⟩⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R (R Z4752 u72 72) u86 86),(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R Z1918 u102 102),(R (R Z5307 u48 48) u84 84),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u88 Z2892 88),(R Z6455 u92 92),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3797,(R (R Z7292 u18 18) u82 82),Z3797,Z3797⟩⟩,⟨⟨Z922,Z4915,Z922,Z922⟩,⟨Z2191,(R Z5517 u48 48),Z2191,Z2191⟩,⟨Z3094,(R Z6719 u92 92),Z3094,Z3094⟩,(R (R Z4036 u48 48) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4098,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1037,(R Z4940 u86 86),Z1037,Z1037⟩,⟨(R (R Z2263 u42 42) u48 48),Z5572,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨(R u127 Z3166 127),(R Z6774 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4304 u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1389 u92 92) u95 95),(R Z5070 u84 84),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R u113 Z2540 113),(R Z5857 u48 48),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3413,Z7001,Z3413,Z3413⟩⟩,⟨⟨(R Z485 u42 42),(R Z4612 u102 102),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1796,(R (R Z5205 u84 84) u86 86),Z1796,Z1796⟩,⟨Z2753,Z6164,Z2753,Z2753⟩,⟨Z3649,(R (R Z7221 u18 18) u82 82),Z3649,Z3649⟩⟩,⟨⟨Z689,(R (R (R Z4790 u72 72) u86 86) u102 102),Z689,Z689⟩,⟨(R u104 Z2006 104),(R (R Z5348 u48 48) u86 86),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2958 113),Z6563,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3861,(R Z7644 u92 92),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4140,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1129,Z4981,Z1129,Z1129⟩,⟨Z2344,(R Z5668 u48 48),Z2344,Z2344⟩,⟨(R u94 Z3213 94),(R Z6877 u108 108),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z272,Z4352,Z272,Z272⟩,⟨(R Z1470 u30 30),(R Z5093 u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2597 49),(R Z5984 u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3460,Z7033,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z531 15),Z4688,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1832,(R (R Z5238 u84 84) u102 102),Z1832,Z1832⟩,⟨Z2806,(R (R Z6212 u18 18) u82 82),Z2806,Z2806⟩,⟨Z3699,(R (R Z7249 u18 18) u82 82),Z3699,Z3699⟩⟩,⟨⟨(R Z719 u80 80),(R Z4836 u72 72),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z2096,(R (R Z5384 u86 86) u102 102),Z2096,Z2096⟩,⟨Z3006,(R Z6612 u108 108),Z3006,Z3006⟩,⟨Z3918,Z7733,Z3918,Z3918⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4194 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1259,(R Z5021 u102 102),Z1259,Z1259⟩,⟨(R u106 Z2386 106),(R Z5783 u48 48),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3254 127),(R (R Z6909 u18 18) u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4420,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u96 (R u94 Z1542 94) 96),Z5152,(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨Z2665,Z6043,Z2665,Z2665⟩,⟨Z3538,(R Z7070 u92 92),Z3538,Z3538⟩⟩,⟨⟨Z580,(R (R Z4734 u72 72) u84 84),Z580,Z580⟩,⟨Z1871,(R (R Z5280 u84 84) u102 102),Z1871,Z1871⟩,⟨Z2855,Z6292,Z2855,Z2855⟩,⟨Z3741,(R (R Z7270 u18 18) u82 82),Z3741,Z3741⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R Z4877 u72 72),(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨(R u106 Z2172 106),(R Z5409 u86 86),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3062 127),(R Z6676 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨(R Z4010 u72 72),(R Z7788 u108 108),(R Z4010 u72 72),(R Z4010 u72 72)⟩⟩⟩,⟨⟨⟨Z165,(R Z4260 u86 86),Z165,Z165⟩,⟨(R (R Z1310 u18 18) u30 30),Z5048,(R (R Z1310 u18 18) u30 30),(R (R Z1310 u18 18) u30 30)⟩,⟨(R u49 Z2518 49),(R (R Z5811 u48 48) u102 102),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3347,(R Z6973 u92 92),Z3347,Z3347⟩⟩,⟨⟨(R u65 Z434 65),Z4504,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1734 u42 42),(R Z5183 u48 48),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2699 u84 84),(R (R Z6103 u18 18) u82 82),(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3593,(R (R Z7186 u18 18) u82 82),Z3593,Z3593⟩⟩,⟨⟨(R u15 Z630 15),(R Z4760 u72 72),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1923,(R Z5311 u84 84),Z1923,Z1923⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6464 u92 92),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,⟨Z3816,(R Z7389 u108 108),Z3816,Z3816⟩⟩,⟨⟨Z941,Z4919,Z941,Z941⟩,⟨Z2199,Z5545,Z2199,Z2199⟩,⟨(R (R Z3119 u92 92) u128 128),Z6728,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩,(R Z4046 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4060 u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z966 u84 84),(R Z4925 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2231,Z5550,Z2231,Z2231⟩,⟨(R u63 Z3127 63),(R (R Z6748 u18 18) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4278 u86 86) u102 102),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u94 Z1333 94),Z5054,(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R u113 Z2528 113),(R Z5816 u102 102),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3359,(R Z6979 u92 92),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z447 65),Z4572,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u106 Z1753 106),Z5192,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2719 49),Z6135,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3620,(R (R Z7193 u18 18) u82 82),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4771 u72 72) u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1933,(R Z5327 u86 86),Z1933,Z1933⟩,⟨(R u49 Z2921 49),Z6535,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3829,(R Z7576 u92 92),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4112,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1064,(R Z4949 u86 86),Z1064,Z1064⟩,⟨Z2300,(R Z5581 u48 48),Z2300,Z2300⟩,⟨Z3194,(R (R Z6824 u92 92) u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z233 65),Z4314,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1397,(R Z5075 u86 86),Z1397,Z1397⟩,⟨(R u49 Z2546 49),(R Z5865 u48 48),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3432,Z7010,Z3432,Z3432⟩⟩,⟨⟨(R u106 Z498 106),Z4628,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1813,(R (R Z5218 u48 48) u84 84),Z1813,Z1813⟩,⟨Z2773,(R (R Z6184 u18 18) u82 82),Z2773,Z2773⟩,⟨Z3666,(R (R Z7226 u18 18) u82 82),Z3666,Z3666⟩⟩,⟨⟨(R Z697 u30 30),(R (R Z4798 u72 72) u86 86),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u104 Z2061 104),(R Z5360 u86 86),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R Z2989 u42 42),Z6579,(R Z2989 u42 42),(R Z2989 u42 42)⟩,⟨Z3874,(R Z7657 u92 92),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4156 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1159 88),Z4989,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2357,(R Z5756 u102 102),Z2357,Z2357⟩,⟨(R Z3224 u128 128),(R Z6889 u92 92),(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4370,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u94 Z1481 94),(R Z5111 u48 48),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2623 113),Z6007,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3498,(R (R Z7038 u18 18) u82 82),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z550 79),Z4700,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u104 Z1845 104),(R Z5246 u84 84),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u63 Z2820 63),(R (R Z6223 u18 18) u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3716,(R (R Z7255 u18 18) u82 82),Z3716,Z3716⟩⟩,⟨⟨(R u15 Z732 15),(R Z4863 u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u106 Z2110 106),(R (R Z5389 u86 86) u102 102),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3018,Z6624,Z3018,Z3018⟩,⟨(R Z3980 u72 72),Z7744,(R Z3980 u72 72),(R Z3980 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4218 u84 84) u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1282,(R Z5027 u102 102),Z1282,Z1282⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5791 u102 102),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R Z6915 u18 18) u82 82),(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩,⟨⟨(R Z374 u24 24),Z4450,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1659,(R Z5159 u102 102),Z1659,Z1659⟩,⟨Z2671,Z6067,Z2671,Z2671⟩,⟨Z3559,Z7129,Z3559,Z3559⟩⟩,⟨⟨Z586,(R Z4745 u72 72),Z586,Z586⟩,⟨Z1893,(R (R Z5288 u48 48) u84 84),Z1893,Z1893⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6332 u108 108),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3756,(R (R (R Z7285 u18 18) u82 82) u108 108),Z3756,Z3756⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4898 u48 48) u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z5416 u86 86),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z3074,(R Z6688 u108 108),Z3074,Z3074⟩,⟨(R Z4020 u72 72),Z7813,(R Z4020 u72 72),(R Z4020 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4068,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z979,(R Z4932 u84 84),Z979,Z979⟩,⟨(R Z2238 u108 108),(R Z5556 u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3152 127),(R (R Z6754 u18 18) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z194,(R Z4290 u86 86),Z194,Z194⟩,⟨Z1364,(R Z5059 u84 84),Z1364,Z1364⟩,⟨(R u113 Z2532 113),Z5829,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3392,Z6993,Z3392,Z3392⟩⟩,⟨⟨Z459,Z4588,Z459,Z459⟩,⟨Z1770,(R (R Z5196 u84 84) u86 86),Z1770,Z1770⟩,⟨(R u113 Z2733 113),Z6147,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3637,(R (R Z7199 u18 18) u82 82),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4779 u72 72) u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1943,(R Z5334 u86 86),Z1943,Z1943⟩,⟨(R u113 Z2943 113),Z6547,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3842,Z7591,Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4126 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1071 u86 86),Z4969,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2326,Z5585,Z2326,Z2326⟩,⟨(R Z3201 u30 30),(R Z6828 u92 92),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z244,Z4322,Z244,Z244⟩,⟨Z1404,(R Z5080 u86 86),Z1404,Z1404⟩,⟨(R u113 Z2569 113),Z5872,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3445,Z7015,Z3445,Z3445⟩⟩,⟨⟨(R u106 Z503 106),Z4640,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1818,(R (R Z5226 u84 84) u102 102),Z1818,Z1818⟩,⟨Z2790,(R (R Z6195 u18 18) u82 82),Z2790,Z2790⟩,⟨Z3680,(R (R (R Z7232 u18 18) u82 82) u92 92),Z3680,Z3680⟩⟩,⟨⟨(R u94 Z705 94),(R Z4821 u72 72),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u104 (R Z2077 u102 102) 104),(R Z5376 u86 86),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u106 Z2994 106),Z6591,(R u106 Z2994 106),(R u106 Z2994 106)⟩,⟨Z3879,(R Z7665 u92 92),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4174 u48 48),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1181 u95 95),(R Z5012 u102 102),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R (R Z2370 u42 42) u48 48),(R Z5760 u102 102),(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨(R u63 Z3236 63),Z6899,(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4400,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u96 (R u94 Z1527 94) 96),(R Z5118 u102 102),(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨(R u113 Z2634 113),Z6015,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3508,(R (R Z7044 u18 18) u82 82),Z3508,Z3508⟩⟩,⟨⟨(R u79 Z557 79),(R Z4714 u48 48),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u104 Z1851 104),(R Z5269 u84 84),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u127 Z2840 127),(R (R Z6231 u18 18) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3726,(R (R (R Z7260 u18 18) u82 82) u108 108),Z3726,Z3726⟩⟩,⟨⟨(R u15 Z741 15),(R Z4867 u72 72),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u106 Z2116 106),(R Z5395 u86 86),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3045 127),Z6659,(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨(R Z3990 u72 72),(R Z7759 u108 108),(R Z3990 u72 72),(R Z3990 u72 72)⟩⟩⟩,⟨⟨⟨Z155,(R (R Z4238 u48 48) u84 84),Z155,Z155⟩,⟨Z1287,Z5034,Z1287,Z1287⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5803 u48 48) u102 102),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3317,Z6931,Z3317,Z3317⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4462,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5163 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2687,Z6080,Z2687,Z2687⟩,⟨Z3566,(R (R Z7173 u18 18) u82 82),Z3566,Z3566⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z4749 u72 72),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1911,(R (R Z5303 u48 48) u84 84),Z1911,Z1911⟩,⟨Z2886,(R Z6431 u108 108),Z2886,Z2886⟩,⟨Z3773,(R (R Z7289 u18 18) u82 82),Z3773,Z3773⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4905 u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u106 Z2187 106),Z5511,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3087,Z6703,Z3087,Z3087⟩,⟨(R (R Z4033 u48 48) u72 72),Z7849,(R (R Z4033 u48 48) u72 72),(R (R Z4033 u48 48) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4086 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z996 u18 18) u24 24),(R Z4936 u84 84),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z2251,(R Z5562 u48 48),Z2251,Z2251⟩,⟨(R u127 Z3163 127),(R (R Z6762 u18 18) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4298 u48 48) u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1383,(R Z5065 u84 84),Z1383,Z1383⟩,⟨(R u113 Z2536 113),(R Z5853 u48 48),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3397,Z6998,Z3397,Z3397⟩⟩,⟨⟨(R Z482 u42 42),(R Z4604 u102 102),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1788,(R (R Z5202 u84 84) u86 86),Z1788,Z1788⟩,⟨(R u113 Z2744 113),Z6156,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3644,(R (R Z7217 u18 18) u82 82),Z3644,Z3644⟩⟩,⟨⟨Z671,(R (R Z4783 u72 72) u84 84),Z671,Z671⟩,⟨(R Z2001 u40 40),(R Z5339 u86 86),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2953 113),Z6555,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3854,Z7611,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4134,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1097 u18 18) u24 24) u30 30),(R Z4975 u48 48),(R (R (R Z1097 u18 18) u24 24) u30 30),(R (R (R Z1097 u18 18) u24 24) u30 30)⟩,⟨Z2341,(R Z5643 u48 48),Z2341,Z2341⟩,⟨Z3209,Z6854,Z3209,Z3209⟩⟩,⟨⟨Z263,Z4340,Z263,Z263⟩,⟨Z1414,(R Z5085 u86 86),Z1414,Z1414⟩,⟨(R u113 Z2575 113),(R (R Z5963 u18 18) u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3455,(R Z7029 u108 108),Z3455,Z3455⟩⟩,⟨⟨Z512,(R Z4678 u48 48),Z512,Z512⟩,⟨Z1826,(R Z5233 u84 84),Z1826,Z1826⟩,⟨(R (R Z2803 u86 86) u102 102),(R (R Z6203 u18 18) u82 82),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3686,(R (R (R Z7236 u18 18) u82 82) u92 92),Z3686,Z3686⟩⟩,⟨⟨Z715,(R Z4825 u72 72),Z715,Z715⟩,⟨(R u104 (R Z2081 u72 72) 104),(R Z5380 u86 86),(R u104 (R Z2081 u72 72) 104),(R u104 (R Z2081 u72 72) 104)⟩,⟨(R u106 Z3003 106),Z6607,(R u106 Z3003 106),(R u106 Z3003 106)⟩,⟨Z3884,(R Z7683 u92 92),Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z113,Z4184,Z113,Z113⟩,⟨Z1236,Z5018,Z1236,Z1236⟩,⟨(R u106 Z2380 106),(R Z5775 u48 48),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3244 63),(R (R (R Z6905 u18 18) u82 82) u92 92),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4408 u48 48),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u94 Z1536 94),(R Z5148 u102 102),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2647,Z6032,Z2647,Z2647⟩,⟨Z3531,(R (R Z7050 u18 18) u82 82),Z3531,Z3531⟩⟩,⟨⟨Z573,Z4726,Z573,Z573⟩,⟨Z1860,(R Z5276 u84 84),Z1860,Z1860⟩,⟨(R u127 Z2849 127),(R Z6275 u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3737,(R (R Z7266 u18 18) u82 82),Z3737,Z3737⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4873 u72 72) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u106 Z2169 106),(R Z5405 u86 86),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u127 Z3056 127),Z6668,(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨(R Z3998 u72 72),Z7768,(R Z3998 u72 72),(R Z3998 u72 72)⟩⟩⟩,⟨⟨⟨Z161,(R Z4252 u84 84),Z161,Z161⟩,⟨Z1298,Z5044,Z1298,Z1298⟩,⟨(R u49 Z2509 49),(R Z5808 u102 102),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3324,Z6969,Z3324,Z3324⟩⟩,⟨⟨(R u1 Z414 1),(R Z4498 u48 48),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5170,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2696 u84 84),Z6093,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3578,(R (R (R Z7183 u18 18) u82 82) u108 108),Z3578,Z3578⟩⟩,⟨⟨Z618,(R Z4754 u72 72),Z618,Z618⟩,⟨(R Z1919 u102 102),(R (R Z5308 u48 48) u84 84),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6456 u92 92),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3799,(R Z7333 u92 92),Z3799,Z3799⟩⟩,⟨⟨Z926,Z4916,Z926,Z926⟩,⟨Z2192,(R Z5528 u48 48),Z2192,Z2192⟩,⟨Z3096,Z6721,Z3096,Z3096⟩,(R Z4038 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4100,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1046,(R Z4942 u86 86),Z1046,Z1046⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z5573 u48 48),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3175,(R Z6781 u92 92),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z225 65),(R Z4306 u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z5071 u84 84),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨Z2541,(R Z5858 u48 48),Z2541,Z2541⟩,⟨Z3415,Z7003,Z3415,Z3415⟩⟩,⟨⟨Z486,(R Z4613 u102 102),Z486,Z486⟩,⟨Z1799,(R (R Z5206 u84 84) u86 86),Z1799,Z1799⟩,⟨Z2755,Z6168,Z2755,Z2755⟩,⟨Z3651,(R (R (R Z7222 u18 18) u82 82) u108 108),Z3651,Z3651⟩⟩,⟨⟨(R Z692 u30 30),(R (R Z4791 u72 72) u86 86),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u104 Z2007 104),(R Z5349 u86 86),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2965,Z6564,Z2965,Z2965⟩,⟨Z3863,(R (R Z7647 u92 92) u108 108),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4142,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1153 u24 24),(R Z4982 u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2345,(R (R Z5676 u48 48) u102 102),Z2345,Z2345⟩,⟨Z3220,Z6881,Z3220,Z3220⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R Z4354 u48 48),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨(R Z1471 u30 30),Z5105,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2598 49),Z5991,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3462,Z7034,Z3462,Z3462⟩⟩,⟨⟨(R u79 Z539 79),Z4692,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1833,(R Z5241 u84 84),Z1833,Z1833⟩,⟨(R u63 Z2808 63),(R (R (R Z6215 u18 18) u82 82) u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3701,(R (R Z7251 u18 18) u82 82),Z3701,Z3701⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4840 u72 72) u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z2104 u42 42),(R (R Z5385 u86 86) u102 102),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u106 Z3007 106),Z6615,(R u106 Z3007 106),(R u106 Z3007 106)⟩,⟨(R Z3959 u48 48),(R Z7736 u108 108),(R Z3959 u48 48),(R Z3959 u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4200 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1260,(R Z5023 u102 102),Z1260,Z1260⟩,⟨(R u106 Z2387 106),(R Z5784 u48 48),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3255 127),(R (R Z6911 u18 18) u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4422,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u94 (R Z1551 u86 86) 94),(R Z5153 u48 48),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨Z2666,(R Z6055 u92 92),Z2666,Z2666⟩,⟨Z3540,(R Z7095 u92 92),Z3540,Z3540⟩⟩,⟨⟨Z581,(R (R Z4735 u72 72) u86 86),Z581,Z581⟩,⟨Z1873,(R (R (R Z5281 u48 48) u84 84) u102 102),Z1873,Z1873⟩,⟨Z2859,Z6311,Z2859,Z2859⟩,⟨Z3742,(R (R Z7281 u18 18) u82 82),Z3742,Z3742⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4879 u48 48) u72 72),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u106 Z2179 106),(R (R Z5412 u48 48) u86 86),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z3063 127),(R Z6679 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨(R Z4012 u72 72),(R Z7789 u108 108),(R Z4012 u72 72),(R Z4012 u72 72)⟩⟩⟩,⟨⟨⟨Z176,(R Z4262 u86 86),Z176,Z176⟩,⟨(R Z1311 u30 30),Z5049,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u49 Z2524 49),(R (R Z5812 u48 48) u102 102),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3351,(R Z6974 u92 92),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z437 65),Z4508,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1735,(R Z5187 u48 48),Z1735,Z1735⟩,⟨Z2700,(R (R Z6104 u18 18) u82 82),Z2700,Z2700⟩,⟨Z3594,(R (R Z7187 u18 18) u82 82),Z3594,Z3594⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4764 u48 48) u72 72),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1929,(R Z5312 u84 84),Z1929,Z1929⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6472 u92 92),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3823,(R (R Z7429 u92 92) u108 108),Z3823,Z3823⟩⟩,⟨⟨Z960,Z4920,Z960,Z960⟩,⟨Z2209,Z5546,Z2209,Z2209⟩,⟨(R (R (R Z3120 u92 92) u108 108) u128 128),Z6729,(R (R (R Z3120 u92 92) u108 108) u128 128),(R (R (R Z3120 u92 92) u108 108) u128 128)⟩,(R Z4048 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4062,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z967 u84 84),(R Z4927 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2235,(R Z5553 u102 102),Z2235,Z2235⟩,⟨(R u63 Z3128 63),(R (R Z6749 u18 18) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4280 u86 86) u102 102),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R (R Z1338 u82 82) u92 92),Z5055,(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨(R u113 Z2529 113),Z5823,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3372,(R Z6980 u92 92),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z449 65),(R Z4574 u48 48),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u106 Z1758 106),(R (R Z5193 u84 84) u86 86),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2727 113),Z6136,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3632,(R (R Z7196 u18 18) u82 82),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4774 u72 72) u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1934,(R Z5330 u86 86),Z1934,Z1934⟩,⟨(R u49 Z2930 49),Z6536,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3830,(R Z7577 u92 92),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4116,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1065,(R Z4950 u86 86),Z1065,Z1065⟩,⟨Z2317,(R Z5582 u48 48),Z2317,Z2317⟩,⟨Z3198,(R Z6825 u92 92),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z237 65),Z4316,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1398,(R Z5076 u86 86),Z1398,Z1398⟩,⟨(R u49 Z2547 49),(R Z5869 u48 48),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3433,(R Z7011 u108 108),Z3433,Z3433⟩⟩,⟨⟨Z499,(R Z4634 u48 48),Z499,Z499⟩,⟨Z1814,(R Z5220 u84 84),Z1814,Z1814⟩,⟨Z2776,(R (R (R Z6185 u18 18) u82 82) u92 92),Z2776,Z2776⟩,⟨Z3668,(R (R (R Z7228 u18 18) u82 82) u92 92),Z3668,Z3668⟩⟩,⟨⟨Z702,(R (R Z4804 u72 72) u102 102),Z702,Z702⟩,⟨(R u104 Z2062 104),(R Z5361 u86 86),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R Z2990 u42 42),(R Z6583 u108 108),(R Z2990 u42 42),(R Z2990 u42 42)⟩,⟨Z3875,(R Z7658 u92 92),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4160,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1161 88),Z4990,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2358,(R (R Z5757 u48 48) u102 102),Z2358,Z2358⟩,⟨(R u63 Z3232 63),Z6891,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),Z4374,(R (R (R Z299 u72 72) u86 86) u102 102),(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨(R u94 Z1482 94),Z5112,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2624 113),Z6008,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3500,(R (R Z7040 u18 18) u82 82),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z551 79),Z4704,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1847,(R (R Z5249 u84 84) u102 102),Z1847,Z1847⟩,⟨(R u63 Z2826 63),(R (R Z6224 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3719,(R (R Z7256 u18 18) u82 82),Z3719,Z3719⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4864 u48 48) u72 72),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u106 Z2112 106),(R Z5392 u86 86),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3024 63),Z6628,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨(R (R Z3982 u72 72) u84 84),Z7746,(R (R Z3982 u72 72) u84 84),(R (R Z3982 u72 72) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4220 u84 84) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1283,(R Z5028 u102 102),Z1283,Z1283⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5792 u48 48) u102 102),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3265 63),(R (R Z6916 u18 18) u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4454 u48 48),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5160 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2678,Z6068,Z2678,Z2678⟩,⟨Z3561,Z7135,Z3561,Z3561⟩⟩,⟨⟨Z588,(R Z4746 u72 72),Z588,Z588⟩,⟨Z1894,(R Z5291 u84 84),Z1894,Z1894⟩,⟨(R (R Z2883 u24 24) u40 40),Z6339,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3763,(R (R (R Z7286 u18 18) u82 82) u108 108),Z3763,Z3763⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4899 u48 48) u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R u106 Z2184 106) u108 108),(R Z5417 u86 86),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨Z3083,Z6691,Z3083,Z3083⟩,⟨(R Z4028 u72 72),Z7817,(R Z4028 u72 72),(R Z4028 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4070,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z980,(R (R Z4933 u48 48) u84 84),Z980,Z980⟩,⟨(R Z2240 u108 108),(R Z5557 u102 102),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3153 127),(R (R Z6755 u18 18) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4292 u86 86),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1366,(R Z5060 u84 84),Z1366,Z1366⟩,⟨(R u113 Z2533 113),Z5831,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3393,Z6995,Z3393,Z3393⟩⟩,⟨⟨Z471,(R Z4590 u102 102),Z471,Z471⟩,⟨Z1783,(R (R Z5198 u84 84) u86 86),Z1783,Z1783⟩,⟨(R u113 Z2738 113),(R Z6151 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3639,(R (R Z7200 u18 18) u82 82),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4780 u48 48) u72 72) u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1944,(R (R Z5336 u48 48) u86 86),Z1944,Z1944⟩,⟨(R u113 Z2946 113),Z6548,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3843,Z7596,Z3843,Z3843⟩⟩⟩,⟨⟨⟨Z35,(R Z4128 u86 86),Z35,Z35⟩,⟨(R Z1072 u86 86),(R Z4970 u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2329,Z5586,Z2329,Z2329⟩,⟨(R Z3202 u30 30),(R Z6843 u108 108),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨Z247,Z4332,Z247,Z247⟩,⟨Z1408,(R Z5082 u86 86),Z1408,Z1408⟩,⟨(R u113 Z2570 113),(R Z5934 u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3451,Z7025,Z3451,Z3451⟩⟩,⟨⟨(R u106 Z504 106),Z4644,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1820,(R Z5230 u84 84),Z1820,Z1820⟩,⟨(R Z2800 u102 102),(R (R Z6196 u18 18) u82 82),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3682,(R (R (R (R Z7233 u18 18) u82 82) u92 92) u108 108),Z3682,Z3682⟩⟩,⟨⟨Z706,(R (R Z4822 u48 48) u72 72),Z706,Z706⟩,⟨(R u104 (R (R Z2078 u72 72) u102 102) 104),(R Z5377 u86 86),(R u104 (R (R Z2078 u72 72) u102 102) 104),(R u104 (R (R Z2078 u72 72) u102 102) 104)⟩,⟨Z2995,Z6595,Z2995,Z2995⟩,⟨Z3880,(R Z7666 u92 92),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4176 u48 48),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u96 (R u88 Z1217 88) 96),Z5015,(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R u106 Z2375 106),Z5762,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3238 63),(R (R Z6901 u18 18) u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4401,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u96 (R u94 Z1529 94) 96),Z5124,(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨(R u113 Z2635 113),Z6016,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3510,(R (R Z7047 u18 18) u82 82),Z3510,Z3510⟩⟩,⟨⟨Z562,(R Z4716 u48 48),Z562,Z562⟩,⟨Z1854,(R (R Z5273 u48 48) u84 84),Z1854,Z1854⟩,⟨(R u127 Z2841 127),(R (R Z6232 u18 18) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3729,(R (R Z7262 u18 18) u82 82),Z3729,Z3729⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4868 u72 72) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2135,(R Z5396 u86 86),Z2135,Z2135⟩,⟨(R u127 Z3049 127),Z6660,(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨(R Z3992 u72 72),(R Z7760 u108 108),(R Z3992 u72 72),(R Z3992 u72 72)⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4240 u48 48) u84 84),Z158,Z158⟩,⟨Z1288,Z5035,Z1288,Z1288⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5804 u102 102),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3318,(R Z6959 u92 92),Z3318,Z3318⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4464,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5164 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2690,(R Z6083 u108 108),Z2690,Z2690⟩,⟨Z3572,(R (R Z7175 u18 18) u82 82),Z3572,Z3572⟩⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R Z4750 u72 72),(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨Z1912,(R Z5305 u84 84),Z1912,Z1912⟩,⟨(R u104 Z2888 104),(R Z6432 u108 108),(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3793,(R (R Z7290 u18 18) u82 82),Z3793,Z3793⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4911,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R u106 Z2188 106) u108 108),(R Z5512 u102 102),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨Z3091,Z6713,Z3091,Z3091⟩,⟨(R (R Z4034 u48 48) u72 72),Z7852,(R (R Z4034 u48 48) u72 72),(R (R Z4034 u48 48) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4088 u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R Z4938 u86 86),Z1023,Z1023⟩,⟨Z2252,Z5563,Z2252,Z2252⟩,⟨(R u127 Z3164 127),(R (R Z6763 u18 18) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z4300 u48 48) u86 86),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1387,(R Z5068 u84 84),Z1387,Z1387⟩,⟨(R u113 Z2537 113),Z5854,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3399,Z6999,Z3399,Z3399⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4608 u48 48) u102 102),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1789,(R (R Z5203 u84 84) u86 86),Z1789,Z1789⟩,⟨(R u113 Z2745 113),Z6159,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3645,(R (R Z7218 u18 18) u82 82),Z3645,Z3645⟩⟩,⟨⟨Z676,(R (R Z4785 u72 72) u86 86),Z676,Z676⟩,⟨(R Z2002 u40 40),(R Z5342 u86 86),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2955 113),Z6556,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3858,Z7622,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4136,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1100 u24 24) u30 30),Z4976,(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2342,Z5650,Z2342,Z2342⟩,⟨(R u94 Z3210 94),(R Z6875 u108 108),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z267,Z4346,Z267,Z267⟩,⟨Z1447,(R Z5086 u86 86),Z1447,Z1447⟩,⟨(R Z2593 u82 82),(R (R Z5964 u18 18) u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3456,(R Z7030 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z518 15),(R Z4680 u48 48),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1827,(R Z5234 u84 84),Z1827,Z1827⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z6204 u18 18) u82 82),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3688,(R (R (R Z7237 u18 18) u82 82) u92 92),Z3688,Z3688⟩⟩,⟨⟨(R u94 Z716 94),(R (R Z4829 u72 72) u102 102),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u104 (R (R Z2082 u72 72) u102 102) 104),(R Z5381 u86 86),(R u104 (R (R Z2082 u72 72) u102 102) 104),(R u104 (R (R Z2082 u72 72) u102 102) 104)⟩,⟨Z3004,Z6608,Z3004,Z3004⟩,⟨Z3885,(R Z7685 u92 92),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4188,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1241,Z5019,Z1241,Z1241⟩,⟨(R u106 Z2381 106),(R Z5779 u48 48),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3247 63),(R (R Z6907 u18 18) u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4410,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u96 (R u94 Z1538 94) 96),Z5149,(R u96 (R u94 Z1538 94) 96),(R u96 (R u94 Z1538 94) 96)⟩,⟨Z2660,(R (R Z6035 u18 18) u82 82),Z2660,Z2660⟩,⟨Z3533,(R (R Z7051 u18 18) u82 82),Z3533,Z3533⟩⟩,⟨⟨Z578,Z4732,Z578,Z578⟩,⟨(R u104 Z1863 104),(R (R Z5277 u84 84) u102 102),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u127 Z2850 127),Z6279,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3738,(R (R Z7268 u18 18) u82 82),Z3738,Z3738⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4874 u72 72) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u106 Z2170 106),(R Z5406 u86 86),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3057 127),Z6672,(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨(R Z4000 u72 72),Z7773,(R Z4000 u72 72),(R Z4000 u72 72)⟩⟩⟩,⟨⟨⟨Z163,(R Z4254 u86 86),Z163,Z163⟩,⟨Z1304,Z5045,Z1304,Z1304⟩,⟨(R u49 Z2511 49),(R Z5809 u102 102),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3326,Z6970,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z415 1),(R Z4500 u48 48),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1712,(R Z5179 u48 48),Z1712,Z1712⟩,⟨(R Z2697 u84 84),Z6096,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3589,(R (R Z7184 u18 18) u82 82),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z621 15),(R Z4758 u72 72),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1920 u102 102),(R (R Z5309 u48 48) u84 84),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u104 Z2897 104),(R Z6459 u92 92),(R u104 Z2897 104),(R u104 Z2897 104)⟩,⟨Z3813,(R Z7334 u92 92),Z3813,Z3813⟩⟩,⟨⟨Z937,(R Z4917 u48 48),Z937,Z937⟩,⟨Z2193,Z5530,Z2193,Z2193⟩,⟨Z3099,Z6722,Z3099,Z3099⟩,(R Z4040 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4104,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1048,(R (R Z4943 u86 86) u102 102),Z1048,Z1048⟩,⟨(R Z2266 u42 42),(R Z5577 u48 48),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3177,(R Z6806 u92 92),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z226 65),(R Z4308 u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1392 u92 92) u95 95),(R Z5072 u84 84),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u49 Z2542 49),(R Z5859 u48 48),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3417,(R Z7004 u108 108),Z3417,Z3417⟩⟩,⟨⟨Z488,(R Z4616 u102 102),Z488,Z488⟩,⟨Z1808,(R (R Z5207 u84 84) u86 86),Z1808,Z1808⟩,⟨Z2767,(R (R Z6172 u18 18) u82 82),Z2767,Z2767⟩,⟨Z3654,(R (R Z7223 u18 18) u82 82),Z3654,Z3654⟩⟩,⟨⟨(R Z694 u30 30),(R (R (R Z4795 u48 48) u72 72) u86 86),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u104 Z2009 104),(R Z5350 u86 86),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2978,Z6568,Z2978,Z2978⟩,⟨Z3866,(R Z7648 u92 92),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4150,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1154 u24 24),Z4985,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2347,(R Z5704 u48 48),Z2347,Z2347⟩,⟨(R u94 Z3221 94),Z6882,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4356 u48 48),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u94 Z1478 94),(R Z5106 u102 102),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2610 49),Z5995,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3464,Z7035,Z3464,Z3464⟩⟩,⟨⟨(R u79 Z543 79),(R Z4694 u48 48),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1834,(R (R Z5243 u48 48) u84 84),Z1834,Z1834⟩,⟨(R u63 Z2811 63),(R (R (R Z6216 u18 18) u82 82) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3703,(R (R (R Z7252 u18 18) u82 82) u108 108),Z3703,Z3703⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4845 u48 48) u72 72),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z2105 u42 42),(R (R (R Z5386 u48 48) u86 86) u102 102),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u106 Z3008 106),Z6616,(R u106 Z3008 106),(R u106 Z3008 106)⟩,⟨Z3963,Z7739,Z3963,Z3963⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4206 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1262,(R Z5024 u102 102),Z1262,Z1262⟩,⟨Z2390,(R Z5785 u48 48),Z2390,Z2390⟩,⟨(R u127 Z3257 127),(R (R (R Z6912 u18 18) u82 82) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4432,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5154,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2667,(R Z6056 u92 92),Z2667,Z2667⟩,⟨Z3542,Z7098,Z3542,Z3542⟩⟩,⟨⟨Z582,(R Z4737 u72 72),Z582,Z582⟩,⟨Z1874,(R (R Z5282 u84 84) u102 102),Z1874,Z1874⟩,⟨Z2870,Z6315,Z2870,Z2870⟩,⟨Z3745,(R (R Z7282 u18 18) u82 82),Z3745,Z3745⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4890 u48 48) u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u106 Z2180 106),(R (R Z5413 u48 48) u86 86),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3068,(R Z6681 u108 108),Z3068,Z3068⟩,⟨(R (R Z4014 u72 72) u102 102),Z7806,(R (R Z4014 u72 72) u102 102),(R (R Z4014 u72 72) u102 102)⟩⟩⟩,⟨⟨⟨Z182,(R Z4266 u86 86),Z182,Z182⟩,⟨(R u94 Z1320 94),(R Z5051 u48 48),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u113 Z2525 113),(R (R Z5813 u48 48) u102 102),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3352,(R Z6976 u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z440 65),(R Z4554 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1736 u42 42),(R Z5188 u48 48),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2701 49),Z6119,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3595,(R (R Z7189 u18 18) u82 82),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z634 15),(R Z4766 u72 72),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1930,(R (R Z5318 u86 86) u102 102),Z1930,Z1930⟩,⟨Z2912,(R (R Z6476 u92 92) u108 108),Z2912,Z2912⟩,⟨Z3826,(R Z7432 u92 92),Z3826,Z3826⟩⟩,⟨⟨Z961,(R (R Z4921 u84 84) u86 86),Z961,Z961⟩,⟨Z2212,(R Z5547 u48 48),Z2212,Z2212⟩,⟨(R (R (R Z3122 u92 92) u108 108) u128 128),(R (R Z6731 u18 18) u82 82),(R (R (R Z3122 u92 92) u108 108) u128 128),(R (R (R Z3122 u92 92) u108 108) u128 128)⟩,Z4052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4064,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z969,(R (R Z4928 u84 84) u102 102),Z969,Z969⟩,⟨(R Z2236 u108 108),(R Z5554 u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3140 63),(R (R Z6751 u18 18) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R Z4282 u86 86),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1341,Z5056,Z1341,Z1341⟩,⟨(R u113 Z2530 113),(R Z5824 u48 48),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3375,(R Z6981 u92 92),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z450 65),(R Z4576 u48 48),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1761 u102 102),(R (R Z5194 u84 84) u86 86),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2731 113),Z6139,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3633,(R (R (R Z7197 u18 18) u82 82) u108 108),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4775 u72 72) u84 84) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1941,(R (R Z5331 u86 86) u102 102),Z1941,Z1941⟩,⟨(R u49 Z2932 49),Z6539,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3831,Z7588,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4120,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1069,(R Z4951 u86 86),Z1069,Z1069⟩,⟨Z2318,(R Z5583 u48 48),Z2318,Z2318⟩,⟨(R Z3199 u30 30),(R Z6826 u92 92),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u65 Z238 65),Z4318,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1402,(R Z5078 u86 86),Z1402,Z1402⟩,⟨(R u49 Z2549 49),(R Z5870 u48 48),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3437,Z7012,Z3437,Z3437⟩⟩,⟨⟨(R u106 Z500 106),(R Z4636 u48 48),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1815,(R Z5222 u84 84),Z1815,Z1815⟩,⟨Z2778,(R (R (R Z6187 u18 18) u82 82) u92 92),Z2778,Z2778⟩,⟨Z3672,(R (R (R Z7229 u18 18) u82 82) u92 92),Z3672,Z3672⟩⟩,⟨⟨(R u94 Z703 94),(R Z4816 u72 72),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u104 Z2064 104),(R (R Z5373 u86 86) u102 102),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R Z2991 u42 42),(R Z6584 u108 108),(R Z2991 u42 42),(R Z2991 u42 42)⟩,⟨Z3877,(R Z7663 u92 92),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z88,Z4168,Z88,Z88⟩,⟨(R u88 Z1162 88),Z4992,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2368,(R Z5758 u102 102),Z2368,Z2368⟩,⟨(R u63 Z3234 63),Z6893,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z300,Z4384,Z300,Z300⟩,⟨(R u94 Z1483 94),Z5113,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2632 113),(R Z6011 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3503,(R (R (R Z7041 u18 18) u82 82) u92 92),Z3503,Z3503⟩⟩,⟨⟨(R u79 Z555 79),Z4708,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1848,(R (R Z5254 u48 48) u84 84),Z1848,Z1848⟩,⟨(R u127 Z2834 127),(R (R Z6227 u18 18) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3724,(R (R Z7257 u18 18) u82 82),Z3724,Z3724⟩⟩,⟨⟨(R u15 Z738 15),(R Z4865 u72 72),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u106 Z2113 106),(R (R Z5393 u48 48) u86 86),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3025 63),(R Z6655 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨(R (R Z3986 u72 72) u86 86),Z7747,(R (R Z3986 u72 72) u86 86),(R (R Z3986 u72 72) u86 86)⟩⟩⟩,⟨⟨⟨Z141,(R Z4222 u84 84),Z141,Z141⟩,⟨Z1285,Z5030,Z1285,Z1285⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5794 u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3266 63),(R Z6920 u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4456 u48 48),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5161 u48 48) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2681,Z6071,Z2681,Z2681⟩,⟨Z3563,Z7150,Z3563,Z3563⟩⟩,⟨⟨Z590,(R (R Z4747 u48 48) u72 72),Z590,Z590⟩,⟨Z1896,(R (R Z5299 u48 48) u84 84),Z1896,Z1896⟩,⟨(R (R Z2884 u24 24) u40 40),Z6411,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3765,(R (R Z7287 u18 18) u82 82),Z3765,Z3765⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4900 u48 48) u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R u106 Z2185 106) u108 108),Z5429,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨Z3085,Z6695,Z3085,Z3085⟩,⟨(R Z4030 u72 72),(R Z7846 u108 108),(R Z4030 u72 72),(R Z4030 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4072,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z990,(R Z4934 u84 84),Z990,Z990⟩,⟨Z2241,(R Z5558 u102 102),Z2241,Z2241⟩,⟨(R u127 Z3154 127),(R (R (R Z6759 u18 18) u82 82) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4294 u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1381,(R Z5063 u84 84),Z1381,Z1381⟩,⟨(R u113 Z2534 113),(R Z5833 u48 48),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3394,(R Z6996 u108 108),Z3394,Z3394⟩⟩,⟨⟨Z473,(R Z4592 u102 102),Z473,Z473⟩,⟨Z1786,(R (R (R Z5199 u84 84) u86 86) u102 102),Z1786,Z1786⟩,⟨(R u113 Z2739 113),(R Z6152 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3641,(R (R Z7201 u18 18) u82 82),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4781 u72 72) u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1948 u40 40),(R Z5337 u86 86),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2947 113),(R Z6551 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3847,Z7597,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4130,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1074 u86 86),Z4973,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2330,(R (R Z5621 u48 48) u102 102),Z2330,Z2330⟩,⟨(R Z3203 u30 30),Z6846,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z261,(R Z4334 u102 102),Z261,Z261⟩,⟨Z1409,(R Z5083 u86 86),Z1409,Z1409⟩,⟨(R u113 Z2572 113),Z5956,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3452,(R Z7027 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u106 Z505 106),Z4648,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1821,(R (R Z5231 u48 48) u84 84),Z1821,Z1821⟩,⟨(R Z2801 u86 86),(R (R Z6199 u18 18) u82 82),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3683,(R (R (R Z7234 u18 18) u82 82) u92 92),Z3683,Z3683⟩⟩,⟨⟨(R u94 Z707 94),(R Z4823 u72 72),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u104 (R (R Z2079 u72 72) u102 102) 104),(R (R Z5378 u48 48) u86 86),(R u104 (R (R Z2079 u72 72) u102 102) 104),(R u104 (R (R Z2079 u72 72) u102 102) 104)⟩,⟨(R u106 Z2997 106),Z6596,(R u106 Z2997 106),(R u106 Z2997 106)⟩,⟨Z3881,(R Z7676 u92 92),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4178,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88),Z5016,(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88),(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88)⟩,⟨Z2377,Z5763,Z2377,Z2377⟩,⟨(R u63 Z3239 63),(R (R Z6902 u18 18) u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z315 15),Z4404,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u96 (R u94 Z1530 94) 96),Z5125,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u113 Z2636 113),Z6019,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3517,(R (R (R Z7048 u18 18) u82 82) u108 108),Z3517,Z3517⟩⟩,⟨⟨Z565,(R Z4718 u48 48),Z565,Z565⟩,⟨(R u104 Z1856 104),(R Z5274 u84 84),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u127 Z2846 127),Z6255,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3733,(R (R Z7263 u18 18) u82 82),Z3733,Z3733⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4871 u72 72) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u106 Z2167 106),(R Z5403 u86 86),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u127 Z3050 127),Z6663,(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨(R Z3994 u72 72),(R Z7761 u108 108),(R Z3994 u72 72),(R Z3994 u72 72)⟩⟩⟩,⟨⟨⟨Z159,(R Z4248 u84 84),Z159,Z159⟩,⟨Z1291,Z5042,Z1291,Z1291⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5806 u102 102),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3320,Z6962,Z3320,Z3320⟩⟩,⟨⟨Z406,Z4466,Z406,Z406⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5166,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2694,(R Z6084 u108 108),Z2694,Z2694⟩,⟨Z3574,(R (R (R Z7176 u18 18) u82 82) u92 92),Z3574,Z3574⟩⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),(R (R Z4751 u72 72) u84 84),(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨Z1917,(R Z5306 u84 84),Z1917,Z1917⟩,⟨(R u88 Z2889 88),Z6448,(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3794,(R (R Z7291 u18 18) u82 82),Z3794,Z3794⟩⟩,⟨⟨Z917,(R Z4912 u102 102),Z917,Z917⟩,⟨Z2189,Z5515,Z2189,Z2189⟩,⟨Z3093,(R (R Z6714 u18 18) u82 82),Z3093,Z3093⟩,(R (R Z4035 u48 48) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4092,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1025,(R Z4939 u86 86),Z1025,Z1025⟩,⟨Z2262,Z5564,Z2262,Z2262⟩,⟨(R u127 Z3165 127),(R Z6767 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4302 u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1388 u92 92) u95 95),(R (R Z5069 u48 48) u84 84),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R u113 Z2538 113),Z5855,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3412,Z7000,Z3412,Z3412⟩⟩,⟨⟨(R Z484 u42 42),(R Z4610 u102 102),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1791,(R (R (R Z5204 u48 48) u84 84) u86 86),Z1791,Z1791⟩,⟨Z2750,Z6163,Z2750,Z2750⟩,⟨Z3647,(R (R Z7219 u18 18) u82 82),Z3647,Z3647⟩⟩,⟨⟨Z682,(R (R Z4789 u72 72) u86 86),Z682,Z682⟩,⟨(R u104 Z2004 104),(R (R Z5343 u86 86) u102 102),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2956 113),Z6559,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3860,(R Z7643 u92 92),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4138,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1102 u18 18) u24 24) u30 30),Z4978,(R (R (R Z1102 u18 18) u24 24) u30 30),(R (R (R Z1102 u18 18) u24 24) u30 30)⟩,⟨Z2343,Z5652,Z2343,Z2343⟩,⟨(R u94 Z3212 94),(R Z6876 u108 108),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z270,Z4348,Z270,Z270⟩,⟨(R Z1469 u30 30),(R Z5087 u86 86),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2594,(R Z5983 u92 92),Z2594,Z2594⟩,⟨Z3458,Z7032,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z519 15),Z4684,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1828,(R Z5237 u84 84),Z1828,Z1828⟩,⟨(R (R Z2805 u86 86) u102 102),(R (R Z6211 u18 18) u82 82),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3697,(R (R Z7248 u18 18) u82 82),Z3697,Z3697⟩⟩,⟨⟨(R u94 Z717 94),(R (R Z4834 u48 48) u72 72),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z2083,(R (R Z5382 u86 86) u102 102),Z2083,Z2083⟩,⟨(R u106 Z3005 106),(R Z6611 u108 108),(R u106 Z3005 106),(R u106 Z3005 106)⟩,⟨Z3886,(R Z7687 u92 92),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4190 u84 84) u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1257,Z5020,Z1257,Z1257⟩,⟨Z2384,Z5780,Z2384,Z2384⟩,⟨(R u127 Z3253 127),(R (R Z6908 u18 18) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4412,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u96 (R u94 Z1539 94) 96),Z5151,(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,⟨Z2664,(R (R Z6036 u18 18) u82 82),Z2664,Z2664⟩,⟨Z3536,(R (R Z7052 u18 18) u82 82),Z3536,Z3536⟩⟩,⟨⟨Z579,(R Z4733 u72 72),Z579,Z579⟩,⟨(R Z1868 u108 108),(R (R Z5279 u84 84) u102 102),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u127 Z2852 127),Z6287,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3739,(R (R Z7269 u18 18) u82 82),Z3739,Z3739⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4875 u72 72) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u106 Z2171 106),(R (R Z5408 u48 48) u86 86),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3061 127),(R Z6675 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨(R Z4002 u72 72),Z7774,(R Z4002 u72 72),(R Z4002 u72 72)⟩⟩⟩,⟨⟨⟨Z164,(R Z4258 u86 86),Z164,Z164⟩,⟨(R (R Z1309 u18 18) u30 30),(R Z5047 u48 48),(R (R Z1309 u18 18) u30 30),(R (R Z1309 u18 18) u30 30)⟩,⟨(R u49 Z2515 49),(R Z5810 u102 102),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3327,(R Z6972 u92 92),Z3327,Z3327⟩⟩,⟨⟨(R u1 Z426 1),Z4502,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1733 u42 42),Z5181,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R Z2698 u84 84),Z6100,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3591,(R (R Z7185 u18 18) u82 82),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4759 u72 72) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1922 u102 102),(R Z5310 u84 84),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u88 Z2898 88),(R Z6463 u92 92),(R u88 Z2898 88),(R u88 Z2898 88)⟩,⟨Z3814,(R Z7341 u92 92),Z3814,Z3814⟩⟩,⟨⟨Z940,Z4918,Z940,Z940⟩,⟨Z2198,(R Z5542 u102 102),Z2198,Z2198⟩,⟨(R (R Z3118 u108 108) u128 128),(R Z6726 u108 108),(R (R Z3118 u108 108) u128 128),(R (R Z3118 u108 108) u128 128)⟩,(R Z4044 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4106 u48 48),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1049,(R Z4946 u86 86),Z1049,Z1049⟩,⟨(R (R Z2268 u42 42) u48 48),Z5578,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3182,(R Z6819 u92 92),Z3182,Z3182⟩⟩,⟨⟨(R u65 Z227 65),(R Z4310 u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1393 u95 95),(R Z5073 u86 86),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u49 Z2543 49),(R Z5863 u48 48),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3418,Z7006,Z3418,Z3418⟩⟩,⟨⟨(R u106 Z489 106),(R Z4618 u102 102),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1811,(R Z5212 u84 84),Z1811,Z1811⟩,⟨Z2768,(R (R Z6175 u18 18) u82 82),Z2768,Z2768⟩,⟨Z3661,(R (R Z7224 u18 18) u82 82),Z3661,Z3661⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z4796 u72 72) u86 86),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u104 Z2010 104),(R Z5351 u86 86),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z2986 u42 42),Z6571,(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3868,(R Z7649 u92 92),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4152,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1156 88),(R Z4987 u48 48),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2348,(R Z5753 u102 102),Z2348,Z2348⟩,⟨(R u94 Z3222 94),Z6883,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z4362,(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨(R u94 Z1479 94),Z5107,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2621 113),Z5999,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3465,Z7036,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z544 79),(R Z4696 u48 48),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1838,(R Z5244 u84 84),Z1838,Z1838⟩,⟨(R u63 Z2814 63),(R (R Z6219 u18 18) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3704,(R (R Z7253 u18 18) u82 82),Z3704,Z3704⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4859 u72 72) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z2107 u42 42),(R (R Z5387 u86 86) u102 102),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u106 Z3010 106),Z6619,(R u106 Z3010 106),(R u106 Z3010 106)⟩,⟨(R Z3976 u72 72),Z7742,(R Z3976 u72 72),(R Z3976 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4214 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1265,(R (R Z5025 u48 48) u102 102),Z1265,Z1265⟩,⟨(R u106 Z2393 106),Z5787,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3258 127),(R (R Z6913 u18 18) u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4436 u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5155,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2668,Z6063,Z2668,Z2668⟩,⟨Z3543,Z7101,Z3543,Z3543⟩⟩,⟨⟨Z583,(R Z4741 u72 72),Z583,Z583⟩,⟨Z1885,(R (R Z5283 u84 84) u102 102),Z1885,Z1885⟩,⟨(R Z2880 u40 40),Z6327,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3746,(R (R (R Z7283 u18 18) u82 82) u108 108),Z3746,Z3746⟩⟩,⟨⟨(R u15 Z763 15),(R Z4892 u72 72),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u106 Z2181 106),(R (R Z5414 u48 48) u86 86),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3071,(R Z6683 u108 108),Z3071,Z3071⟩,⟨(R (R Z4016 u72 72) u102 102),(R Z7808 u108 108),(R (R Z4016 u72 72) u102 102),(R (R Z4016 u72 72) u102 102)⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R Z4274 u86 86),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R u94 Z1321 94),(R Z5052 u48 48),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R u113 Z2526 113),(R Z5814 u102 102),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3355,(R (R Z6977 u92 92) u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z441 65),(R Z4556 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1737 u42 42),(R Z5189 u48 48),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2706 49),(R Z6123 u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3596,(R (R (R Z7190 u18 18) u82 82) u92 92),Z3596,Z3596⟩⟩,⟨⟨Z643,(R (R (R Z4768 u72 72) u84 84) u86 86),Z643,Z643⟩,⟨Z1931,(R Z5319 u86 86),Z1931,Z1931⟩,⟨(R u49 Z2914 49),(R Z6483 u92 92),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3827,(R Z7568 u92 92),Z3827,Z3827⟩⟩,⟨⟨(R Z964 u84 84),(R Z4923 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2214,Z5548,Z2214,Z2214⟩,⟨(R (R (R Z3123 u92 92) u108 108) u128 128),Z6745,(R (R (R Z3123 u92 92) u108 108) u128 128),(R (R (R Z3123 u92 92) u108 108) u128 128)⟩,(R Z4056 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28372 ok28372)
