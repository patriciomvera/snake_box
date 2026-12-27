import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1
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
private def s33187 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309867) (lf 8707800052675719594040) (lf 57349)) (node (lf 778267) (lf 85765396856856) (lf 778267) (lf 778267)) (node (lf 1581121) (lf 105012487651336) (lf 1581121) (lf 1581121)) (node (lf 68727060930661) (lf 8707529812508821061644) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9740061023700435124228) (lf 3293521) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 57727649128457) (lf 9150368772665060474908) (lf 57727649128457) (lf 57727649128457)) (node (lf 129207314768011) (lf 1098983322371915796) (lf 129207314768011) (lf 129207314768011)) (node (lf 112434676557187077582389300) (lf 945837291111579668) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 18143082815497) (lf 3359103) (lf 18143082815497) (lf 18143082815497)) (node (lf 63225610018867) (lf 11677368366) (lf 63225610018867) (lf 63225610018867)) (node (lf 134154513055892) (lf 882806688410271800) (lf 134154513055892) (lf 134154513055892)) (node (lf 16846119099) (lf 846767996390572070) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429905047) (lf 8043483056850111528976) (lf 14429905047) (lf 14429905047)) (node (lf 66524816023605) (lf 9150449851752004452406) (lf 66524816023605) (lf 66524816023605)) (node (lf 106994141370981130044981282) (lf 6936606350433440595976) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018049) (lf 101162049536048) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1204363) (lf 3424565) (lf 8707773033276978577468) (lf 1204363)) (node (lf 2214830105) (lf 864786790262095896) (lf 2214830105) (lf 2214830105)) (node (lf 680003) (lf 1062954524547579912) (lf 680003) (lf 680003)) (node (lf 7584210991) (lf 76972793659404) (lf 7584210991) (lf 7584210991))) (node (node (lf 2885902347) (lf 3490139) (lf 2885902347) (lf 2885902347)) (node (lf 11745452171) (lf 7896071240443822080028) (lf 11745452171) (lf 11745452171)) (node (lf 1071971074416656526) (lf 1098983323579875366) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8121147447) (lf 7748479269057321205780) (lf 8121147447) (lf 8121147447))) (node (node (lf 114909770817673) (lf 1135014318145765392) (lf 114909770817673) (lf 114909770817673)) (node (lf 31339638579221) (lf 9297996778346138517550) (lf 31339638579221) (lf 31339638579221)) (node (lf 189124053745688) (lf 1098983325056270396) (lf 189124053745688) (lf 189124053745688)) (node (lf 139105067245789) (lf 1062940778773151782) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 6107144219) (lf 7895990169053459496976) (lf 6107144219) (lf 6107144219)) (node (lf 136351858475176) (lf 131953878499386) (lf 136351858475176) (lf 136351858475176)) (node (lf 7852564549) (lf 7231871349203642138632) (lf 7852564549) (lf 7852564549)) (node (lf 3211529) (lf 1098986069003108400) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1155205) (lf 3375425) (lf 9003074065242245660740) (lf 1155205)) (node (lf 1876137) (lf 864793387331960856) (lf 1876137) (lf 1876137)) (node (lf 12027736550504854511682) (lf 936825694683004940) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 62129722695761) (lf 7674728317161321299980) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9887580933094851559428) (lf 3342697) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 129754989936780) (lf 783718697629237288) (lf 129754989936780) (lf 129754989936780)) (node (lf 1728595) (lf 101159298072624) (lf 1728595) (lf 1728595)) (node (lf 8121131113) (lf 1098959680724336660) (lf 8121131113) (lf 8121131113))) (node (node (lf 14161191059) (lf 1135014320159031342) (lf 14161191059) (lf 14161191059)) (node (lf 31339772698647) (lf 9298122879135705120814) (lf 31339772698647) (lf 31339772698647)) (node (lf 1126020317460381850) (lf 936857580520210502) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1056879) (lf 846770195413827626) (lf 1056879) (lf 1056879))) (node (node (lf 33537051025429) (lf 9150404794865009737744) (lf 33537051025429) (lf 33537051025429)) (node (lf 9224227824150620029082) (lf 8855419045659984740416) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16577781959) (lf 945830694041813000) (lf 16577781959) (lf 16577781959)) (node (lf 3522833) (lf 1098993765584617520) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10134560903) (lf 3260743) (lf 10134560903) (lf 10134560903)) (node (lf 100616656707719) (lf 1080983764853276696) (lf 100616656707719) (lf 100616656707719)) (node (lf 14027366537) (lf 860288693830090772) (lf 14027366537) (lf 14027366537)) (node (lf 7986896947) (lf 747678908983590932) (lf 7986896947) (lf 7986896947))) (node (node (lf 5301985295) (lf 3195253) (lf 5301985295) (lf 5301985295)) (node (lf 62125695688745) (lf 8855301938875533361192) (lf 62125695688745) (lf 62125695688745)) (node (lf 133605092909203) (lf 134148203995184) (lf 133605092909203) (lf 133605092909203)) (node (lf 8389615731) (lf 1062940778772693030) (lf 8389615731) (lf 8389615731))) (node (node (lf 10182836931263069331460) (lf 702640708586242064) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 9076653869361651925142) (lf 1080969471201902644) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778331) (lf 990907373118521426) (lf 778331) (lf 778331)) (node (lf 2023615) (lf 9003074050948594499626) (lf 2023615) (lf 2023615))) (node (node (lf 88521223348365) (lf 131951059927056) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953559227) (lf 138555109113976) (lf 12953559227) (lf 12953559227)) (node (lf 7315742795) (lf 8707709954294892953608) (lf 7315742795) (lf 7315742795)) (node (lf 3522845) (lf 936846586007912498) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 90119) (lf 3457327) (lf 8707854095871248138296) (lf 90119)) (node (lf 1319067) (lf 981870486713761816) (lf 1319067) (lf 1319067)) (node (lf 96718788228421268288241696) (lf 828737104602660872) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1639378441399517284) (lf 8707610877302113878028) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 92918464454791) (lf 3227987) (lf 92918464454791) (lf 92918464454791)) (node (lf 11342766217) (lf 864776894657495068) (lf 11342766217) (lf 11342766217)) (node (lf 1053962173196812426) (lf 860285396503117862) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13724936103172250566708) (lf 1098959680723877908) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 44533509398537) (lf 3473791) (lf 44533509398537) (lf 44533509398537)) (node (lf 92487031301390908245950482) (lf 7084369475098456277038) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7986667603) (lf 945860937456959544) (lf 7986667603) (lf 7986667603)) (node (lf 68727731888189) (lf 7674728331454972461094) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 1677910025) (lf 6420223621556246741008) (lf 1677910025) (lf 1677910025)) (node (lf 35737953443865) (lf 131953610063926) (lf 35737953443865) (lf 35737953443865)) (node (lf 1876163) (lf 6124985639985762959368) (lf 1876163) (lf 1876163)) (node (lf 3162371) (lf 891816085010481200) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1089541) (lf 3506487) (lf 945859282820808764) (lf 1089541)) (node (lf 4362346521) (lf 1135002771930857496) (lf 4362346521) (lf 4362346521)) (node (lf 1728707) (lf 860268902083624972) (lf 1728707) (lf 1728707)) (node (lf 16175194319) (lf 6936804511016068513804) (lf 16175194319) (lf 16175194319))) (node (node (lf 11476770955) (lf 3293533) (lf 11476770955) (lf 11476770955)) (node (lf 15771984011) (lf 113260167282716) (lf 15771984011) (lf 15771984011)) (node (lf 62127843434513) (lf 860285396771553322) (lf 62127843434513) (lf 62127843434513)) (node (lf 7986667575) (lf 9002857866071852417044) (lf 7986667575) (lf 7986667575))) (node (node (lf 936836693155233928) (lf 10469269532) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 64324987412501) (lf 8855301942174068244526) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133398278219) (lf 909834883244310596) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224719037) (lf 828755793683021866) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10537361555) (lf 9297942718657935556624) (lf 10537361555) (lf 10537361555)) (node (lf 33539064487979) (lf 9150666026733141884986) (lf 33539064487979) (lf 33539064487979)) (node (lf 16443547845) (lf 747672311913824264) (lf 16443547845) (lf 16443547845)) (node (lf 3326217) (lf 1062958370958917680) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1613957) (lf 3506497) (lf 1062963868517335120) (lf 1613957)) (node (lf 30239724216359) (lf 1080969471201902616) (lf 30239724216359) (lf 30239724216359)) (node (lf 98531217821735768159698950) (lf 76972794044428) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 111225344864161882050265136) (lf 936825695286984716) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1206980094371930116) (lf 3260781) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 61026184060967) (lf 8855220874082240544808) (lf 61026184060967) (lf 61026184060967)) (node (lf 12470404365078690807826) (lf 107764957872176) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 70926621024313) (lf 765703203097755686) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 14161240211) (lf 13087719478) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407855654) (lf 9298276001523035996206) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 191321265094684) (lf 108858631249990) (lf 191321265094684) (lf 191321265094684)) (node (lf 1007711) (lf 882798992432857130) (lf 1007711) (lf 1007711))) (node (node (lf 33537050976269) (lf 8043618164838932889616) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738222026805) (lf 117661569302606) (lf 35738222026805) (lf 35738222026805)) (node (lf 66528037642343) (lf 1098953083654111240) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293461) (lf 129749620686896) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355835527) (lf 3195211) (lf 13355835527) (lf 13355835527)) (node (lf 1035923583082487942) (lf 756690502795198492) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13960249480) (lf 882786897200971796) (lf 13960249480) (lf 13960249480)) (node (lf 16443662547) (lf 6789167512429386874900) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892722831) (lf 3252619) (lf 13892722831) (lf 13892722831)) (node (lf 35737416572945) (lf 117659019165736) (lf 35737416572945) (lf 35737416572945)) (node (lf 16443482323) (lf 846774592856358962) (lf 16443482323) (lf 16443482323)) (node (lf 8255332443) (lf 801732000116785190) (lf 8255332443) (lf 8255332443))) (node (node (lf 1237015) (lf 837748699420622864) (lf 1237015) (lf 1237015)) (node (lf 35737953558581) (lf 14362001460) (lf 35737953558581) (lf 35737953558581)) (node (lf 14832771233) (lf 120953259155548) (lf 14832771233) (lf 14832771233)) (node (lf 8658067577) (lf 936846584397054000) (lf 8658067577) (lf 8658067577))) (node (node (lf 121508719730837) (lf 9150512881256066826256) (lf 121508719730837) (lf 121508719730837)) (node (lf 12953559197) (lf 9298122896727891165262) (lf 12953559197) (lf 12953559197)) (node (lf 16040960235) (lf 936823496263729160) (lf 16040960235) (lf 16040960235)) (node (lf 3473695) (lf 9003074055346641010738) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244337) (lf 9003074058645175894072) (lf 77978150488493595035746308)) (node (lf 1269911) (lf 819747494782369816) (lf 1269911) (lf 1269911)) (node (lf 141300197728441) (lf 882780300131205128) (lf 141300197728441) (lf 141300197728441)) (node (lf 16175177957) (lf 8707628891700623392780) (lf 16175177957) (lf 16175177957))) (node (node (lf 11342520453) (lf 3227993) (lf 11342520453) (lf 11342520453)) (node (lf 1400875) (lf 7084369465202851627036) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929432590) (lf 882796792805621798) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104933028069) (lf 7231952420594004721684) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 82209907429036952849072136) (lf 783705504496336912) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 133602945163411) (lf 8855256906177794457646) (lf 133602945163411) (lf 133602945163411)) (node (lf 135254360342726) (lf 1098979471933562936) (lf 135254360342726) (lf 135254360342726)) (node (lf 68727329235005) (lf 8707755006783841157158) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3825410069) (lf 8855193839290336739344) (lf 3825410069) (lf 3825410069)) (node (lf 94300641405253634983526424) (lf 9298276005921082507318) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1990851) (lf 8117233999950018412552) (lf 1990851) (lf 1990851)) (node (lf 3227907) (lf 990895278289027120) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1409392645) (lf 3309881) (lf 1098981670956892220) (lf 1409392645)) (node (lf 1319069) (lf 131948911951896) (lf 1319069) (lf 1319069)) (node (lf 1459221259480481796) (lf 105012756086796) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040911055) (lf 828739304229896204) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476885643) (lf 3195235) (lf 11476885643) (lf 11476885643)) (node (lf 1400973) (lf 136349911810076) (lf 1400973) (lf 1400973)) (node (lf 184725470322704) (lf 882798991828877354) (lf 184725470322704) (lf 184725470322704)) (node (lf 16712130743) (lf 8707773011286746021908) (lf 16712130743) (lf 16712130743))) (node (node (lf 3422724115) (lf 11274838056) (lf 3422724115) (lf 3422724115)) (node (lf 64325524299797) (lf 117659421818926) (lf 64325524299797) (lf 64325524299797)) (node (lf 104576584825607806998102042) (lf 945863680263340100) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9445872513900345131228) (lf 936842186350526506) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12550627475) (lf 9664102416) (lf 12550627475) (lf 12550627475)) (node (lf 94902964506261946789871642) (lf 117660629778496) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7449944167) (lf 765686710423339016) (lf 7449944167) (lf 7449944167)) (node (lf 3260685) (lf 1098989367538040880) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2617319431) (lf 3195205) (lf 1062970465587101788) (lf 2617319431)) (node (lf 56628540137479) (lf 14362001432) (lf 56628540137479) (lf 56628540137479)) (node (lf 15503909063) (lf 1098955282677751820) (lf 15503909063) (lf 15503909063)) (node (lf 132507192107217) (lf 8707854071681992327180) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10537279629) (lf 3375473) (lf 10537279629) (lf 10537279629)) (node (lf 131403384971431) (lf 11274715176) (lf 131403384971431) (lf 131403384971431)) (node (lf 14698602707) (lf 115461539381296) (lf 14698602707) (lf 14698602707)) (node (lf 141303956283577) (lf 828753594659766310) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 15944596496403) (lf 1080971125838446656) (lf 15944596496403) (lf 15944596496403)) (node (lf 101717107957911) (lf 1080963973643681844) (lf 101717107957911) (lf 101717107957911)) (node (lf 16980353243) (lf 111063493050442) (lf 16980353243) (lf 16980353243)) (node (lf 2105595) (lf 9002920928561263624234) (lf 2105595) (lf 2105595))) (node (node (lf 85835946946058649289785356) (lf 105562780467216) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723570860085) (lf 138552290541646) (lf 68723570860085) (lf 68723570860085)) (node (lf 108807751488355205487820840) (lf 6936804508817045258248) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3424537) (lf 828760194950823986) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7305658333200028598407) (lf 3342667) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31339370061863) (lf 783712100559470620) (lf 31339370061863) (lf 31339370061863)) (node (lf 12175328519692063694914) (lf 936830092729516052) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846315731) (lf 9002776801278559600660) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892706439) (lf 3539321) (lf 13892706439) (lf 13892706439)) (node (lf 11215908654132681310224) (lf 138549740404776) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 16443400341) (lf 105015306682418) (lf 16443400341) (lf 16443400341)) (node (lf 16980599027) (lf 7674674288259443916838) (lf 16980599027) (lf 16980599027))) (node (node (lf 3691175955) (lf 1116971880478343184) (lf 3691175955) (lf 3691175955)) (node (lf 35737953558569) (lf 16912449588) (lf 35737953558569) (lf 35737953558569)) (node (lf 140752254009504) (lf 134153237332072) (lf 140752254009504) (lf 140752254009504)) (node (lf 8658034753) (lf 1098976173398310960) (lf 8658034753) (lf 8658034753))) (node (node (lf 8117414157133615939732) (lf 9298122862643030704144) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 532543) (lf 860264503768612872) (lf 532543) (lf 532543)) (node (lf 16040943819) (lf 990866691792273416) (lf 16040943819) (lf 16040943819)) (node (lf 3211559) (lf 846777891995222072) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597573) (lf 3227955) (lf 7453376421863937851452) (lf 1597573)) (node (lf 1564823) (lf 1116985074618007576) (lf 1564823) (lf 1564823)) (node (lf 1153027620231119008) (lf 990866691188293640) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1957999) (lf 882782497342357516) (lf 1957999) (lf 1957999))) (node (node (lf 1006739467) (lf 3359067) (lf 1006739467) (lf 1006739467)) (node (lf 10994736874783047434250) (lf 102265050841116) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 131405666967751) (lf 91266445205542) (lf 131405666967751) (lf 131405666967751)) (node (lf 1135043461982863588) (lf 7231970434992514236436) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 114908697059465) (lf 13087408144) (lf 114908697059465) (lf 114908697059465)) (node (lf 133053122240658) (lf 102266258800686) (lf 133053122240658) (lf 133053122240658)) (node (lf 1108003719927611542) (lf 945860937725395004) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 114852675792889672658288700) (lf 9002947947960004640806) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1269787) (lf 6715398548333900709904) (lf 1269787) (lf 1269787)) (node (lf 136902151184553) (lf 9150449853951027707962) (lf 136902151184553) (lf 136902151184553)) (node (lf 7852597349) (lf 6272640657369000624136) (lf 7852597349) (lf 7852597349)) (node (lf 3318163) (lf 909834881834975280) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000343173) (lf 3506491) (lf 936856481612562500) (lf 10000343173)) (node (lf 319523) (lf 12214255640) (lf 319523) (lf 319523)) (node (lf 1613957) (lf 860290892316508172) (lf 1613957) (lf 1613957)) (node (lf 1974385) (lf 7674692288364302270476) (lf 1974385) (lf 1974385))) (node (node (lf 1155085) (lf 3211625) (lf 1155085) (lf 1155085)) (node (lf 1548429) (lf 8855401011470265925660) (lf 1548429) (lf 1548429)) (node (lf 14027448465) (lf 1062954526829281322) (lf 14027448465) (lf 14027448465)) (node (lf 16577781943) (lf 9002956945263654748180) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570453523) (lf 13087653934) (lf 5570453523) (lf 5570453523)) (node (lf 11363716799950764785684) (lf 138550143057966) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1126020867820241098) (lf 1062957277017636932) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 9335178535360133824700) (lf 9002812842170206535722) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14698373275) (lf 7084369458605781860368) (lf 14698373275) (lf 14698373275)) (node (lf 103916399648939) (lf 138551351017536) (lf 103916399648939) (lf 103916399648939)) (node (lf 7986798631) (lf 846751500763267080) (lf 7986798631) (lf 7986798631)) (node (lf 3408145) (lf 1062963868517138480) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2617434119) (lf 3342661) (lf 2617434119) (lf 2617434119)) (node (lf 88859811120685952352403462) (lf 16912449560) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8486466157489704943750) (lf 105013292957716) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 140753663525072) (lf 747678905225494548) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 1140973575) (lf 3482023) (lf 1140973575) (lf 1140973575)) (node (lf 1071961176664227982) (lf 100066832859176) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14698569875) (lf 129749620351024) (lf 14698569875) (lf 14698569875)) (node (lf 136905708437688) (lf 936839987327270950) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10182728842672787832836) (lf 14631329882) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 100617327796375) (lf 12482723892) (lf 100617327796375) (lf 100617327796375)) (node (lf 2072797) (lf 990906273606893648) (lf 2072797) (lf 2072797)) (node (lf 2056439) (lf 8707809052178392956970) (lf 2056439) (lf 2056439))) (node (node (lf 86322065875085) (lf 9298023783451228373008) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723839311901) (lf 138552827412566) (lf 68723839311901) (lf 68723839311901)) (node (lf 13282196226605860028456) (lf 7305757404690416893960) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3391773) (lf 8117414167024857743410) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13745036271621) (lf 3490127) (lf 13745036271621) (lf 13745036271621)) (node (lf 57728185999399) (lf 95667980976156) (lf 57728185999399) (lf 57728185999399)) (node (lf 99740291233317385788735498) (lf 105013293416468) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007157) (lf 882786895388868628) (lf 2007157) (lf 2007157))) (node (node (lf 9346855575561) (lf 3391869) (lf 9346855575561) (lf 9346855575561)) (node (lf 11216124835161333628944) (lf 9298239969427482083368) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 16443285653) (lf 1098976173398679602) (lf 16443285653) (lf 16443285653)) (node (lf 16846315739) (lf 7231970444888118886438) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282159251) (lf 6715317483540607893520) (lf 12282159251) (lf 12282159251)) (node (lf 66524279136297) (lf 1135039055815114804) (lf 66524279136297) (lf 66524279136297)) (node (lf 942181) (lf 5460866824533992112136) (lf 942181) (lf 942181)) (node (lf 2105597) (lf 909828284765110320) (lf 2105597) (lf 2105597))) (node (node (lf 270351) (lf 9150666003643397701648) (lf 270351) (lf 270351)) (node (lf 1581247) (lf 747672311309844488) (lf 1581247) (lf 1581247)) (node (lf 15772246187) (lf 9003074032256896827400) (lf 15772246187) (lf 15772246187)) (node (lf 3424553) (lf 882806689014251576) (lf 3424553) (lf 3424553)))))) (node (node (node (node (node (lf 90117) (lf 3326251) (lf 945857083797553208) (lf 90117)) (node (lf 188431) (lf 837755296490422296) (lf 188431) (lf 188431)) (node (lf 35738222010417) (lf 74773166424072) (lf 35738222010417) (lf 35738222010417)) (node (lf 13429788193594314408036) (lf 9002677717688710758412) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9740061028098481635332) (lf 3342673) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 57728185999369) (lf 9297942725255005323292) (lf 57728185999369) (lf 57728185999369)) (node (lf 1053962173398212802) (lf 1098959680724262932) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13724936103172250681396) (lf 990873288056373268) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 26939175837705) (lf 3383707) (lf 26939175837705) (lf 26939175837705)) (node (lf 32439150206995) (lf 1080959575597154350) (lf 32439150206995) (lf 32439150206995)) (node (lf 134155184144532) (lf 891817741928415288) (lf 134155184144532) (lf 134155184144532)) (node (lf 9298289549712696230074) (lf 8707709970787567370278) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 963870385950048390) (lf 8855139796094808195088) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 31339638497305) (lf 9298023804341949300790) (lf 31339638497305) (lf 31339638497305)) (node (lf 1892581) (lf 8117197971152999383048) (lf 1892581) (lf 1892581)) (node (lf 2105585) (lf 1062950674377408560) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1597579) (lf 3359031) (lf 936852083566051388) (lf 1597579)) (node (lf 2214830097) (lf 11677319192) (lf 2214830097) (lf 2214830097)) (node (lf 1614019) (lf 1062924286098661384) (lf 1614019) (lf 1614019)) (node (lf 7449731119) (lf 1062926485121531916) (lf 7449731119) (lf 7449731119))) (node (node (lf 5033517067) (lf 3178845) (lf 5033517067) (lf 5033517067)) (node (lf 15772016811) (lf 8855301932278463594524) (lf 15772016811) (lf 15772016811)) (node (lf 1071971074416623758) (lf 1098969576328912934) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 7986896983) (lf 8117414150532183326740) (lf 7986896983) (lf 7986896983))) (node (node (lf 720655664502898824) (lf 286744) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 64325255864371) (lf 105564793733166) (lf 64325255864371) (lf 64325255864371)) (node (lf 189124053745688) (lf 891820491177246788) (lf 189124053745688) (lf 189124053745688)) (node (lf 139105067245757) (lf 1098969576328986662) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 3959644179) (lf 8043564121643404345360) (lf 3959644179) (lf 3959644179)) (node (lf 1116998273120780456) (lf 136351925076026) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 16443613413) (lf 7453232278088559411208) (lf 16443613413) (lf 16443613413)) (node (lf 3227913) (lf 936857579513495600) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221601413) (lf 3408193) (lf 8707800062571324244042) (lf 13221601413)) (node (lf 1876101) (lf 12482723864) (lf 1876101) (lf 1876101)) (node (lf 12027664488512300269574) (lf 945832893937762316) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 62129722695729) (lf 882782499758440460) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1206973497100812292) (lf 3178861) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1433647) (lf 6715398561528040243240) (lf 1433647) (lf 1433647)) (node (lf 63228026216531) (lf 105015708942384) (lf 63228026216531) (lf 63228026216531)) (node (lf 66528306077753) (lf 9003074038853966594068) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12013723795) (lf 426019) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508519) (lf 8855419035764380090414) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810525) (lf 945864779774967878) (lf 1810525) (lf 1810525)) (node (lf 1056863) (lf 8707709972986590625834) (lf 1056863) (lf 1056863))) (node (node (lf 33537051025421) (lf 9297978747454954586128) (lf 33537051025421) (lf 33537051025421)) (node (lf 9224227824150619963546) (lf 9150666030031676768320) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16577781927) (lf 990866690986606600) (lf 16577781927) (lf 16577781927)) (node (lf 3178773) (lf 120953259130928) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208302727) (lf 3293511) (lf 11208302727) (lf 11208302727)) (node (lf 127005875314855) (lf 1117024657037197336) (lf 127005875314855) (lf 127005875314855)) (node (lf 13960265924) (lf 828743701672427540) (lf 13960265924) (lf 13960265924)) (node (lf 7718199347) (lf 8707610881700160389140) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731956875) (lf 3228021) (lf 9731956875) (lf 9731956875)) (node (lf 35737416622097) (lf 9150449844055423057960) (lf 35737416622097) (lf 35737416622097)) (node (lf 133605361344659) (lf 860288695843356722) (lf 133605361344659) (lf 133605361344659)) (node (lf 8389615723) (lf 1098969576328527910) (lf 8389615723) (lf 8389615723))) (node (node (lf 10537312403) (lf 783705503086870544) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651826838) (lf 1116998268757737524) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778327) (lf 115461539561554) (lf 778327) (lf 778327)) (node (lf 1958079) (lf 828760191729549360) (lf 1958079) (lf 1958079))) (node (node (lf 121506840682645) (lf 136349106503696) (lf 121506840682645) (lf 121506840682645)) (node (lf 139101174472891) (lf 8043744299713359953998) (lf 139101174472891) (lf 139101174472891)) (node (lf 7315742763) (lf 882780300735184904) (lf 7315742763) (lf 7315742763)) (node (lf 3359007) (lf 9002947954557074407474) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 155655) (lf 3506479) (lf 9003002001051137835064) (lf 155655)) (node (lf 1319063) (lf 1080949679992307736) (lf 1319063) (lf 1319063)) (node (lf 96718788228421268288176160) (lf 860290892048072712) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1639378441600868452) (lf 9002758782482003574796) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 9731907719) (lf 3277139) (lf 9731907719) (lf 9731907719)) (node (lf 101716168335497) (lf 10469408796) (lf 101716168335497) (lf 101716168335497)) (node (lf 8634058124478159274122) (lf 860288695038050342) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104933028083) (lf 6789203541226405904404) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 82208726765350394861289480) (lf 3506559) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 92487031319405306755432466) (lf 100067235512366) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 135804116164807) (lf 101162049855544) (lf 135804116164807) (lf 135804116164807)) (node (lf 70926889558125) (lf 882796793409601574) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 18143619751945) (lf 756683905725431824) (lf 18143619751945) (lf 18143619751945)) (node (lf 66524816023593) (lf 136351656640566) (lf 66524816023593) (lf 66524816023593)) (node (lf 1925351) (lf 666607514862911496) (lf 1925351) (lf 1925351)) (node (lf 3187075) (lf 909830483788398640) (lf 3187075) (lf 3187075)))) (node (node (node (lf 872488965) (lf 3522871) (lf 8707809062073997606972) (lf 872488965)) (node (lf 4362346513) (lf 100059182432280) (lf 4362346513) (lf 4362346513)) (node (lf 1613893) (lf 666609717040283660) (lf 1613893) (lf 1613893)) (node (lf 16175194287) (lf 7231952416195958210572) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624254603) (lf 3318163) (lf 13624254603) (lf 13624254603)) (node (lf 102816082649227) (lf 117658213859356) (lf 102816082649227) (lf 102816082649227)) (node (lf 184725470322766) (lf 860288695306485802) (lf 184725470322766) (lf 184725470322766)) (node (lf 16712130803) (lf 882786897804951572) (lf 16712130803) (lf 16712130803))) (node (node (lf 936836693155217544) (lf 10469531676) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 33538930286613) (lf 9150449847353957941294) (lf 33538930286613) (lf 33538930286613)) (node (lf 104576584825608357357961290) (lf 936856487451033668) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 139104664527069) (lf 846770192460939306) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10537361547) (lf 819734300642934800) (lf 10537361547) (lf 10537361547)) (node (lf 67624059232307) (lf 9298239979323086733370) (lf 67624059232307) (lf 67624059232307)) (node (lf 2007269) (lf 8707610875103090622472) (lf 2007269) (lf 2007269)) (node (lf 3178765) (lf 1098987168514752560) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1105927) (lf 3522881) (lf 1098992666073170000) (lf 1105927)) (node (lf 56628003282983) (lf 1116998268757737496) (lf 56628003282983) (lf 56628003282983)) (node (lf 14430101703) (lf 1062954524816015372) (lf 14430101703) (lf 14430101703)) (node (lf 111225898279995991998988336) (lf 8707800028486463782924) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 9731940491) (lf 3309933) (lf 9731940491) (lf 9731940491)) (node (lf 61026049810471) (lf 9150368779262130241576) (lf 61026049810471) (lf 61026049810471)) (node (lf 12470512451469747699730) (lf 107758515421232) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8121032761) (lf 8707628905994274553894) (lf 8121032761) (lf 8121032761))) (node (node (lf 14161436819) (lf 12885426211) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407855638) (lf 837769590141796404) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1567320846287716380) (lf 1062958370959122502) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 974959) (lf 8707746001783609655338) (lf 974959) (lf 974959))) (node (node (lf 51129237020685) (lf 8855274904083629555728) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738222026781) (lf 119860592590926) (lf 35738222026781) (lf 35738222026781)) (node (lf 66528037642341) (lf 801715507442368520) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326229) (lf 134148204068912) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11208417415) (lf 3244363) (lf 11208417415) (lf 11208417415)) (node (lf 1035927981128999046) (lf 7084306414808068325404) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1663051) (lf 891817739512496148) (lf 1663051) (lf 1663051)) (node (lf 16443662515) (lf 6936741465019331723284) (lf 16443662515) (lf 16443662515))) (node (node (lf 11745222795) (lf 3424633) (lf 11745222795) (lf 11745222795)) (node (lf 62126769446953) (lf 119858042454056) (lf 62126769446953) (lf 62126769446953)) (node (lf 14832787605) (lf 882810542271004722) (lf 14832787605) (lf 14832787605)) (node (lf 8255332411) (lf 9002812839971183280166) (lf 8255332411) (lf 8255332411))) (node (node (lf 1677910035) (lf 864770297587499024) (lf 1677910035) (lf 1677910035)) (node (lf 31339772813353) (lf 14630469684) (lf 31339772813353) (lf 31339772813353)) (node (lf 17181671632) (lf 1098999263142862940) (lf 17181671632) (lf 17181671632)) (node (lf 8658067569) (lf 945853783786012720) (lf 8658067569) (lf 8658067569))) (node (node (lf 121508719730829) (lf 8043744265628499492880) (lf 121508719730829) (lf 121508719730829)) (node (lf 16980123837) (lf 9298276019115222040654) (lf 16980123837) (lf 16980123837)) (node (lf 16846266603) (lf 8707800026287440527368) (lf 16846266603) (lf 16846266603)) (node (lf 3490079) (lf 7231970454783723536440) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1106053) (lf 3309873) (lf 7305793462074738245692) (lf 1106053)) (node (lf 1269903) (lf 864783491727163416) (lf 1269903) (lf 1269903)) (node (lf 869299194305118368) (lf 891787499385962504) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16980517101) (lf 801717702841729036) (lf 16980517101) (lf 16980517101))) (node (node (lf 11342585993) (lf 3277145) (lf 11342585993) (lf 11342585993)) (node (lf 58827831894059) (lf 100066027552796) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912858300615) (lf 891803992060379174) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980582645) (lf 828743702276407316) (lf 16980582645) (lf 16980582645))) (node (node (lf 82209907429036952849055752) (lf 878297594512916496) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 133603213598867) (lf 9150404811357684154414) (lf 133603213598867) (lf 133603213598867)) (node (lf 118211594469526) (lf 882810542942093372) (lf 118211594469526) (lf 118211594469526)) (node (lf 68726792364093) (lf 8707773021182350671910) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 2214797321) (lf 9150341744470226436112) (lf 2214797321) (lf 2214797321)) (node (lf 106115288719529) (lf 105565599039546) (lf 106115288719529) (lf 106115288719529)) (node (lf 1089999768121016514) (lf 666607518621007880) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3252619) (lf 103361072824368) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630618117) (lf 3359035) (lf 9003074060844199149628) (lf 4630618117)) (node (lf 12953329809) (lf 136347495333912) (lf 12953329809) (lf 12953329809)) (node (lf 1459221259480481796) (lf 801717705861644300) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040911023) (lf 8707691942095406694412) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624369291) (lf 3309923) (lf 13624369291) (lf 13624369291)) (node (lf 1941675) (lf 138548935098396) (lf 1941675) (lf 1941675)) (node (lf 1712335) (lf 936842187357421610) (lf 1712335) (lf 1712335)) (node (lf 16577880279) (lf 936830093333495828) (lf 16577880279) (lf 16577880279))) (node (node (lf 5570207763) (lf 878307492130979886) (lf 5570207763) (lf 5570207763)) (node (lf 11363464596172608782356) (lf 119858445107246) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 121510733439179) (lf 990899676537126980) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445872513900345131196) (lf 93465468076074) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14698111123) (lf 963849490866274320) (lf 14698111123) (lf 14698111123)) (node (lf 94905178124558541550665770) (lf 119859653066816) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7986815079) (lf 8707628889501600137224) (lf 7986815079) (lf 7986815079)) (node (lf 3293453) (lf 945870276460675120) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4764803079) (lf 3227973) (lf 1099008059235991656) (lf 4764803079)) (node (lf 88859811120685952419553314) (lf 14630469656) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 14430036103) (lf 860278798225293332) (lf 14430036103) (lf 14430036103)) (node (lf 140753663541484) (lf 1062926485121990668) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10537246853) (lf 3408241) (lf 10537246853) (lf 10537246853)) (node (lf 855780147877691534) (lf 1080956277062271016) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16309215443) (lf 6979838000) (lf 16309215443) (lf 16309215443)) (node (lf 140754200477940) (lf 846767993437683750) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 29139004465171) (lf 1116999922857476160) (lf 29139004465171) (lf 29139004465171)) (node (lf 135802102669491) (lf 1116992771199516724) (lf 135802102669491) (lf 135802102669491)) (node (lf 14832853149) (lf 111057654505546) (lf 14832853149) (lf 14832853149)) (node (lf 2105591) (lf 936842187961401386) (lf 2105591) (lf 2105591))) (node (node (lf 85837127663781805736280084) (lf 7896071233846752313360) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570860061) (lf 119861129461846) (lf 68723570860061) (lf 68723570860061)) (node (lf 13282160193960349040680) (lf 7674674271766769500168) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3473689) (lf 8707691962986127622194) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1122313) (lf 3359055) (lf 1122313) (lf 1122313)) (node (lf 26940786663433) (lf 6715398554930970476572) (lf 26940786663433) (lf 26940786663433)) (node (lf 12175256455500754599946) (lf 945860935041040404) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846315699) (lf 801722100888240148) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892968591) (lf 3187075) (lf 13892968591) (lf 13892968591)) (node (lf 11216124835161333678120) (lf 9150512894450206359592) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 16443482309) (lf 1062954527366152242) (lf 16443482309) (lf 16443482309)) (node (lf 16980599019) (lf 828753597881057318) (lf 16980599019) (lf 16980599019))) (node (node (lf 3691175943) (lf 1134986279256260624) (lf 3691175943) (lf 3691175943)) (node (lf 35737953558553) (lf 1080981565829988404) (lf 35737953558553) (lf 35737953558553)) (node (lf 17181573280) (lf 134148204068959) (lf 17181573280) (lf 17181573280)) (node (lf 8657969217) (lf 846777889042399280) (lf 8657969217) (lf 8657969217))) (node (node (lf 8117414157133615939724) (lf 8855419019271705673744) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 516155) (lf 630578720997998600) (lf 516155) (lf 516155)) (node (lf 16040943787) (lf 8707854069482969071624) (lf 16040943787) (lf 16040943787)) (node (lf 3227943) (lf 8707709980683172020280) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138823) (lf 3309875) (lf 8117459208518689669180) (lf 1138823)) (node (lf 1564815) (lf 95661001654296) (lf 1564815) (lf 1564815)) (node (lf 565315) (lf 105012488110088) (lf 565315) (lf 565315)) (node (lf 7584211051) (lf 936825693676109836) (lf 7584211051) (lf 7584211051))) (node (node (lf 1812045835) (lf 3391835) (lf 1812045835) (lf 1812045835)) (node (lf 10994736881380117200906) (lf 8855274910680699322396) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 114912858267791) (lf 1062940778772815910) (lf 114912858267791) (lf 114912858267791)) (node (lf 2023543) (lf 7305757411287486660628) (lf 2023543) (lf 2023543))) (node (node (lf 88520417976457) (lf 927848735286345744) (lf 88520417976457) (lf 88520417976457)) (node (lf 133053390676114) (lf 8043618181331607306286) (lf 133053390676114) (lf 133053390676114)) (node (lf 8120885273) (lf 105015977771068) (lf 8120885273) (lf 8120885273)) (node (lf 114852675792889672121417788) (lf 8707809049979369701414) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1946378259) (lf 6862972500923845558288) (lf 1946378259) (lf 1946378259)) (node (lf 105565532897448) (lf 9298023806540972556346) (lf 105565532897448) (lf 105565532897448)) (node (lf 7047258181) (lf 747672308155727880) (lf 7047258181) (lf 7047258181)) (node (lf 3326211) (lf 936856480001851440) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1122437) (lf 3522875) (lf 8707800059272789360708) (lf 1122437)) (node (lf 352291) (lf 1080963973643681816) (lf 352291) (lf 352291)) (node (lf 1630279) (lf 882810539720867852) (lf 1630279) (lf 1630279)) (node (lf 62129856946281) (lf 846753702739410956) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 15944059559947) (lf 3228009) (lf 15944059559947) (lf 15944059559947)) (node (lf 1941693) (lf 9150666010240467468316) (lf 1941693) (lf 1941693)) (node (lf 1974481) (lf 1098983323848310826) (lf 1974481) (lf 1974481)) (node (lf 16577650871) (lf 8707854076080038838292) (lf 16577650871) (lf 16577650871))) (node (node (lf 10134659219) (lf 1080971124630487086) (lf 10134659219) (lf 10134659219)) (node (lf 11363716799950966136852) (lf 9150512897748741242926) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 990912328639266970) (lf 1062957271447494724) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 9445872510601273245884) (lf 6936804527508742930474) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8043618171440365453450) (lf 100065222246416) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138001260109995) (lf 7896134310629814681664) (lf 138001260109995) (lf 138001260109995)) (node (lf 6912794663) (lf 882780298319101960) (lf 6912794663) (lf 6912794663)) (node (lf 3440913) (lf 1098992666072973360) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4764917767) (lf 3162439) (lf 4764917767) (lf 4764917767)) (node (lf 100617059377319) (lf 963883575726948376) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027382981) (lf 81370236190740) (lf 14027382981) (lf 14027382981)) (node (lf 1990771) (lf 6936723450620822208532) (lf 1990771) (lf 1990771))) (node (node (lf 3154255887) (lf 3506545) (lf 3154255887) (lf 3154255887)) (node (lf 8781505959233624260750) (lf 9150404808059149271080) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309182611) (lf 129755190755376) (lf 16309182611) (lf 16309182611)) (node (lf 140754200477880) (lf 945847186716229670) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10182836931263069331474) (lf 16107724912) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 135801968418983) (lf 1080966172666970164) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810589) (lf 114362027933776) (lf 1810589) (lf 1810589)) (node (lf 2056431) (lf 8707854088174666743850) (lf 2056431) (lf 2056431))) (node (node (lf 103914386186389) (lf 113259361976336) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723570810909) (lf 131956025983066) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925227) (lf 7674692286165279014920) (lf 1925227) (lf 1925227)) (node (lf 3440925) (lf 9002857882564526833714) (lf 3440925) (lf 3440925)))) (node (node (node (lf 22541129293829) (lf 3178833) (lf 22541129293829) (lf 22541129293829)) (node (lf 57727112241161) (lf 7600842270470639566876) (lf 57727112241161) (lf 57727112241161)) (node (lf 129207314800843) (lf 81370840555540) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727597867109) (lf 891794094777827348) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 26939175854093) (lf 3416479) (lf 26939175854093) (lf 26939175854093)) (node (lf 1466419) (lf 819750793317351470) (lf 1466419) (lf 1466419)) (node (lf 134155184259268) (lf 860290895269298232) (lf 134155184259268) (lf 134155184259268)) (node (lf 16846315707) (lf 7305757421183091310630) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429642899) (lf 6862891436130552741904) (lf 14429642899) (lf 14429642899)) (node (lf 66524279136281) (lf 102266795671606) (lf 66524279136281) (lf 66524279136281)) (node (lf 876647) (lf 6124949611188743929864) (lf 876647) (lf 876647)) (node (lf 17249050817) (lf 936849882931986480) (lf 17249050817) (lf 17249050817))) (node (node (lf 778273) (lf 9298239956233342550032) (lf 778273) (lf 778273)) (node (lf 1564859) (lf 860280996443275272) (lf 1564859) (lf 1564859)) (node (lf 9224444023324234301610) (lf 666609713886167052) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162411) (lf 8707746009480191049784) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 155653) (lf 3359023) (lf 8707809059874974351416) (lf 155653)) (node (lf 778263) (lf 864776894657298456) (lf 778263) (lf 778263)) (node (lf 96716463925156082222497824) (lf 860285394489851912) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1639371844329750628) (lf 747674507178983436) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 9740061028098951421958) (lf 3162451) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 89464347826477860678582280) (lf 819740897712701468) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 981897982089117834) (lf 860280998456541222) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13724918087124272316468) (lf 81370840170516) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 44531361882121) (lf 3408255) (lf 44531361882121) (lf 44531361882121)) (node (lf 63225878454323) (lf 1135002771930906670) (lf 63225878454323) (lf 63225878454323)) (node (lf 1761367) (lf 891813887665029176) (lf 1761367) (lf 1761367)) (node (lf 2072701) (lf 9002857875967457067046) (lf 2072701) (lf 2072701))) (node (node (lf 13745439023113) (lf 9150287701274697891856) (lf 13745439023113) (lf 13745439023113)) (node (lf 66524279119913) (lf 117659958689846) (lf 66524279119913) (lf 66524279119913)) (node (lf 1925349) (lf 630578721601978376) (lf 1925349) (lf 1925349)) (node (lf 17248952513) (lf 1098979471933243440) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1597587) (lf 3408183) (lf 8707800054874742849596) (lf 1597587)) (node (lf 4362346525) (lf 1080959575597105176) (lf 4362346525) (lf 4362346525)) (node (lf 1630403) (lf 1098983321566609416) (lf 1630403) (lf 1630403)) (node (lf 16175194347) (lf 1098955282677366796) (lf 16175194347) (lf 16175194347))) (node (node (lf 9597722763) (lf 3244381) (lf 9597722763) (lf 9597722763)) (node (lf 12550758539) (lf 9150449837458353291292) (lf 12550758539) (lf 12550758539)) (node (lf 1071970524325265550) (lf 93462716612650) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7986896951) (lf 846758100785922068) (lf 7986896951) (lf 7986896951))) (node (node (lf 936828446616682632) (lf 548888) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 33538661834773) (lf 7896071250339426730030) (lf 33538661834773) (lf 33538661834773)) (node (lf 23086432280) (lf 891820484734795844) (lf 23086432280) (lf 23086432280)) (node (lf 141304224719085) (lf 9003074048749571244070) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6107127827) (lf 8855220860888101011472) (lf 6107127827) (lf 6107127827)) (node (lf 136352328261800) (lf 138550948364346) (lf 136352328261800) (lf 136352328261800)) (node (lf 15906676933) (lf 7748380183268449107976) (lf 15906676933) (lf 15906676933)) (node (lf 3260681) (lf 945864778902454320) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1220741) (lf 3440961) (lf 1062960569982451786) (lf 1220741)) (node (lf 15302197380) (lf 1080966172666970136) (lf 15302197380) (lf 15302197380)) (node (lf 12027736546106338197510) (lf 990868890211549196) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129722499121) (lf 8707745985290935238668) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1206980094371930122) (lf 3195245) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 26941189349415) (lf 7084333443002902364200) (lf 26941189349415) (lf 26941189349415)) (node (lf 50033618214931) (lf 101161445556272) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121131065) (lf 765703199339659302) (lf 8121131065) (lf 8121131065))) (node (node (lf 14161207443) (lf 548916) (lf 14161207443) (lf 14161207443)) (node (lf 65424633258023) (lf 9150666020136072118318) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725718605853) (lf 990900776048754758) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007735) (lf 7453367404769078444074) (lf 1007735) (lf 1007735))) (node (node (lf 18143888187405) (lf 7084387473004291375120) (lf 18143888187405) (lf 18143888187405)) (node (lf 9224227823600260169882) (lf 9298239982621621616704) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15503777959) (lf 74773770403848) (lf 15503777959) (lf 15503777959)) (node (lf 3195157) (lf 1062970465587003440) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13355786375) (lf 3342663) (lf 13355786375) (lf 13355786375)) (node (lf 127005875364007) (lf 1135039055815114776) (lf 127005875364007) (lf 127005875364007)) (node (lf 13289160840) (lf 860290892853379092) (lf 13289160840) (lf 13289160840)) (node (lf 16577896691) (lf 9002758786880050085908) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731956871) (lf 3277173) (lf 9731956871) (lf 9731956871)) (node (lf 62126769446959) (lf 9298023796645367906344) (lf 62126769446959) (lf 62126769446959)) (node (lf 8929206034056095482002) (lf 828760194346844210) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389615707) (lf 6789203551122010554406) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537312389) (lf 79168327057424) (lf 10537312389) (lf 10537312389)) (node (lf 9076653868811560468630) (lf 1135012667535654964) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778319) (lf 115455701016658) (lf 778319) (lf 778319)) (node (lf 1153058960071049406) (lf 846774590507466800) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 121506840682637) (lf 138548129792016) (lf 121506840682637) (lf 121506840682637)) (node (lf 12685107357) (lf 8855401038958056620110) (lf 12685107357) (lf 12685107357)) (node (lf 7449960491) (lf 8707754990291166740488) (lf 7449960491) (lf 7449960491)) (node (lf 3408159) (lf 1062947375842918450) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 155659) (lf 3178801) (lf 1062950674377801784) (lf 155659)) (node (lf 1319055) (lf 1116978477548142616) (lf 1319055) (lf 1319055)) (node (lf 96718788228421268019740704) (lf 846751503112175624) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16175177963) (lf 7231889365801174908940) (lf 16175177963) (lf 16175177963))) (node (node (lf 11342520455) (lf 3178841) (lf 11342520455) (lf 11342520455)) (node (lf 12416524425) (lf 1080949679992504348) (lf 12416524425) (lf 12416524425)) (node (lf 1695823) (lf 860290894061338662) (lf 1695823) (lf 1695823)) (node (lf 16712114419) (lf 6936777493816350752788) (lf 16712114419) (lf 16712114419))) (node (node (lf 82209907429028706310520840) (lf 3539327) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 102816619585683) (lf 7896026214343152943150) (lf 102816619585683) (lf 102816619585683)) (node (lf 118211661586583) (lf 1062954527768805432) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329366109) (lf 8707745999584586399782) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 31337759285257) (lf 7084306408210998558736) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524816023577) (lf 138550679928886) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990887) (lf 6789068426640514777096) (lf 1990887) (lf 1990887)) (node (lf 3195139) (lf 936852081955274800) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409359877) (lf 3178809) (lf 8707854098070271393852) (lf 1409359877)) (node (lf 10805813393) (lf 105557411659800) (lf 10805813393) (lf 10805813393)) (node (lf 178127595151426) (lf 860278797688422412) (lf 178127595151426) (lf 178127595151426)) (node (lf 16040943823) (lf 7674674273965792755724) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476787339) (lf 3514795) (lf 11476787339) (lf 11476787339)) (node (lf 1053944579064422538) (lf 119857237147676) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 184723389923344) (lf 860290894329774122) (lf 184723389923344) (lf 184723389923344)) (node (lf 16712130791) (lf 9002893894868871446548) (lf 16712130791) (lf 16712130791))) (node (node (lf 1204243) (lf 13087506460) (lf 1204243) (lf 1204243)) (node (lf 64325524332597) (lf 9298023799943902789678) (lf 64325524332597) (lf 64325524332597)) (node (lf 104576584825608357357961242) (lf 936856481008582724) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139104664527037) (lf 882798990016774186) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12550643867) (lf 837748699420852240) (lf 12550643867) (lf 12550643867)) (node (lf 33539064422427) (lf 9298276008120105762874) (lf 33539064422427) (lf 33539064422427)) (node (lf 1876165) (lf 9002758780282980319240) (lf 1876165) (lf 1876165)) (node (lf 3195149) (lf 936859778536783920) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1006706695) (lf 3547567) (lf 9003074071839315427408) (lf 1006706695)) (node (lf 30239724199943) (lf 1135012667535654936) (lf 30239724199943) (lf 30239724199943)) (node (lf 15503843527) (lf 1062926485121916940) (lf 15503843527) (lf 15503843527)) (node (lf 111225898279995991730552880) (lf 9002947933666353479692) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10537246859) (lf 3342701) (lf 10537246859) (lf 10537246859)) (node (lf 91277957943850287122169870) (lf 819747494782468136) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12470512453668770955282) (lf 111063492804656) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 113643749955258445950943288) (lf 9002776811174164250662) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 7748434236364146507923) (lf 12885450816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407757334) (lf 864791188308672564) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 191323345494044) (lf 1098987168514957382) (lf 191323345494044) (lf 191323345494044)) (node (lf 974943) (lf 7748542331546732412970) (lf 974943) (lf 974943))) (node (node (lf 51131384569877) (lf 9150422809263519252496) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723839311931) (lf 131955220676686) (lf 68723839311931) (lf 68723839311931)) (node (lf 66528037642281) (lf 8707664918298619166728) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375385) (lf 1099008059235991600) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13355901063) (lf 3260747) (lf 13355901063) (lf 13355901063)) (node (lf 1035927981531652230) (lf 92369446043676) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 58829979639883) (lf 891794096455729172) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577880275) (lf 765693307493105684) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892706443) (lf 3449251) (lf 13892706443) (lf 13892706443)) (node (lf 62125695639569) (lf 131952670539816) (lf 62125695639569) (lf 62125695639569)) (node (lf 16443400389) (lf 882803389875388466) (lf 16443400389) (lf 16443400389)) (node (lf 8255266875) (lf 6936804525309719674918) (lf 8255266875) (lf 8255266875))) (node (node (lf 3691192343) (lf 9663873040) (lf 3691192343) (lf 3691192343)) (node (lf 31339772813337) (lf 16107044916) (lf 31339772813337) (lf 31339772813337)) (node (lf 14765654176) (lf 129755190755432) (lf 14765654176) (lf 14765654176)) (node (lf 8658067521) (lf 97863514603568) (lf 8658067521) (lf 8658067521))) (node (node (lf 6936696433977169445004) (lf 8855401004873196158992) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 16980091037) (lf 9150666042126304673878) (lf 16980091037) (lf 16980091037)) (node (lf 15906726091) (lf 9002947931467330224136) (lf 15906726091) (lf 15906726091)) (node (lf 3522847) (lf 7674692312553558081592) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1138821) (lf 3326257) (lf 7748515319844572790844) (lf 1138821)) (node (lf 1564827) (lf 11274616856) (lf 1564827) (lf 1564827)) (node (lf 1153027620231151800) (lf 936823495659749384) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16980484325) (lf 828739301008605196) (lf 16980484325) (lf 16980484325))) (node (node (lf 756683911430455428) (lf 3293529) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 10994520702000933650442) (lf 9297978754052024352796) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 131405666967755) (lf 990896932522786854) (lf 131405666967755) (lf 131405666967755)) (node (lf 16712114405) (lf 8707691946493453205524) (lf 16712114405) (lf 16712114405))) (node (node (lf 79724190736521) (lf 107212047810576) (lf 79724190736521) (lf 79724190736521)) (node (lf 102266796662930) (lf 9297978763947629002798) (lf 102266796662930) (lf 102266796662930)) (node (lf 135254360342678) (lf 882808887433527356) (lf 135254360342678) (lf 135254360342678)) (node (lf 114852675792889672658419804) (lf 936839988938145830) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3825410057) (lf 9297915697060171284496) (lf 3825410057) (lf 3825410057)) (node (lf 136902151184567) (lf 7600923351756606799930) (lf 136902151184567) (lf 136902151184567)) (node (lf 1876069) (lf 8707529810309797806088) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 1062952873400696880) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630683653) (lf 3391803) (lf 7674755369545411149892) (lf 4630683653)) (node (lf 1319057) (lf 138546787024920) (lf 1319057) (lf 1319057)) (node (lf 1459221259480481796) (lf 860288693293219852) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040714415) (lf 9002839847275296391180) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624500363) (lf 3342691) (lf 13624500363) (lf 13624500363)) (node (lf 12684976269) (lf 8043708243428550230044) (lf 12684976269) (lf 12684976269)) (node (lf 16174948559) (lf 945860936517435434) (lf 16174948559) (lf 16174948559)) (node (lf 16577880247) (lf 8707800032884510294036) (lf 16577880247) (lf 16577880247))) (node (node (lf 3422773267) (lf 11677319203) (lf 3422773267) (lf 3422773267)) (node (lf 11363716799950966136882) (lf 131953073193006) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 138003542139083) (lf 107764958167108) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445872513900345000124) (lf 1062942977795948586) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12550627467) (lf 1080943082922737680) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550665754) (lf 131954281152576) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7047274567) (lf 801715503818473480) (lf 7047274567) (lf 7047274567)) (node (lf 3326221) (lf 990906273405468720) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2617368583) (lf 3260741) (lf 2617368583) (lf 2617368583)) (node (lf 88859811084653856798556166) (lf 16107044888) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15503777927) (lf 747678908379611156) (lf 15503777927) (lf 15503777927)) (node (lf 132507124990160) (lf 1098955282677825548) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 702640716170477700) (lf 3441009) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1071961176664260774) (lf 1134999473396023336) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14430134419) (lf 12818645040) (lf 14430134419) (lf 14430134419)) (node (lf 1153058410315284664) (lf 882796790993518630) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 29139004497941) (lf 13826023502) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107859607) (lf 1135007169977434164) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980353243) (lf 1098989367538212938) (lf 16980353243) (lf 16980353243)) (node (lf 2105583) (lf 8707800044979138199594) (lf 2105583) (lf 2105583))) (node (node (lf 85837127663781805736280076) (lf 8855301925681393827856) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 35738221977629) (lf 131955757547606) (lf 35738221977629) (lf 35738221977629)) (node (lf 13282196222757368004648) (lf 828737105206640648) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3490073) (lf 9002839868166017318962) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13745036271623) (lf 3408207) (lf 13745036271623) (lf 13745036271623)) (node (lf 57727649128487) (lf 6862972507520915324956) (lf 57727649128487) (lf 57727649128487)) (node (lf 12175328513094792527882) (lf 945837291984273428) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16309182643) (lf 828743699055116308) (lf 16309182643) (lf 16309182643))) (node (node (lf 7600842263877932630150) (lf 3219847) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11216124826914795094032) (lf 8855401018067335692328) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14832672917) (lf 1098976173398417458) (lf 14832672917) (lf 14832672917)) (node (lf 16980599003) (lf 8707691956389057855526) (lf 16980599003) (lf 16980599003))) (node (node (lf 5838659591) (lf 6420169578360718196752) (lf 5838659591) (lf 5838659591)) (node (lf 66524816023607) (lf 1135024762163740724) (lf 66524816023607) (lf 66524816023607)) (node (lf 843877) (lf 1099008064269221996) (lf 843877) (lf 843877)) (node (lf 17249050873) (lf 882806686598234160) (lf 17249050873) (lf 17249050873))) (node (node (lf 8117414155484147122316) (lf 9150566924451595370512) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516151) (lf 666607518017028104) (lf 516151) (lf 516151)) (node (lf 16846250187) (lf 1062924286098735112) (lf 16846250187) (lf 16846250187)) (node (lf 3309863) (lf 9002857885863061717048) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204359) (lf 3375413) (lf 891816087292264508) (lf 1204359)) (node (lf 855771900466610318) (lf 819750793317302296) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 581699) (lf 74773770788872) (lf 581699) (lf 581699)) (node (lf 7584211047) (lf 945832893065068556) (lf 7584211047) (lf 7584211047))) (node (node (lf 2885787659) (lf 3440987) (lf 2885787659) (lf 2885787659)) (node (lf 90068884532267569981440010) (lf 9297996768450533867548) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1071971074416656582) (lf 1062954526560845862) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 8121147507) (lf 7453331363877431509012) (lf 8121147507) (lf 8121147507))) (node (node (lf 114908697043081) (lf 1080971122617221136) (lf 114908697043081) (lf 114908697043081)) (node (lf 1089973376620322962) (lf 8855274920576303972398) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 23086432342) (lf 103361073111100) (lf 23086432342) (lf 23086432342)) (node (lf 114852675792886373586534460) (lf 990883184466690086) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1946378251) (lf 7084333429808762830864) (lf 1946378251) (lf 1946378251)) (node (lf 1116998273120780456) (lf 117660227125306) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 7852630117) (lf 6789149491433807593480) (lf 7852630117) (lf 7852630117)) (node (lf 3350935) (lf 107759119401008) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 3178813) (lf 1062957271447568452) (lf 13221568645)) (node (lf 417827) (lf 1116992771199516696) (lf 417827) (lf 417827)) (node (lf 56630687948871) (lf 882782499154460684) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129856913489) (lf 8707709956493916209164) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 15944059559941) (lf 3260777) (lf 15944059559941) (lf 15944059559941)) (node (lf 1941645) (lf 9298239962830412316700) (lf 1941645) (lf 1941645)) (node (lf 1712273) (lf 1098971775352168490) (lf 1712273) (lf 1712273)) (node (lf 2039929) (lf 9003001981259928535060) (lf 2039929) (lf 2039929))) (node (node (lf 10403094675) (lf 1116999921649516590) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 9298086850338686091310) (lf 1499191) (lf 1499191)) (node (lf 1126020867820241050) (lf 1098986074036666436) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 1056891) (lf 828755796904312874) (lf 1056891) (lf 1056891))) (node (node (lf 1286173) (lf 8043600150440423374864) (lf 1286173) (lf 1286173)) (node (lf 7010609527555859234970) (lf 9150512907644345892928) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16040911047) (lf 891787497708060680) (lf 16040911047) (lf 16040911047)) (node (lf 3457297) (lf 115455700910128) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4765048839) (lf 3211591) (lf 4765048839) (lf 4765048839)) (node (lf 96218610196615) (lf 981897974504865816) (lf 96218610196615) (lf 96218610196615)) (node (lf 13356277897) (lf 860285395295158292) (lf 13356277897) (lf 13356277897)) (node (lf 7852679251) (lf 7231871355800711905300) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301739535) (lf 3539313) (lf 5301739535) (lf 5301739535)) (node (lf 35737416622121) (lf 102265856147496) (lf 35737416622121) (lf 35737416622121)) (node (lf 133605361377491) (lf 134148203733040) (lf 133605361377491) (lf 133605361377491)) (node (lf 140754200461496) (lf 990883183661023270) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 10182836929063844724740) (lf 16644595832) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 7010591510958326464662) (lf 1135009369000722484) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980353181) (lf 114356189388880) (lf 16980353181) (lf 16980353181)) (node (lf 2056383) (lf 1062942977796407338) (lf 2056383) (lf 2056383))) (node (node (lf 121506572230805) (lf 117657408552976) (lf 121506572230805) (lf 121506572230805)) (node (lf 11658630518499585720348) (lf 136355548954736) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 7449976939) (lf 8117414143935113560072) (lf 7449976939) (lf 7449976939)) (node (lf 3473693) (lf 9002893911361545863218) (lf 3473693) (lf 3473693)))) (node (node (node (lf 22541666230281) (lf 3211601) (lf 22541666230281) (lf 22541666230281)) (node (lf 31339370061833) (lf 8043564128240474112028) (lf 31339370061833) (lf 31339370061833)) (node (lf 120410416439435) (lf 1062954525352886292) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727597867061) (lf 909808493555744788) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 44531361898509) (lf 3506557) (lf 44531361898509) (lf 44531361898509)) (node (lf 32439284441139) (lf 837765192095268910) (lf 32439284441139) (lf 32439284441139)) (node (lf 120960373522580) (lf 846777891391242296) (lf 120960373522580) (lf 120960373522580)) (node (lf 16846250203) (lf 7748479278952925855782) (lf 16846250203) (lf 16846250203))) (node (node (lf 12282159239) (lf 7084252365015470014480) (lf 12282159239) (lf 12282159239)) (node (lf 35737953542185) (lf 105565330604086) (lf 35737953542185) (lf 35737953542185)) (node (lf 942183) (lf 630578717843881992) (lf 942183) (lf 942183)) (node (lf 17249018097) (lf 945857082320945200) (lf 17249018097) (lf 17249018097))) (node (node (lf 221207) (lf 9298275985030361579536) (lf 221207) (lf 221207)) (node (lf 1564855) (lf 765686709819359240) (lf 1564855) (lf 1564855)) (node (lf 1941613) (lf 6789068428839538032652) (lf 1941613) (lf 1941613)) (node (lf 3195179) (lf 8117504242315940200504) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 286725) (lf 3440943) (lf 990893080071340088) (lf 286725)) (node (lf 86441664369572614215221262) (lf 10469212184) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 96718788228421268288241712) (lf 860288693024784392) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1639378441600868458) (lf 747674510937079820) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 9740061028098951421956) (lf 3195219) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 12416524455) (lf 837755296490618908) (lf 12416524455) (lf 12416524455)) (node (lf 1053955576127045770) (lf 105014500917286) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13724936101522781798452) (lf 1062930883168043028) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 44533509398541) (lf 3441023) (lf 44533509398541) (lf 44533509398541)) (node (lf 63225878437907) (lf 6863008546213539004462) (lf 63225878437907) (lf 63225878437907)) (node (lf 5839151175) (lf 936849883938816056) (lf 5839151175) (lf 5839151175)) (node (lf 68727732084845) (lf 7453367402570055188518) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1677910037) (lf 9297861653864642740240) (lf 1677910037) (lf 1677910037)) (node (lf 66524279119897) (lf 119858981978166) (lf 66524279119897) (lf 66524279119897)) (node (lf 1990885) (lf 8707493781512778776584) (lf 1990885) (lf 1990885)) (node (lf 2105537) (lf 882808885621522480) (lf 2105537) (lf 2105537)))) (node (node (node (lf 873778601320824964) (lf 3424567) (lf 8117513251714218213436) (lf 873778601320824964)) (node (lf 2214797329) (lf 1116988373152940056) (lf 2214797329) (lf 2214797329)) (node (lf 1663171) (lf 1098953083654496264) (lf 1663171) (lf 1663171)) (node (lf 16175194343) (lf 9002812825677532119052) (lf 16175194343) (lf 16175194343))) (node (node (lf 10403029131) (lf 3277149) (lf 10403029131) (lf 10403029131)) (node (lf 15772115115) (lf 9298023790048298139676) (lf 15772115115) (lf 15772115115)) (node (lf 1712209) (lf 105014769352746) (lf 1712209) (lf 1712209)) (node (lf 7986798647) (lf 8707709960891962720276) (lf 7986798647) (lf 7986798647))) (node (node (lf 936836693155233932) (lf 1597464) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 64325524299827) (lf 8043645202929371578414) (lf 64325524299827) (lf 64325524299827)) (node (lf 1794139) (lf 909834889686761540) (lf 1794139) (lf 1794139)) (node (lf 141304224719069) (lf 801734195516145706) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6107389979) (lf 9150368766067990708240) (lf 6107389979) (lf 6107389979)) (node (lf 1531963) (lf 8855419042361449857082) (lf 1531963) (lf 1531963)) (node (lf 1941733) (lf 8117315064743311228936) (lf 1941733) (lf 1941733)) (node (lf 3293449) (lf 108858631045168) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221666949) (lf 3473729) (lf 945870277937086544) (lf 13221666949)) (node (lf 1368103) (lf 12885426200) (lf 1368103) (lf 1368103)) (node (lf 12027736550504384708614) (lf 105012756545548) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129454063665) (lf 8707773006888699510796) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1206980094170578948) (lf 3244397) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 26941189316623) (lf 95668786282536) (lf 26941189316623) (lf 26941189316623)) (node (lf 12470512453668972421186) (lf 105015977410608) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8658034793) (lf 7231889380094826070054) (lf 8658034793) (lf 8658034793))) (node (node (lf 12013756563) (lf 138546787147828) (lf 12013756563) (lf 12013756563)) (node (lf 93694038668630720082395158) (lf 9298239972726016966702) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 191323345494106) (lf 108864469794886) (lf 191323345494106) (lf 191323345494106)) (node (lf 1007727) (lf 7674728333653995716650) (lf 1007727) (lf 1007727))) (node (node (lf 33537319477261) (lf 102264245534736) (lf 33537319477261) (lf 33537319477261)) (node (lf 1548349) (lf 9298276011418640646208) (lf 1548349) (lf 1548349)) (node (lf 1108016365720617126) (lf 1062924286098276360) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3277077) (lf 1098999263142838320) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208351879) (lf 3162443) (lf 11208351879) (lf 11208351879)) (node (lf 819750800968704134) (lf 1135043453861691416) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 13960265864) (lf 882810540257738772) (lf 13960265864) (lf 13960265864)) (node (lf 16846332147) (lf 765693303735009300) (lf 16846332147) (lf 16846332147))) (node (node (lf 11745239183) (lf 3309941) (lf 11745239183) (lf 11745239183)) (node (lf 62125695688721) (lf 113260972589096) (lf 62125695688721) (lf 62125695688721)) (node (lf 14832787653) (lf 860290894866645042) (lf 14832787653) (lf 14832787653)) (node (lf 8389615675) (lf 7231925408891845099558) (lf 8389615675) (lf 8389615675))) (node (node (lf 85771907383428) (lf 819734300642705424) (lf 85771907383428) (lf 85771907383428)) (node (lf 1515577) (lf 13825065012) (lf 1515577) (lf 1515577)) (node (lf 17248788689) (lf 1098993765584724050) (lf 17248788689) (lf 17248788689)) (node (lf 2105473) (lf 882803388063301680) (lf 2105473) (lf 2105473))) (node (node (lf 121506572181645) (lf 7896134284241535614992) (lf 121506572181645) (lf 121506572181645)) (node (lf 16980091067) (lf 9150548944137946316878) (lf 16980091067) (lf 16980091067)) (node (lf 7181262891) (lf 8707773004689676255240) (lf 7181262891) (lf 7181262891)) (node (lf 3440927) (lf 1098976173398753330) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 286739) (lf 3211569) (lf 1098979471933636664) (lf 286739)) (node (lf 1564833) (lf 92362466721816) (lf 1564833) (lf 1564833)) (node (lf 106115557171361) (lf 882810539452432392) (lf 106115557171361) (lf 106115557171361)) (node (lf 16980484331) (lf 765688909446594572) (lf 16980484331) (lf 16980484331))) (node (node (lf 92918464454789) (lf 3211609) (lf 92918464454789) (lf 92918464454789)) (node (lf 101166412513416) (lf 1134992876326256668) (lf 101166412513416) (lf 101166412513416)) (node (lf 100949364644900102929465358) (lf 882810541465698342) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980549875) (lf 6936804515414115024916) (lf 16980549875) (lf 16980549875))) (node (node (lf 82209907429036952849072140) (lf 702640711203520528) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 133603213631667) (lf 8043600166933097791534) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804116164759) (lf 1098983324787834936) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329366077) (lf 9002893904764476096550) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1677893641) (lf 92368640737296) (lf 1677893641) (lf 1677893641)) (node (lf 66524279021593) (lf 9150666024534118629430) (lf 66524279021593) (lf 66524279021593)) (node (lf 1990891) (lf 6936642379230459625480) (lf 1990891) (lf 1990891)) (node (lf 3219847) (lf 945859281344233520) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630585349) (lf 3277113) (lf 1062952873401057340) (lf 4630585349)) (node (lf 12953329821) (lf 426008) (lf 12953329821) (lf 12953329821)) (node (lf 178125514752004) (lf 860280996711710732) (lf 178125514752004) (lf 178125514752004)) (node (lf 16040943791) (lf 8117396131735627300876) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624270987) (lf 3162467) (lf 13624270987) (lf 13624270987)) (node (lf 1548459) (lf 131951865233436) (lf 1548459) (lf 1548459)) (node (lf 1513271052884099088) (lf 882810541734133802) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16712130775) (lf 9002902902068126203924) (lf 16712130775) (lf 16712130775))) (node (node (lf 1812111379) (lf 11274616867) (lf 1812111379) (lf 1812111379)) (node (lf 64325255864341) (lf 113261375242286) (lf 64325255864341) (lf 64325255864341)) (node (lf 104576584825608357357895706) (lf 945863686705791044) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139104664395965) (lf 891806189405732906) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14698127515) (lf 864770297587728400) (lf 14698127515) (lf 14698127515)) (node (lf 67623924949035) (lf 113262583201856) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892455) (lf 765686706665242632) (lf 1892455) (lf 1892455)) (node (lf 3244301) (lf 1062960569982206000) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1543577607) (lf 3178821) (lf 1062964968028962898) (lf 1543577607)) (node (lf 56628540203047) (lf 13825064984) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893165191) (lf 1098983321835044876) (lf 13893165191) (lf 13893165191)) (node (lf 111225898279994892218925104) (lf 8707809035685718540300) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 9731940485) (lf 3285391) (lf 9731940485) (lf 9731940485)) (node (lf 91277957943850287122137102) (lf 864783491727261736) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 102158438020456222074355730) (lf 114355585286192) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 136905775554745) (lf 801731996492890150) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1220629) (lf 13087801408) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 12214255668) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810651) (lf 990902975072010314) (lf 1810651) (lf 1810651)) (node (lf 115457138689183988937637950) (lf 909820590197129258) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 51131384569869) (lf 9297996761853464100880) (lf 51131384569869) (lf 51131384569869)) (node (lf 33539064504349) (lf 136353267253326) (lf 33539064504349) (lf 33539064504349)) (node (lf 13282196226605860044900) (lf 9002812823478508863496) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3408153) (lf 6936804531906789441586) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13356032135) (lf 3293515) (lf 13356032135) (lf 13356032135)) (node (lf 1384489) (lf 9297915703657241051164) (lf 1384489) (lf 1384489)) (node (lf 50033081278475) (lf 909808494965243924) (lf 50033081278475) (lf 50033081278475)) (node (lf 16577880243) (lf 8707628896098669903892) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745222791) (lf 3506553) (lf 11745222791) (lf 11745222791)) (node (lf 62126769446929) (lf 136350717116456) (lf 62126769446929) (lf 62126769446929)) (node (lf 14161584277) (lf 891810589130145842) (lf 14161584277) (lf 14161584277)) (node (lf 8255135803) (lf 7231952430489609371686) (lf 8255135803) (lf 8255135803))) (node (node (lf 5838675991) (lf 1080943082922508304) (lf 5838675991) (lf 5838675991)) (node (lf 66524279136309) (lf 16643981364) (lf 66524279136309) (lf 66524279136309)) (node (lf 17181671584) (lf 129749620686943) (lf 17181671584) (lf 17181671584)) (node (lf 8658034801) (lf 1062947375842476080) (lf 8658034801) (lf 8658034801))) (node (node (lf 8117288054694580748428) (lf 9150548910053085855760) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1135012671898730652) (lf 9298276037806919712880) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15906726059) (lf 8707809033486695284744) (lf 15906726059) (lf 15906726059)) (node (lf 3162407) (lf 8117414170323392626744) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204357) (lf 3162419) (lf 882808888037507132) (lf 1204357)) (node (lf 1237135) (lf 1080956277062172696) (lf 1237135) (lf 1237135)) (node (lf 1153027620231151776) (lf 945830694914506760) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1135039063399416036) (lf 846753699786522636) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1138699) (lf 3342681) (lf 1138699) (lf 1138699)) (node (lf 10994736881380318601250) (lf 7084387479601361141788) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 114912858300559) (lf 105014501376038) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980549861) (lf 9002839851673342902292) (lf 16980549861) (lf 16980549861))) (node (node (lf 114908697059469) (lf 878307490117713936) (lf 114908697059469) (lf 114908697059469)) (node (lf 133053390700723) (lf 7084387489496965791790) (lf 133053390700723) (lf 133053390700723)) (node (lf 135254360244374) (lf 936852082962071612) (lf 135254360244374) (lf 135254360244374)) (node (lf 114852675792889672658419772) (lf 8707800042780114944038) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 84626873552489231146975240) (lf 783705503489703952) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 136901614297257) (lf 8855301948771138011194) (lf 136901614297257) (lf 136901614297257)) (node (lf 7315726437) (lf 9002677715489687502856) (lf 7315726437) (lf 7315726437)) (node (lf 3293443) (lf 1098981670956531760) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9463472261) (lf 3440955) (lf 8707773037675025088580) (lf 9463472261)) (node (lf 1581217) (lf 864791188308672536) (lf 1581217) (lf 1581217)) (node (lf 1876165) (lf 828739303625916428) (lf 1876165) (lf 1876165)) (node (lf 8855513644349823500462) (lf 7305757406889440149516) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7453250302387237781643) (lf 3178857) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15906349227) (lf 8043744272225569259548) (lf 15906349227) (lf 15906349227)) (node (lf 14027448465) (lf 105014769811498) (lf 14027448465) (lf 14027448465)) (node (lf 16577781975) (lf 9002947938064399990804) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570256915) (lf 11677491246) (lf 5570256915) (lf 5570256915)) (node (lf 93091568025198314593337364) (lf 136351119769646) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510733373595) (lf 107759119622212) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445872513899808129212) (lf 1098971775351783466) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14698111115) (lf 1134986279256490000) (lf 14698111115) (lf 14698111115)) (node (lf 94905178124558541550600218) (lf 136352327729216) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7047274535) (lf 828737101985349640) (lf 7047274535) (lf 7047274535)) (node (lf 3375377) (lf 114356189265968) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4764852231) (lf 3293509) (lf 4764852231) (lf 4764852231)) (node (lf 88859811120682653817520134) (lf 16643981336) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127008023109831) (lf 860280997248581652) (lf 127008023109831) (lf 127008023109831)) (node (lf 140753663541456) (lf 9003074034455920082956) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 1171471) (lf 3457393) (lf 1171471) (lf 1171471)) (node (lf 1071961176664260750) (lf 7084369471799921393704) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309248211) (lf 6980100144) (lf 16309248211) (lf 16309248211)) (node (lf 1153058410315284664) (lf 891803990382477350) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 29138736029701) (lf 14362894422) (lf 29138736029701) (lf 29138736029701)) (node (lf 135802102669479) (lf 864793387331960884) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832853149) (lf 945870277333106768) (lf 14832853149) (lf 14832853149)) (node (lf 2105535) (lf 945849387216158762) (lf 2105535) (lf 2105535))) (node (node (lf 85837127663781805736230924) (lf 9150449830861283524624) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723839311925) (lf 136353804124246) (lf 68723839311925) (lf 68723839311925)) (node (lf 13282196226605860044840) (lf 9002839845076273135624) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3375389) (lf 7231970451485188653106) (lf 3375389) (lf 3375389)))) (node (node (node (lf 22541129293831) (lf 3457359) (lf 22541129293831) (lf 22541129293831)) (node (lf 31338833174537) (lf 7084333436405832597532) (lf 31338833174537) (lf 31338833174537)) (node (lf 12175328519691862294538) (lf 990873288258060308) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 9224480056519836713138) (lf 846758097833033748) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1187857) (lf 3375485) (lf 1187857) (lf 1187857)) (node (lf 91882494649641645491159056) (lf 9150666016837537234984) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 16443482261) (lf 1098983324385181746) (lf 16443482261) (lf 16443482261)) (node (lf 16980598971) (lf 9002839861568947552294) (lf 16980598971) (lf 16980598971))) (node (node (lf 5838921751) (lf 702640710196887568) (lf 5838921751) (lf 5838921751)) (node (lf 31339772715033) (lf 1080983764853276724) (lf 31339772715033) (lf 31339772715033)) (node (lf 876645) (lf 1099008059235991647) (lf 876645) (lf 876645)) (node (lf 17249050865) (lf 891813885987192880) (lf 17249050865) (lf 17249050865))) (node (node (lf 8117414157133615890572) (lf 9298140877041540218896) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 516143) (lf 860278797419986952) (lf 516143) (lf 516143)) (node (lf 16846250155) (lf 1098953083654569992) (lf 16846250155) (lf 16846250155)) (node (lf 3326247) (lf 7674728341350577111096) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597575) (lf 3391797) (lf 909830485801779260) (lf 1597575)) (node (lf 1318945) (lf 837765192095219736) (lf 1318945) (lf 1318945)) (node (lf 614467) (lf 1062924286098399240) (lf 614467) (lf 614467)) (node (lf 7584211023) (lf 990868890009862156) (lf 7584211023) (lf 7584211023))) (node (node (lf 5033271307) (lf 3473755) (lf 5033271307) (lf 5033271307)) (node (lf 12550791339) (lf 105563585773596) (lf 12550791339) (lf 12550791339)) (node (lf 936862535504150670) (lf 1062940778773078054) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8121147479) (lf 7674692292762348781588) (lf 8121147479) (lf 8121147479))) (node (node (lf 114909770817677) (lf 1116999919636250640) (lf 114909770817677) (lf 114909770817677)) (node (lf 33538930286643) (lf 9150422825756193669166) (lf 33538930286643) (lf 33538930286643)) (node (lf 23086153752) (lf 1062954528037240892) (lf 23086153752) (lf 23086153752)) (node (lf 139105067245805) (lf 8707854085975643488294) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 3959660571) (lf 95667175669776) (lf 3959660571) (lf 3959660571)) (node (lf 136352328261814) (lf 119859250413626) (lf 136352328261814) (lf 136352328261814)) (node (lf 7315693637) (lf 6936723444023752441864) (lf 7315693637) (lf 7315693637)) (node (lf 3178761) (lf 1062957271447273520) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000375941) (lf 3350935) (lf 1098986069003403332) (lf 10000375941)) (node (lf 1384581) (lf 1135007169977434136) (lf 1384581) (lf 1384581)) (node (lf 47834057990151) (lf 891789698409218060) (lf 47834057990151) (lf 47834057990151)) (node (lf 70926084186217) (lf 7453367388276404027404) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9887580933094851559428) (lf 3309929) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 15906349197) (lf 9298275991627431346204) (lf 15906349197) (lf 15906349197)) (node (lf 16174948497) (lf 105015306240048) (lf 16174948497) (lf 16174948497)) (node (lf 66528440393833) (lf 1062930883168501780) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12013707411) (lf 1135002771930857507) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796967) (lf 8855401021365870575662) (lf 31339772796967) (lf 31339772796967)) (node (lf 1126020867820175514) (lf 1098986069003329604) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 1056887) (lf 7305757423382114566186) (lf 1056887) (lf 1056887))) (node (node (lf 15944730714125) (lf 8855256889685120040976) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227824150620029098) (lf 8855401031261475225664) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16040911015) (lf 936823494652854280) (lf 16040911015) (lf 16040911015)) (node (lf 3490065) (lf 1062964968028782640) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9597689991) (lf 3227975) (lf 9597689991) (lf 9597689991)) (node (lf 127005338443943) (lf 1135020364117164056) (lf 127005338443943) (lf 127005338443943)) (node (lf 14027382921) (lf 801722103908155412) (lf 14027382921) (lf 14027382921)) (node (lf 7852679219) (lf 7674593213570546450452) (lf 7852679219) (lf 7852679219))) (node (node (lf 3154239499) (lf 3178869) (lf 3154239499) (lf 3154239499)) (node (lf 26941189333009) (lf 105564391079976) (lf 26941189333009) (lf 26941189333009)) (node (lf 120410953375891) (lf 134153237332016) (lf 120410953375891) (lf 120410953375891)) (node (lf 2056315) (lf 91266444820518) (lf 2056315) (lf 2056315))) (node (node (lf 10182836931262867980292) (lf 16913031292) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9076653869361651925158) (lf 12885426228) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980353181) (lf 1062963868517261392) (lf 16980353181) (lf 16980353181)) (node (lf 2023663) (lf 1098971775352242218) (lf 2023663) (lf 2023663))) (node (node (lf 121506572230797) (lf 119856431841296) (lf 121506572230797) (lf 121506572230797)) (node (lf 11658900734477227950108) (lf 138554572243056) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 8255283307) (lf 846751503716155400) (lf 8255283307) (lf 8255283307)) (node (lf 3490077) (lf 9002902918560800620594) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9739988966106397196292) (lf 3244369) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 57728186064937) (lf 8855220867485170778140) (lf 57728186064937) (lf 57728186064937)) (node (lf 129206509461643) (lf 1062930883168428052) (lf 129206509461643) (lf 129206509461643)) (node (lf 13724936103172250681444) (lf 936830091722620948) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 26939175854089) (lf 3539325) (lf 26939175854089) (lf 26939175854089)) (node (lf 30240126951443) (lf 864786790262145070) (lf 30240126951443) (lf 30240126951443)) (node (lf 134155184259220) (lf 882810542673657912) (lf 134155184259220) (lf 134155184259220)) (node (lf 16846250171) (lf 8117414160427787976742) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429642887) (lf 85771570872336) (lf 14429642887) (lf 14429642887)) (node (lf 35737953542169) (lf 8855301946572114755638) (lf 35737953542169) (lf 35737953542169)) (node (lf 942187) (lf 6789032397843495747592) (lf 942187) (lf 942187)) (node (lf 2105593) (lf 990893079265738800) (lf 2105593) (lf 2105593))) (node (node (lf 221199) (lf 783712100156669976) (lf 221199) (lf 221199)) (node (lf 1564847) (lf 74771018940424) (lf 1564847) (lf 1564847)) (node (lf 68727060930667) (lf 6936642381429482881036) (lf 68727060930667) (lf 68727060930667)) (node (lf 3244331) (lf 936849884542795832) (lf 3244331) (lf 3244331)))))))
set_option maxRecDepth 524288 in
private def p33187 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a148c5c4332313215c473518782622e028c2c7c911cd460e031806f08c9460603785c508b145fe07780eb004d10ce20d84329d0715642b74ddd9d063e440e48e1e923b06d448e4ad7844a0f2c51bc19f03a51f8642687e094271bdc1df4a118c4e18942c948eb91da23aa1bcc379146e284c1ba8a10946f0e341bd8ad686f30e3c1bc838b146d36466ef8d850392364a6c1cddd1b0607340e78d789b0736440e48d829bbb363c6c081cb1bb945f60318039012945ee095884ea2f31d4c3ac87309703106c01a815d224a10ca51ecb81147945de0d580cd03d945d67828e650392382a8b9c7770c261cca8b8c6b708a2145a8b7c46508d2124c22c43c187f60f028b6c03b00c6025245ac5e3013a160414c88b5100720fc4014b8197020e241b98ada97032b8c1bb8b80a2d7367c6c481c91af528f651e8a1906e2292a8b4c01d0129459e3aa85e90e6d45962e185bf0ec9458e14f83be861308f41844b2b85ce2caa8b0c6f7078143563bb90d4a2bf16d402985d522bb020c8adc8bf0f4f22ac3d350938c9a20168498804a2b3036c16743458b7219841a2858104ae1e7445a43c387f60f0a8abc3fb0dee0f0a8aac1ad03e5454e3b4867d0e31454611680d1024d0b661ff82d8a29f0fe41178412a29b166c2ea514b8476027414a514985aa451e319862f0b2545162838520a28708ec04e829aa28312ec3c18572a27f06540c78dfc88331e1c20c513d8b3610ca89dc28706c209b2748ce951bfa39a421a8e90a27342343d54b6396c636dc0828e1496c7041c0848d7e96a739d40c78db6945741945158a33169a0e345a94a3386e60dec5b14a2ba0ca28cc5158375145944de0228166a26b1d643a886da9c0f0a041398e06a26736ac6e382751be944c63b58718a25f3b5413d8f9c886300cc218512d87f6199c33583be8ff708ec051829a886b167c2f1841b04760274019829b0ff610d242bc8ab10ad44ae2d68049048944a62d586988f9322ac3e451278836072c85590cd224b21643e5c83f0f9541be2e2906ea2471d743ad875904ca0d9410b82daa2431dec39b511f8f0e447611b8416a23718841fb82e701b60b3288cc0e7024d445e3bd8416a22b1db420451138466105a39dc0d1019a1cec0338026a223106c218c59f0861443e70c82b91f0d430604e90c0a21b16743878608a217197c098815d061204ac3e150e9846a43a2880c787220144260c7815c902f028c14c412b91e6205a092c12b041a0492883c18f1cf144160228244a2070b84175899ca20308dc2b950ff829613921a5c3f5069543f63d08850a1f700bc21850f9884a01a40798458a1ef009c839831106c143d60558484a1e706bc0d58484a1e3240c40247d991f61f62877c64d212621ca876c6f30de2164a875c23321d3039c09450e787f21e041ca8418a1cb0fe420c50e383fe043a870c1a10a5d437e31082e10c9942660799098a1bb02ac24450db8df2135c29e50d987d61cca86bc6ef034e0ed286ac6250ec9434e2ad856ea1a3091402480450a05433e33a814b063107de119812283eb07d410481f6a17b160485e8608a19b0ca4865c13102bd43261c4837716f9431e2dd805d088d1e8647a87a0a18b00fc0b346dd846a1e1c25e85728db31b743a986d8a1871c3430450c18056041406150bf8f16213a85ec8c311e622ba85dc70d0d0d42e62f08604a16f178c30250b58e1e15da859c4310c1242c642988c791d2231a856c70f0d0d1fee85687fa8f2b1e544728686a15f1aec0c0836090cf219c856c8f3109d42ae2d08035086942a6099815ea14f1aec0c08514a14b044447c88fb0f711f1e46787c6a143083410582d90ebe0d8a305c62b05b1181e21390a08aef182c2bb86068cb342740b346558caa1d5432c50a38bc21822850c5f9016a121a84fc6ff077d1e4e2c986370cce1d923c7c6430b2e1c3c17a880f10221e3c3c988c51176180c2bd85d2a13b04f409d821ca137205c47988dea11f17543f7d08f0fdd426631a84a0a12f0ffc16b50578c6a129239dc1d903c2033410e813b20ad1ce639c87510e75415e06a802703b2078482b47f78b5640fa3cec79d0fed218e4558862a0fb41f43fd50958e9e193448090939206234242dc8f310cd1e2e3c5885aa123216c847c8f3116d423647987fa800f001c00185e30531422e2f185e11e89222e3ca888aa11316d422250878baa22e63c788b8a10b17542be867e90bb1e3c42e50838d823892840c799100141fe433907d91e6230a83dc76b0c991fc647a87f090df385c15d8e2285a70ffc16947998f3221ba83cc7f111ea1ff283bc8f30fdd206640c87ff91d21ffa83ac5b70ba91ef646c87bc82ff05ec0bf8026a0e705f40bc8026882f0fe420b507181b60b8c088506f80de09aa836c833120623da205c3f1081541ae09f8318a0cf02240478026a0cb41948339069870e0dbc51b5067a0ca2e041b68a4aa0cb0e041b4837f1479418e32386452019418609f905f8cd60c6282ec20b042207ca4a8c20d042607ca49dc34f073d24ce365819514ad24763ab8751054a0f0a489c91312a2245c17389329227244c49d82e31239266e177899a9fcb3f9418f905ba0b619143208f92a0b73e54323902e9fcb416c7b786471fc9416e32286411ed9244e17282ef12254166033905780d6087282ac2e505de269a217c41b085d) (ReplayFast.packedGroup 6 0x496e205925983aa495e3ef8848a4ab1e0c32b525388d64262928c20d0ae5493e90b829f082e08241069212a49b1d6c8ef524b841a104a924c30d004d15763bc855ca423067c9085247835206ac0135245848e0a3a908c3d32421490e1199116a4831ef43f44875913621d2468c8d10c9548fe0d4816303e148f63a987590e6d48ee3da88cca4731de437b8736a46f1ddc3098652a46b1acc3b252338c46123a337c66f0ec948c6117922f8f0a105a916c623059948ae3aa82d8a42b06b490a52298f321faa913c033018d489637f83c2a4471bd42a88736a4430a7c8ef821322ad487e1ec876d081548763bb8613231d486e1518592a433036c171810ea42f0a7c3a887550786084c8ef50dfa1be242413d8110a42b0a7c909d1df0eb60f0a908c6e7076d483e3b6920d88161c6c905c8e51085482612d8363042e182a903c8b90f59481645c88c4a407446c87887b6a4030a8c2fd51ff8ef246da8fec08f019e04928fdd07306c547e60708490a3ef129c2b551f58e0215020cdc19b03a547ce3088592a3e3033c0658026a3df41cc1ae51bd8c3e46f28f6c2e301b647a28f5c03f01a947a620591c3021d479637d91e4a3cf039409451e583620c4c1e251e3897644028eec62105ca47728f0c0e723bf0a7c84b51dda38e237432551db8fb21f9247fc71b0fc31f8447f51d9834e1bbc1db51d781ce45428eac44d0b25474e0318268a1c7438c0ea51d1846215ca8e7c4a72201473630f848ea39706842a291c98dca14ba3a0c44b0946193e3af85168c93193c3a08648a38f08948e2c7730815470e3df8848a383039c84b455d8aba46ca8dfc03b048946f606e848ea377235c32648dd909623728dcc2350add46de25e91b5846a15ca8d9c2310add46c630f864ca35f21cc3db51ad8c56425a8d5c635212d46a631182ce8f8304443e0864ca34f222c42a51a58dca14b28d1c3f9083146862a1856ea31b215c3f5516f9f063ca47ba84351c29458e02f8061043945663cb87eaa293081c45947c18f82237289ec01b012944ee2d0918ca24f112c28b51158dca23b2885c0dd0221442607582d2a20712fc32a50fb8c560b5287bc14b0cea0c6a870c8e50e39435638c859d0e351cee01f873aa19b109c8b748b5847622d2861d13b04d142ee1fe90f6a167106c85950858b3242121a2c239068942861ff9148a11308f48855071805a442251ec59d217528ce2ce90c2921b00bc89e490b8de64352484c3f722b1241e1ff916292070db4519437986f228f247dc2ed220523e61f8911491eb106c87d48f3806a449a40bc5e7102d23b62b090e091d3083c85048d9883a4222456c035219922ae35686d2881b0fc420642cd87ee0b3214bc23b052d0a6e11d829a853b08ec14e429984760a6223cc41f08f122861159070888310742204447883a111a1a6c3f50699095e11c825684a708e412942558472095212cc23904b10b3e1fb82ce88eb107c23a434987ea0d221a3c3f5068d0ece1f983b2852b08ec14a430b847a0c2a204c3f10811101e1f88406880b0fc4202484d806a10ba216c41b0859132e21084ca888710742214445883a1112224c41d0891131e21084c6899f108426744c988421322297c5610a5d123e2b2848e8a57158429547e7909a1f9a425c84d109520ee426883a9057213441547c1909a1f02103c8ad040d1f7e45687de90f322b443c483f915a22823dfc8ad0f7d1f5645687d4802320fc0084815907e20523dac83f0f691ea641f87a88f2f22ac3cb48a9915622a244ac8ab1129220645588808f6722ac3d948d791b2235a43bc8d910ed202646c8808904323b441048e591f623e244dc8fb113520d647d8834903f23ec40f48af920622ba3cdc9030f352266481889890e7240c4394833920620ca411c9031045233e46788e4914f233c4534893919e224a417c8cf105d229647488a490ff23a443f486b91d221aa408c8e910211ebe47487ae911f23d4447487d91ea21f2407c8f5101d1fb647987ec8f1323cc3c4488591e622123a7c9090e9d2416486874e920324143a748b392161d3a458c9070e9d22be480874e8b0322c42c047ed915e16023f5c8b30b01081e3f582068fd31fa410347e78fda081a3f1c7e7040d1e6e3f1820680231e6c00847978f2e00423c8c79100211e363c680108f131e2400843b187e60ec21dac3f307690ede1f983b68a631584298452d8ac214b2248c565092111ce20f847288ef107c23b4471883e11c2266c4210999284e1fd8a12a2db0a248b64419846e10628b3c75b22cd45861fd91608ff7179c3fd511984664462879c42721e543d621390f4a1ff19d487f50dd884e4372855c41b2155434e11890d2a1af0fcc86b50c7883a431a305c3ff0c15427e1fd909e8fef16b43fb42d587fe0b5216dc3ff05b5122e213848a890b109c2424483884e120a1afc3fd06bd0d8e1fe836286cb0ff41b243c587f60f121dfc3fb077d0ef61fd83bc89cb10a4272435d87fa0d721b0c3fd06c111662128458890f109c2434489884e122220ac3f90829104e1fc8412a30310948c0519f8b564412857c3fd215d467601c916902cd1f4647687d085af099c13585bf05ad466e16980ef01ce02523f2c7e5040d466601a8432a32f057c8cad1250865464e2c686988ff323b43fc482791da209a8c8d09b0611463e3158652a31b)) (q (ReplayFast.packedGroup 6 0x323c6508c95265e327499682bb190a3234643832707522d5c57e8a8707b20b945ae861316b54cbe64a8c8f19420ff41fd92a119121d743ab83f90bfa4cbc6468733064e1c3c5b28a8f26670f2c5ae532f991e32842ce8c9507fa0fec9508c8906ee0fe41f78705265a0ae46428c87185a178c04e86091186232c84687b30532030c171810317ee4cbc146832319154cbe1fc8b5e992b323c65083fd07f64a8464483770436083c1ff83f9265a321464a8c9d05760af46468c87064e0ea45ab8afd08060b8c64589ad051a048a64ac3fd07f64a846448c8f265a32140de8ca10bc64cbc15c81e9185a325404e8a332476031a997c5fd19421d741fd8757191a1ccc193870f07522d72996cca10eba1d8c3ab83ff07f20acc1578c87193a1ccc64683270e1e2d9458282e50ca62de2989c09d018d323e9998c9d265a13e4647859f2222213c429908d118e4cbc15c82af185a321404e85e326254cce15e8c2d0566321404e82bb191a4cb406381cf26654cb61fe83fb254232241078215265a323499a8c9d05660af46428c2d07524cdc64a81f3039e2a6299bc3fb07f21cac5d28b5907ae2e4a99ad32d0f6a23343d5908d265f32341fe83fb254232241fc932f185a0ac46438c850752178c14b933509ee32543898b9b05ca15da99ac3fb07f21c142bb82e517254cbe64683fd07f64a84644932f266713dc64a53318bc6450a997c0b90bfa1d741fd8757041e08541fe8543039e1c4c0f98737152a2a7417e8a8ea65b0abc64282bb193a178c3da88cd265a18142cb8c96a65b321c3218c96a657190c5b0932996060b8c4da532795122a1c1e68a8ea64b1af41cf53238b6a4c860298446a63b16d48a653198d8a2dba98bc6630272132a98ac7570ec21b5a989c3fb07f218240638acd8e0a206e0de83ee86ef0ddc1fe83ff07f22b3440d4a0f991a0ea4642481ba61a32248958c8f26320ddc1fe83f919424c4c6298a0f006a4c5c5a6865f0612206c09587c911be0574342838d26294c5e986832919114c4e65083fb07fa0fe4950931d19120c8c645839da6360e72566d317169a2b349898afaa633325c2cd912b191d0dde1fe83f907360dda516c65f0d09283e1fd83fd025a04c418a8c8886ef4c641fc8c8b141e0dc41bb8a2c941f283c1b98acea63f0ff41fc839aa63b32841fe83f9192e4c6c5b7839d0d86322a98dc7570ec21b4a98cc75707fa1d841fc930d19124c5c650832319161b4c1ce5317a61a32241fe83f9233e314c19093158736322a989c2dd190d4c4601d930f8b560912986c3fb07fa0c5c18a8587002e0912985c3fd07fe4c260318266a34318848d0530787ae23e2982c3f30dce22ba981c3cd02ee1aa417e8369069623e4980c82310814bfe3b9822b05de47a297ec84b120914662708518a5f71df4329466f8ce619ba97cc6a105fa0dbc1a4471b8dce1c6a93fc02722fe49fa97bc68f0d2e451a97ad09705b20a8c12f8592a5e71d4c28b52f18ae6083425052898c864a24232523381c248ca977c7530ebe194a976c4b50ca94bae21d8464a5d30144017808321fa10ba973c1b90e0214f2972c7750d261b5a072c0e301ca009a971c55b25c31dfc8d951c3a386103296fc19f0dce0ed296ec3e722ad4b6e35c8364a5b30fa420b52d78d5205dc1a652d187324b4296ac827106d4b4e41a8900a5a31e0487248ff87a623fa967c17f0a2d4b361bd816d25971a841a652c989d21502963d2c7201a1b1482952c78d821b2c80851b18b9a46c2962c1810a3105160a4814504394b0e0b6816f17094afe11492bea58308c42ad856ca57f0f5c3b6837f08114af61fd81ad04394aee0d683c2a5731d4432b52b78c6a03cc251528fa31219fa934c177251d437e934843291a308ac88d877321e2210420647dd915e23423ebc62101b61f5c3ee90f10f7a235c86f50e384461efc3ef90e2a56b05dc354820710520d2a07fc4d10a2903ee0cf83f3044603fc0e880fb02064ace3f187d1032d03fe3ed87d70fa21e6c07f8196a54f4a9c0d98314883310649558bb6a563168c34c52af80a2095a94ac63525294a9e86792a7062d4ab63c3856ea5570fa488f4419976e10644f1529182aa08840e94419a5521062940c6e50e354686173864a88331e1c20c91a116de2ac41118a5717162e8c0aa82fd0dce067c1da91cfa502074a20ccbdd0f0e46841fc841907262bbc5d18ab105da0fe420c836716de067c8e78a570446055403e81d30fb61f743e887bd2522065a954c3e1223d4a9e339853ca54b05e41ae52a385fa435a94ec17725394a8609f8314a53f060428b529d8ac60fcc35482fd25370d2c94cc82b12094a5e8bf82d8a52b03cc16c5293835a07c2948c20302214a3e354834aa51b00740b3528b83660872944c073022146be8d78110a50f1d443aa853f04261282942c39321ca4a0e3a9875524f14a063ef883891ff067c37388ff03a949fe1509096a4fb091c14882d4a4f722e42c0527784b60b54169875f24ed48a6248848f0b6a48a423b527984b60b6493bc21706c549d626890a6a4e721743d6527183460ed2927c3e1249d46ae07991aaa4df030c936c7b510b149ae3cb88008337054c0cd52698baa499e45c8850a4ab18ac92a52658072458c0135263a2c60252930c2130251497e0dc83c0a1d3024c8745249854a492292ed0730741) (ReplayFast.packedGroup 6 0xc5c2c783ff00420ab432d812d261a31f42fe933d26fe2d5c10c875d0eae334461d8caf05721ccc68993811991346638782c5160933462fe82190eba1d5c1ff934105721ccc6ba8cd11a3232d49c0c2c506621c3c58253418836086411c8c35185e0a342f18bf1121a311a6bac41b0bfa086411c875d0eae1ccc4998cfb195a0a342f18c0b1a36243648685b7231924ce01a83fb07f20cc438790ad16ba2d9447383cb126531f699e8d7526ea4e049c38c7d18964e24686832f04320fec1fe83ff07f20c5c2c79341057232e468f938519b54e2620d821907f60ff418b930d0b1e09bc1469341184235b466d938919714e1e20d937504320acc15e8c2f270e30d4986826f051a2fc46238c312713014448685b7058a213c83b8254a70f0aec614832f056630bc10c83ff07f230e46189385858a4e0e2018afea6ff4dfc2d0859d270330ec15e8d38a6ff0fec1fe93430b3e32546bacc4f057a35d29bec017004203529bdc433216218129bcc65b062d4dde2f1860907a61fea856c65d21594d0e17d9342a6eb0fec1fe92a0a6e70b1420182f085e70b14179534187f60ffc9a053718d861a129b7c5e314654db62948476a6d719042e953698102456c2e953678d9617529b2c5e30bc232dc93d8d50a6c74d8c017802b18754d8e607803317e14d862da85d2a6bf20043d99312a6930b9c1778a2086ef027404f8caf24f6349a10cc21926920dda9aec8630fd54d6e141802f10b221443d488b901060dec8a653598f52020a9abc3fb07fa26d44e582fd137d4d56015934aa6934d24144930aa6a7209c3f153518b16185a402c2e723422014484534f80a6020a9a6c6c316dd4d2e0818080a693325c23253478b1e1a629a2c3fd07f20e729a1c3fb07fa34f464a8ceaa68302a41565339813a030a93dc3fb07fe358e2fc80b50559306e32185d2980f49ec2ea42678bc61fb210cc37707fa0ffc603826704321d5c1078c1b18d711842b94c0784320ddc0318c07263e306e1438c0798361d5c1fe876107f21b6c60386cb18d5351e08389e092671f240af421986ee24cc10c4d0385de0b9c5914c73850e4412635ca5712062e2a499c757041e24cc5cec4f50add24ce3ab820f1266139c2b74933992e1d5c1fe876107f22e740c78a47147231ac50a82871a0631cc36d89331a8d31ce64b8b9d031e0fe452383fd147231ac50a85071ac64ce44994c6b84de0dc498f8d02973b31cc2838c6a970b27444cf82e513c108663b08377192e086428b8a51170a064c0ca876106ee325c10c851714a20fec3ab83fd26822f5c369868d062d2e163b08377192e086428b8a510326063c0ca876106ee325c10c851714a20ff45c283fb173a1d5c9a08bd70da613e45b482fd18b94d061fe876106ee325c10c8517170a0fe45d88757041e1dc4966882310823a0c869840917b20f64555507182620ca45fb918520e14cf61fd83fd19292fde2cc832917ed4cee223857d09954ce63ab8761050e1b6a99bc4cb1a13222c4304d039a06141c684532d8b321b048af532ba64a1752994c56501c2081a832c85d0f1932860c7808297ef197c5fb4c9d8f12063c3cf8082992f0ff41ff8c8f8b8a01bc1364c8d80360352645d25703a532262498606990f16d42204c858a664372629c0a30bce11da616c09f018d2fde360868496af0fec1fe831d829619d418e4a878bda185a507c7050c2d0fb61ba837302ba461434243778eae0ff43b083f906ee0fb46438a0f150e30b40158bf7051a322c36d9064950f321c50783ed00060fec1fe82bd05620ae464e8c85191a178c9968c53254232241d4829b211a325c4619334941f1d8c3ab83ff192e2a1c5078b57193a194c321932896af0fb41bb82bd185a0aec0158c8d17ee100c1468c8a941f2a1c1fd87630eae0ff41ff83f915fe2d5c4d782e716c2194c6478a0f25423222543cc9707f61d8c3ab83fd07f232849508c89150e2d5c5078c9d0ca6190c5b04a0f85660aec5074a8786ee086c1078a87057a048c15d828d191a100c6454a8787fa0fec65092a11912325c3b18757193a194c3218b5b150e4ce415882b9141d2a1e1fe8a8716a1328664b83ed06ee1d8c3ab83fd07f2314c647802d193a194c5fb864316a20a345b08a87a676322a1f6c3fb0ec61d5c1fc8a8718a6323c64e83ed191a4cb4643933d192e194c650864316c22d6c06883cb151932866438a8718a60fb4646932d191e32743b1875707fe0fe464b865326550fb6543933705724cf41f68ca0a67f2d841718b02a67b323c99c8c8b190e32743b1875707fa0fe464b86530c862d445b0933b86e628c299ccc2d190e32741bb876304361d5c107828d17ee048c64b86530206190c4da4ca1985a321c6478c9d18a60ddc3b1821b0eae083c6508c8b051a2fdc0918c970ca6040c321898302aa25ba99bca87191e32741fd83f907de06f415782b9190a321c61685e326261ed44668c97266b165c997c6430c0932861fd83fd06420cbc6504c8f8576323c15e8c2d18a60fec107821507f232340f681c9264e4cb61fd83fd2659323e62983fb07fa0aec6468c8f265b0cc41928ca19942322464ac66b062d323e15e8c2d18a60aec64681c9041e08540f683f915120af4629820f042a0ffc6468c8f03da29c43098c8705ca2a32647c1c9057a30b2543c3fb07fa0ffc1fc92a11912))) (q (q (ReplayFast.packedGroup 6 0x52461aa826aa6034b349808408a91f44e499c548d81520b4aa45c5b70ba51ba63748476a913423440b5487842e048aa42d15b0101520e11990e4896f12dc0945481828a1392a3fc7550ebe1b4a899c2812265032612d8362818b032400180c4a8fb00bc040947ba1fa23d26fbcf2304e637daa3cc103267151de07382d2a8eb51d4a3b838106fe298aa3bcb6f071a28c2a3acbc316c20e1c52454738cfa2f72a38c67d07023fd2a37c2d10c6d51b628d8446a8d708241098122a8d30b14a04907927d1519e017805127d2502c0405465845a07b2a31c57b2669518632f81310615517e9d58432a8bb04c4a1250df8b36437a97ad14725e94ad62b192b4a5731d6c95c47d785be1f5a8f4c22b23d142ee2c890baa167167c859544d8d6651329b8c59926e14fe62ce93f8a6d7165c9b550ad866242b29c3c59d270d4e3e2cb938ea74b165c9d248058c4220128eec77323b947b611591eca1130ca4844545b8b3e10b2a2cc59b233146461949190a75316dc9d4543b806610ca851c59f21454e462cb939091a30bbc468521587ca485290cc22b243105f60be943aa70309ec9c045198d66146296fc3d325bd487e112921e9d071de47414431883610c240bc23b102d515e7a982c51e2951561048213024d514e2cd88f4a8a302742f18298a89f1684219544d8b2205fc01384530a2d4a7e35d929ea5b308bc96c54478aae511aa25c6a10695512614f93b2a88f1344a22c1af0a79510e118856ca8831d7c3ad8677142150fe108820b03dd50f62f8848a80d301a410e543b84c20d8aa1cc5b704a94d168cf9344a86f19bc18d543581d20872a19c4250b8a43b2a18c225045608a44b0542f914a2222a16c2fd066d490e1f592428c5b18b42c9542b81ba12a430f8490a55b08dc95654298eaa1d6c39854278eea1b4aa12c65f0611508e2948aaca8430bb4088541f8cd61a62a0dc5ab283550762d5804128370a1c1225419800210ca8c8c1310cbe46445fb5417853e4b72854c3312151505614491bea69b0cbc9a6541385124c42a08d12b08c942a60e687112151503e143912aa81b1e843e2540ba0ee1e7aa04c23b058a205aa03c7a910c9501615c8732a8071b0433f42678476165c133540186320f129ffc26f22554ff62ff85cea7f7499c8a653f98e1a19fa9fbc3a708694fd620d936f216210c292dc2c524b54fce0108166a7e321643da9338a65f178c99753ef827e059a9f6c25f05b14fae93680c6a7cb4f9442853e98b6e014413d8254a6db49b42195241a48204423f5c50717ad1e6603e80c0801f14a420f936d10da1e6444587eb001e13329f3d18108c94f9645c85cea7c70ea43fd53e18cd64f7e09f831aa7bb0a348df53db837a059a8c2d31324da4442222c05d0b761112854c65d230a42a23c8c79110d64e2a3cac79510a94f660998158a6834d0442c53d78e0a1a629eac66b06354f1e17793c68e2f482c38b53d3820625829e8c365073d46168c28686a73b04fc9ce522d81c248b29e7d12502b14f3628f93cb911e21429e4c7af0f454f1e3b9861f045612a49e2d1bb08194f0e3d78790a5a71bbc96992a2a37746ec42353c1a4161c629dfc2c504a94ef646788bca777169c88253b9827e44da6b8c65f026210cc427885910aa04ac3e58d70a1ff10a487f53b78b4e46fa9dac5ed09054ece38081b9078548363b686e524194ec62f093af8b3e4dea9d6c77d0db54eae93385d2a753166c9d3c6cb04f217529d2c28118354e8e02e8254941f18e4507536d813e4db29d0c83507691ec63e387b0a73f3424263539d87ca0c6a9cdc6c10a394e662c58268a72f17e42445395813e030a9c9c09b0f114e462f0938f8c8218129c6d0a706314e2e04f85e108e94e262da805308894e1e19890ad0392239c3e490a8a70b0d3c13553838dee1cca9c0c5b7255d4dfe2da85d4a6e71fc43c65343869e0c629a0c7cb02b94b1635d92c4a65311640328468a61b0a940da83bca4b7095417a8d7590221fca6b8c8cf061622b41e986869a33487c687c79b10813346112925a99770cfc6864cb58272198c2664c7da65222ca478c00d0615212e42588f098cb4534627c8bf185f215c216424f843208e43ae875707fa0ffc33c870f0e662c1485e824f16a930a646788c8984b0c2c41ec12b10792d5e3b8840c928f1d5c1fe876107f21b4c1cf493387f60ff41fc8b4b169a0f2c542490d8f3a21623e1c7890f850fb61389372862b4dfc10c823907f60ff41ff9375267a31f418a8317261a008432d858f055a0fb49a18c81189e32ec20d82b90bc6348466f82c50d02343c1468c25121a35c2340c3ff07f20cac9c143ed87f60ff418a83170b1e0ffc01082ad0cb604b463e933d26ea4dfc10c8cd118521a0415c8c3b185e30c416283ec8d034dd499e8c7d07fa0fec18b858f07fe0c5401082ad19a230a432d812d0bfa4dfc5ab875d0eae1ccc3408caf196a24cc6564681865e08642f186810e1e344c1f682c5198d0fb601a832f07fa0ffc1fc8afb07da2bfa340c21904720ff41ff83f9160a2d945aa8947049e0dd43f688df0d0130a62fe82190eba1d5c1ff8c2918ae0ae43998c6518b20cb468c4cd187f60ff418a83170b1e0ffc01082ad18fa17f499e937504321d743b1875719a230a462b82b90e66319462c8c790ca61c3c1628643168d33461fd83fd062a) (ReplayFast.packedGroup 6 0xbf49568543239d2cb65968aff07a22c5aad5ca4705c6288aa6dd4db13b150163ad8755057a5012ad4c3d1172d563e2f4958b8c2a164a49ed58f05de562a48fc93d123d5696ad28bb6ab4f2a941718a80ab4b0b8c59b55a396920b8c5e355a194360b9c5184b1385ce2c4aacfc38712c5567617782e314fe0f540aa82b91d1d566e9be90c4aa530bbc171877114fe05540e8819903422d0c2a795290a7956661728974ab2f146c5a25595ab2a565c4eb838712d5565e1bf838112e156565b789af071a2592ac7d58f16fd564e551959185ce29daa5ecbc505ce2cb24dcc05d297926664dc8999137d563e1738b08a2430fac890495392a60f5c1ec897692a7261c1ea89b6927b254c171893c8ae308242b8558d8ee21dbc4ea558b85c62c424ccc2e513315626ac48996a67f4cfc17782e715fd56264da82e5135d43663ad875521b1561659a82e31769536e4d482e513f54d2633e94daa0ab0b8c581877106ce146c0aa839f164a074493a81a116852d1659289a1968a268259fc2e513a12c9659282e705c62efa592cb2505de2cfa5a2c9d305ca27b2595d34916562f0c1718b44965741545955349ab0a27e2513ca3b05ce2872512ca63144e0b9c4b84963944a4d244b582e512c5561e4ea89b52a32260a512ca4912de0b8c5125585a0aa275aa7cc75f29f218b2ac1c14109f5560687b93e109f932360098c8caaff4df418d557d839e261aabdc669225155e63088654aaef0bf48e75575879e2e62a6dc1550dce536aab9c5a30c2d55c615280b6aadf1dcc204556d851a0a241b154e5a7aa5392ab5d0a7073d55a63b88408aacf05b41a355658eaa46daab1c5bd08b1409681286432045556e1728b369bd337a432386431bd537a66f486451be95566aad95392ab154f6a9e8b61172e0f3c551556182661e329ced39d2771557e0a58514aabb0f6c5e3555b951a2d841ec8b78aab32f141ed8aa2aaaf08b40688122a90f082ca4355458b065512aa9c01b0026098483980709d275544a9c95531d260cc4aaac3251fa9554e5e28aa307a62e5aaa8cff51d1e0ca47e7554f94aa0b9451150bb82fa42ea967d4f7259d2a761e483d507ae2a72a88c20b2a2155361cf954b850e0d92aa4c2bd0249075e1ea951924ae075aaa3c2c107820ab2aa2c5850c6d51c61eb947083a308941ea951924ae0742aa1c3d507ae2afa92cc22507aa4964a8c554194e20f64582553f87aa0f2453a553daa7a2a341e58b5aaa7b0f541e48a9aaa7354e4172953b87aa0f5c541553987aa0f5c55e5537878a0fbaa97c5f1090d541ea979506aa6b19ac8945533814e029410e553185fa49a2a97c5bf051d49861049260aa5b13f428186690d3154ae214842309f554a6268851b167d543e105950eaa4f41b438d5525962a1f8458755238342081a25bc0e9012612da3f0c6e50a8a06843f055218eaa434aa8fc5451765135e2a784d725cd54762ac92aca88b155ca225329a652118aa8dc8791091546611283d50811536e0b6942d05fa536c40e55178b1a163c31b5515841645023f0c1d30fc2454aa89c56502da03ea41ec4d3041614521efc83d07bd544610b8128aa1f085c09355038eb61d7c187950306c954361e780faaa17134c28a55098412105aa83c26d051d541628884ed08c9540e10883c4aa03112c28854ff86ca53f687b90a691ef4c1437383d311ee1c628e7d2df07a6067c8e754f9889653d2316c6310c593a560c094f925893a4e74a86431d2553ee11b92d0a88b135ca2250e9897a43a2a7cc67506c953de21484250a214a160c08365214e10a433a85928c9f082c32748e987264a1412d88e8a9eb134c28854f38b2653c626990a6a9df03d410e54ed91ee454aa75c37f16dd53a637281a10e321f840e954e78dce0eca95fc827069543863b492bf07ae19f487054b5887652d2a72d0f70a014f0e9e180c6a9c7194488054e189761952969c56125a5537e35092d2a9b7208ca6d54dd8042007407a54db90660d1c16283b2a9b306041b252d387ea4b4aa6bc3950da952764df89cb02da5272a6ac86327454a661fa86a925324b5aa69c2090a7953462ac8502a99f05b4a25478d8f421e32a66c5510a7d532e413834ca99352149b054c7a13a060aa62c147043943868708842a8af515c3228f21058a3d72a61c7130e1e402aa60c25b073d52fe38388aea97b16ec224504f8266413aa5dc4b3220152e60c08362a96f19f481953a38b764e8aa5ac879092152ce1058572a963502c9f454af844a0f6447c54ad9136210aa54cde1031e3a9a3edc155032d1c7633e876b0fb61f7c47588fd22a61c743a294a8a957150c95654a98c861b32a53c67d02aa3aa2a52d18121f20b4aa51d4a3294a25941b78966a94b0dec1c389aaa94727045b7836d12e1418e8318b6f16a20dec5185063a0c60e1c1b78a3aa0c72e3c1b68a62a00329241c38bc29bab418c80086431ffd3676035826a9aeb35d46ea82751b3935d614082731de50bdea1c8d7505ed2bd62a792ac942f285c57b851b15e952860dc83c4a93f01bc134549180d65242a4dc05128f95236075948c8fdf16dc9f487ef0ba54c063b882292601106620c8bee9d6b526c75a549d85fa512aa4dc6470c8a3afa75aceb50c863acaa4cc7550ebe1b6aa4bc45f0a2d5256350816d2291524e031806106c9218e3fa8863218d)) (q (ReplayFast.packedGroup 6 0x260449c85930a3620f459844d78402137419b84d71771245ea70820089af189c312875f05c6250428d8b41130225e219bc4dd0402189c31295650ebe24844cc8337122e164c28d883d13a50cde48f9595066e0fbc26b84290032108c012859102ce245634c850089af088431386250ebe26842c981550a361f8441e84d713d50cde19b8019004a164448a81670d32529a19bc75f0c4a189c314891b0aca088447c8841108a20842c98337134e19f40aa833a934f1da430c875f135a20f4982869f13650cde31386250b26088447c884510421d6c3af89a10cfa055428d83370fc220f417d925f13d5268631386250b261d7c41e851b1365246e48d851b0b2620f44f349998402260630894e09243559426e82010c4e18943af89210a3627c412089798b2620f641e9140923f254c489c9d907b626ba26ed5a52aca5654ab282010c5225e44d380e11226275c1ec876d0aca247c11087550ebe102442487df1302129cabc8a1116de05544cc89ef0ae615ac2a181d30416068428a84dd13e926661f8822102de081c0d0856b0a9e27d24c0d5651226275c1ec82210eda10244248879108a1f44100862912f2269c07086190ebe124421d8b6f130227bca8a85169303055421d822102de065c03984bb08cd25e64f48b3b05c62ef2489d5a313f91c76ab2896c8833017412b420587ae56a2100c75521a60804102839323450816ab289631656081410084190a362c94ab289631656244ca9483e70e391066ab28963040a2cac100933f1a062d1caac8bb5044e0b8c53f81550a361f84592927516850816ab28201040a10644b18b2b2b2e1c760c0875f214e43dcaa690ae8833258c1f3959d16550816ab2896320aa2cac10094db2b122cfc4c1955902aa1f8428d89f324ea2682100d5650c3226641e38b2707c20fac4bc84190402568451383f50d420dbc38e8a0b148a299417e86e70ed2081238ec2e713fe287c51482fd0dce4b7c95688330a8653b2100c2011712089c1738a7315f6055457a9524840318641fa837b0d421c745b68981157a2a6c3b482fd0dce533c4128827106a22c410083b49303089c0aa897b17561f8457a8ba692f705540b6837b12f51c7635086190ede0b9c38e8a7114ea2bd49698a7c8e3b0b9c1bd8227130226ac0aa87e1255a150c38e81d3033e153c58d49ab85ce2c024c0c16d06f62c14590815512f70bf40cf950d299e1d249d088248833289420c8b13171d10665b7840112f60b9c11b841892f705b41b68b1f15022d2417e815525be543441b874d257d25e630c94a3138225e44b7896712c225944b489730ede0fd435082fd0dce081696f8837106a209c4808205289525e64e0897b12f226ac4e1822102aa1f8457a89bc92f72704a51897b136a260c4d289cb269227ea4bdc61913821a84a51876f255a26dc4e6897712f6153c9698980939b150c11089b102aa1c743f081d3033e153c4e449b78d4226dc4e7854f25a627da4e0ca2516de27044c289cd13fa2f0611081552b592c9eab28b2b12c6459c593851b2a0e2c92593d167267e55944b18227165626641e3851b164a52742a18b27168e1da433e854f2a4e564c5e0815529d1549e1718b34964f089c17782e72b2652f42a781550fc22c9a8b3d56512c62cac4cc83c722ce146c4d095078ab252763aa875f0ad615bc105851708a6117ca835167927a0decac6958929b619f459f9587130621140aa882106753a4ea9392109333559488f8b2b12c60e7c8b38e930a362c943aa89989d273a4cab2911f1656258c49e839f22ce4cfca4e837b0ebe2d1caac867d1c523fd408181071ba23fb428d8b2508be53d4894549d85de0b9ca4e55c1841615baa4ed11f1645459eab2911f127a05b4595837b07ea1d6cac4958d20aa5704ac389d513062694422884107aa209c9808cfd299e5274163879b05f606641e049998ab23a0c8b3856b041612cc4cc55c1aaca447c59f55bf8ab21cd24ccd1710c6d24f649e8998954f0f3c1e88aa6ab7b19448e84b9987ae0f445cc55bb87b61f82adcc61329c1075e0aa81d6ab6f2a0c53895b3a1c2150c2b5551faa3e2ee2ac7c4bb0ad53a4e749958f057a1952ac7c4bb1d25541e1cf9506967f2cfc4cf4e93aa423a4aa94c75b0eaa156439b87350d1e146cac7952916493a4e749875b0eaa0af415c95af8ab21cdaacec9130eb61d542ac87370e6a1a3c28d958f134254a62de929ea0ab08a4110897c9d2756ccab289632b5e3a4c99f838726fa4314a948d0320aa56745da50558172258c99f8d03168e5564113851b164a4154ac9815524ea1f845e0505585c6415453f4b47a97a0b8c5a35529aaca258cad7933f070e02e43ad839f2a5252f4ac982b902aa0f6c7474e939d2656ce15c911ea01f08840aa95769d275594ad789632b2a566c28d89a129b6562433e95b71d26429c94f90af0b7a112c33a86372a8a1a642f49011201e56cc74b4e93aaca4df4ad789632b2a566c28d89a12b12244c3ad82bd057208fc12082b101aa53e4053951707860c648948e92ab6f5594ad789630a3626843ad875f073e429c94f81810b7a112c31b85f3057208fcaa680d521ee56d605383c2ab6705543218982ab6317a430b55af965654745958401144a56bc88f8237078e10641738b36ab5f2dbc4c289fd044205548d1911f07260f844e089cd2b5b) (q (ReplayFast.packedGroup 6 0x168469f55a781661222ad2c04301560352ad1c5cf0af61812ad0c04104892f9e2b2856317ce56763bf856a895b321c25684aaab1b17ac2f68538a85f220c68845e79a22221c44784aa88f315942b080a30bce11e29cdc00d017d469e1979370997b11c465e85469a9b1dfca5c487f8aa6510a22bc5ad08ad12ae2b1939a88af353469b8d4d08ae15942b186c10a3a224443f84ab0c8e332a6b9c8550859353622b8d4d0b2a158c360842d27961472239c5650ac211ca6a6c5951a9a1594216885110fa12ac3228cd69acf01942314d4d8b4e35ba69fc433234e344632e85610ac6131a651c5610ac619742a3942f098d151e2b08546990702ac0134c518152009a613c5610ac6197461391108a8f1c342a34c27a34e131a589c563031e147c6aa8883910a223243dcd091aa9115e6b984571626309a256c89310c1115e2b284ad10f6344422b8c83031a220c3d48ce1021209f404240a5814a02ac250487b9a7e309c6b98d6710f6328c3c58c871a9a31442b2856315ce112c57444718aca15842f08470ab17063c28f4ca384de562c1438ca2ab17220c3d48457190634fc6139589805a014465044adab1212b269fcd731627359c43d878b162634fc643845d1a99321e2b28563190d359e6b38d729aef224c28f4473813e11ca6aac5610ac604cc2644cbd90b6228a22bcd73162634fc22b8d55197a21ec6b3c5650956191c6704cbd8aca15842b1885b110a11c4239857f001a133c2778d6688af2c4c69f84f508ad283e0a0802688af115c6bb8cbd162634fc2778a0f25ce15842538bdb1ad71e0c2b54a0f88ae2c4c69f84ef1aee35ac4438a0e9ad7159443e84ab197b19046b9488980a6110a22bcd6b162634fc21185610ac616942f684ef1ace2224263865b0b26115c9738a0e88af15842b1848317a6115c35b8510941f32f46b348898aca1584443888910fa22942558a0f0a8d32f62b085630992131c65a812d0cb60c6c67c4c5185023382589d58b18a233842b282b1057a32f46bb85e30c8a167c3028b130955562e670810700661594256888310fa1ed442891111aee0acc99c8cbcab13042467055878cc60c22abcc6cb0bb155963bd8414aab30ea4162914a88ef178423b554d805602029adc5b700a2213c9ad9539a0ee4abaa94c70f0b3a180a8e9d1bf0b06474aa93c3fd0d621d92a92c69b0ebe0d34a86c24705b147ce30691f2a72f02d49cb46718cde0c5a077c0ef04d519b6338866d0ec9195e25d8656aa1703ac84b5507901e1eb2a7ac221044625b2a76c6670cca1d9286ed0dd0dfe17e41e151a982c605948bf40e181c246a2a71c6ad0d56164aa6dc62b299f184c97d54cd8c1e562a325c61f0952192aa64c2b324ed528e11594a2a97b15642b554b98d5e1b4a893c44b224e085c25154a7845601f417494a3a3860442a4fc2ef130d52763c09482a8df1a4ca1354678eea1cc2a22c68b284d138e3578516810f138c2a04085810e000404253f18efe2b86259856a93132624564899105c62b829d0c5c10ec92b16146912a801f1974007498da67e56224c4c98d05de0b944c4498d958a0b9c4c653878efe15ba9a4c02722fe018c16c532d8456102a97fd1c3021d4b4e2e693c6a57f12a497f52898bea120a0fec8451082209c41981fd0695157e2af8738a4eb53f4857525f8ea21d6436951f9a0b63e328e3c75b0ea2194a8ddc77f0ae505863be865682b70584002815aa317014c3218597050253228b3c27f04ea3bba856c1cb039e39da82ac5a50c2d272e21289ca9e2300b42194e958b3a42b2716c031270d16fe2f985be9ba7089c82a4bbd8d66542a5d6c6f529990dee1bd94ce97571aec74a4ba78d6653d25a3c62323f12d0e017944e967f1dfc8db4b3b8df25112593c6bb29712c962e2949e8a3305ec28c424f8b3a093a590c64125112c7e01a93b0944f0bac1728ac6939716f42c9438f93960e3c5138bb6871f0e2c1c78a46963742c42164b1390fa231254dd3f108652a0608e846294531b143658fca944f0e2452b4a258be2120a50fc6c113d527de16e8b3493eb084429e49f38a8e27be452885293d7168401a918b0d1112fe25f812493d3089446e49e7897a049246ec8dd130d16fe2df946e93a736dc7c0827b1da1273e50a8adf06e62b6231bd4511e6d12662de84990c6d26168e288dd91ba26124e6c2c51379272e50a8aef071a2b7a4e1c18f265927062df8268937b09eca3349b78c82371a4d9c65d0d0d26661e58998935b014c0288f10934f00d489d49a18ee646ec8e34999833e33424c3c773081926163b9864a930323748e24979829614024a0c29f035a0f941e149218dca06842a2852c923f10a400c8423004a059c27e491b828219da48bc3c9175920ee2d1941e892b17c424a848290571554a9c83db2b251f861f986a106de0bf4482882b10761c76a2581fd83fa0ed22aacb4705de52f219bc5550e6108063aa8337040256f448b465187a22e4a19bc2012b720cda26ec2e314e10cde100833709ba12ec88095aa89bb1c7419bc201066e538c48b43378402559419b84dd2b4e245c2fe8651153e1d5417195b689bb1d544be8985130e25dca7085fd0ca256ca26bc38716bd0cde10089170ca20cdc26e84d704421d545af815507b61f842b5854f176520f671681031ba50cde26e83370402189c312875f05c6) (ReplayFast.packedGroup 6 0x1212a91cd7710c1125e057849709094a26a03934e8a6b14d494454c78a4e4e5a18ec2c50639509602985072b5213229c4c48d271111de06e822507e21594a4f93c71092548c23b507f837e042a23bc84711ae212443c87bf05de1dcc115864b0c3e03742cb848f021e178405d860920fe11da9a9c16d26a60dea849d09322354dce1b982e511b941f6304907d0ff527660cf83d303a926564ec899505de2b924ecc2eb05da27629b6c98314fe08dc1719592a64f0b14a284a97a64e2a745538a96a6970b149f4534580a2040ca3e4251825608e432f81310fda1e241289424a57f0fac20b4fcf85fa3f3a8d7c5870c2d34e617784a913092f5e1178bd6941f060435d90af06ca096c1d241f99e523d8c1d48f72822700e4507410d821a07e4089471587ea05b43f3467b8cf6180438a4cd18eda06842a28cd09a6b037495f4d2f84560bbc06e91af285534ae35a83a506c5349e3a283b48f0b1e1420a4d2385220ec2689c3eb2ac933fe3c092d886df0f441b74ceb872a1ac436d4cc9929e009a493c927004d32be65794eb14ad32be1c0838d145d319e09c95869877291c5be836d16bd303ea63821c944f49b406049f793ee2b7c59182e1176927de51389f715d92c462cf859b0b42414a583d36d01892b0e853906e94eb4a7c5928b2694230ff40bc94c50d620d821bbca110ca50c769b98254849f0c7418a8ceb1992093cadb8a751a720fec3b1875707fa0ffc69a86530c862c7458882fd16050c7666482191a5e093c6578a751a723324adb945110021e9c05c8219063a303c9b1805126950c761278caf14ea34e466495b728a21ff43f882192746348c4078d350c8634ac17a424f94ea34e466483fb07fe358c693841f0bc20ac461d8cff06ee040c60782af1a260c74675824f160d0dde1bb82af1a250ddeade8cff056230ec53a8d3904320ff41ff831d19d62c1c1bb8ac3268a570a1bbc2b119fe29d41e38d3918760c746758b0707fe0fec6b18d2706ee178420f8c670186093c9b14c67ab7a33fc66487ab0f5a41dc40795c72b720bc2583c3c71876083c10a83ff18ce07b41928b06ab7b332410c8d2f84ea34d267fc3ff07f6358c6938a751a720ac461d83770bc2107c6648cff0206303c1578d13063a33ac69788cb0f6634f41278c669a7b00c40e480c69a5f29d469c83ff07f6358c69385e119924cd469a4cff87fe0fec6b18d2714ea34e41588c3b0bc20abc689831d19d633fc9b195bd272a34f43da88cd22190c761fd83fd063a4cf49ba8d2f1a7a38b46334cffab920abc68983ff07f6358c6938a751a72178420f95cb049f33fc69e83270cbe093a67fca751a7233243b1875707f2467c1468d350ca633fc3218403063e2d82ae5cd1307fe0fec6b18d2714ea34e41588c3b06ee178420f8cc9043208e4107821507fa0fe463381ed006204c40e493950f561ed43c488cd049a18141728a90ab9329d469c85971a6956f61ff83fb1ac6349c1588c3b06ee107c10c8239181e4d8c02893950f561e2409c81311a5e13c46334a75ab7a0f1c664820f042a0ffc15982bd195e56dc61d8a7519d64cf49ba8d3d18ce07b41988b07839229c253acc3b078e08641fd820f042a0ff41ff83a92ab22c1c3fe833f0fe233fcae3934518ce07b40e48a74ab8f08641468c0f27d234d2ae2c33f1699570e19f8cfe9a57041c22f8d2aab7b0aec68955b9880633faadbc219058a32baad9c5e30c1142b68568dfb039a385a9b8c42d23124dc2ad6c5b7067e09e42ea88b720ee04ac12b800b061148be936842ea3eb08ec04e878897d30db449e4be78f6205725f2c10323152eee15e865294b749bc47a487f8a0e4c8a40ec1330cba13323a4c5a5150d1c760d9814c86df0dbc17e86e70cfa1c7440e83348e3b208c419871c8e8306bc118855303e11c5e35785108aa31a54346859288af15b410484ed245d07ee8fa84a708ae1544104854f245e13440fd4551894e153c2b64457894e1d042b2887f155107ee253855122021d0422b86790e9215940fd87430ac62eec5f48a5b07b2153c2b58be70f060e3438b8be48aa31de42a8856aa45f14f43a8856a836f06dcad64c83806e320a8eac7810db52f5e1f4922e909727bc2a4474d8f1611023a0c84b0e821e1c3bc87830ac647545eb8bd517622f642a784570cf21d240fd87430ac6129ca218a5115560e341ec87178e9a1c5cab44bd7a3aa1d043bf856317ad54ae1198412909747545e9474d88ae19e43a681fb0e861904322884aa3ab47543a0520b846a15b28fbd20b081511ee37e859308f614fa3a0d1f70e82153c5e94741894e15cc105820d0e81075e1bf81d69097103442586cc88af47d425395b3094e47d422b92878ea6153c07f820b0ad9475625391278eaa1d4c89344578aca158c5e495b723ea115c253854f2a5615ac2b692870412083423d90db23aa128aadbd1f5094e1d54ad9c54f0ad556b60d98026a7e700549f955018a26144410b875f094547d65e985650ac22f2cad691f52a0156b68fa84a70ea615cc1058513089656ae2b295aaa4af495c20451f5a3ea2f4e2b0856317a552f63bc94bca3eb159425391f5089656ae2b08bcaa3eb47d42b684e708c547d62b285610416083428b875f09462f2a0dcc1b923e915c63bc85510ae22eb237ec6f90dfa164aaadd55b17b956a668484429a7f))))) (q (q (q (ReplayFast.packedGroup 6 0x117403284251e1200ec0138b770bb222ec46393911e0e02d47638be98bc64e3a5bbc6cb0d823bbc7878b73851a4c4243ec03700ca1094641802701523d12257c87d15d911fe03284250076009c245845f08fe1094032803b004e19541d184af015a02a43fb887d051a37545bb899f14460bbc0c88b7316452dde6ea803b05ce0b944b689d103222dce1578eb5229e059a43ecac705ce263a3fbc093024e08cc4fb44af88be11fc21280650076009ca2b84af01ca47c4298c235024d12be01d80950caa0a346ea84af2202258a257c65503223ad489b80cd05820fa44c6837f1645122e8bf82a105a511fe22f865507462bb422e845f07461094032803b004e122c2578655051a11fc05480cd291a43145b68aaf14aa2cd40aa8e61058a39b223fc425004e025c23f8ff91ffe38c40838431006649ba23fc6550a6211fc51887f716de418c28d8b2716e51fde21280270fee526493f933e88ff19541208425004e21f43fb847f164e526493f8b0797d2258a23fd13508fe238e3bf86da88ff10943af85c129c61164154847f0bf521f6880900106fe0e0452b47f78482109496887810412083420a86db055e170435794e3016e11fc22c453192de26d41b6838706fe26fc4fc89d50d624752257c0970caa40f482484af051a40342988e53020e48ba298cf21057202a4066948d218a40bc7ae8ebf058a0cac58144af9e4226440838e5301525234ad48f5c8917024c22f865515da0e8e22f95e304de46fc2ca85ab0a62122c13f8275095e3c5c78c8ef10c860e8c3608e5f006a10cc42888531172231cad144af891609d413f853104de46fc2d585952bc6191c2578ef51e4a0e8c3608e63006a10cc42c885510a21ed446788b90b9e15f434283311e060ae41578e092b6e3b2a257c48b0c8e09d413f853104de46fc2d58595085a214442988b9118e4cd485b85770af6173c3fb82b1055e382c2578033160e1c3c8ba83a31ded1fde3608ecc895f09d43608f04891714c413791bf0b561654af1845f09163c8c7908f150c8a10b442988c7216e15dc764870f055e3c02245c45f0916356c1388fff04de46fc2d5904b2bc6412429885870b2a160c01d8065012a12bc75980350866213c42a8853211a233c46387f720461c3c74a833113d6411c34386bd0afe197c1d295291fc2490c88982e102960c6c90b8b048fef0ae41578e49264e3d4a257c42511c5122e138853104de46fc2ca803b08be0194212848b16ee1914216884f10a2214c442887d118e18142bf9365012a12bc0a09150895f46fc2c1803b08be0194212809501ee4544257812d027a04ec09f848d0fee1164943900296ef09bc8df85830076578c22f8065084a38bc6b6809511c745440a0813d027604fc3fbd5e507420e94a6c8233286a1162245c26f237e165429895e300ca00ec2c185850b56122c75f8035086621643da905311c640bc19887f71ca60ac47ae82c523362c02471c2b9055e394cadb8f5c89171094322842d109e21644288853110a1ed443e88c7216e15dc302857f0bc2238c5bb82b9055e383c7a781070066030c257800d012e123401384590916141426f84cb1ead2dde2128f41203e0ac405a8e3b004e041c09684af091a1164245850509be132c81448e38e1e3b047af82b11caa1fde08381c9018914c613791bf08ba117caf186550fee14c413882751ff240e481e864507463aac471901706622db2471d03d20720ae41578e431e92041c018948f264d14c622e826f237e1fdc2d585870b2a00ec22f95e30caa01942128f091e163c3432286c122ce0e8c72e8531004e2ddc18d8ee717ee238447188b9118e173c2bd938e96ef025c1d382a51d8e178c14d908d11864e3a298ce5d04fe1914280812d0982052c7738bf72322197c19488df11c604ac46384d509b20c2c9c88b7316ee4b5c0d386ef0a62226c41243a38076117c0328425012a454409d813f07455796ae38459286a08cc1cd86b106c9454689b80e522a11fde2d587f704ea3c3aaf1c26f276d558e21282d523560b4ca79875f2ac657648bf43a3a2022cfc8db83a30ea60d92aedc5330a0156de08393389c171b0413a8e0aa9e7163cadb4b29884a1144a7948fb91f6576c59455e185da2ed2aefc2e905ba267aaeec20d05b1576e16f82dd13a92ca64d282e916515766212845102f614542708592a50f1414265511580663ff62cd85b728bd38be80682751de92c7e88092c1297a2abc52a8bb517be088428d877117aa2c7c2a185450ad64a1c5ed4b1fa97a2f7c8808bb5295e210c4728849107e1f7c1ec8e2f0a9e2f6c0d09281222a2c7c0e94e2f8ada38bc7fe82351a8d575e3158200a8c7214442988b9118e518c2e94b078b36041c58348f1875223c414d522f806648bc06155d5964a41bc8d590af2301465e01a9196aba73edc3608fba8c5318a4ab155d18efe573e35786daab9b1dd439995cb8eb2509aae4c0e705b1571e3578514ab871544a5c55ad8cbe0c8cad65195a32a056aa6cc6bb29b14fee9fd9452a6bf4d7c99855bd854e56e637f83c4ab6f0a8c85052d587a20bf495192d524d14e9e2db93a695872b0c8c0539fa73e4c8a17ac7fd101e0bd2179c2750c8616dc2cb9327058a1ff43f888b9101e094c2e8837505e556a61628ac8a7331224ac3939897cb00ac5f2559385865142ac3d3972356) (ReplayFast.packedGroup 6 0x253c71d92ab0b1124561168591a5b21e041d045899c1e164401285890846006421491a30732059c2ac89149c87089c03e94208f831dbc06e84a90c3e0bb42e687c09c8305b41fa91db252138fe3af82d492934b144a44e3ba55a253a717c5910b12108c214869909f538ae3a884169c1f162400c824491db1dec1f1950922c121d68e6887511d9383631a8425084e03cc2524e0b8422082c0f84dd58d5e53da675c2090add31463c1958e989f03cc82b4bed872a10525e2c3950d620d8410590e69753160c2c68376952f0f6454b4a9d952e2a749994b9b87a63a4a5c7d5df16460b7c4e84b5196a2263a5bfc1b52ae12d8611a91ba8bd317a42f5876496a32b7c1718ac6963f54cca774adb959e262c1718ac09593577420b4aa78b064d4253fc45114831aec9424127a76e049a4fcca4113f227841748aec948327e417582ef131d12be5208b61095e26d2520ca41135e0bb45674a4185d60bbc4c549fb93f60ba45e24a3ba28e164c2f79096943317a42f791c0942f426456149f993a2578456f49a58b0a4d1a4b7c98305c629fa322d4d90296429a23fc77f23a10e8e4d28c5106e60db45b0435982f6571a056c0ad015e17ea119c68b0d22164a116c3e9229d05263c08cea824f049c4b78093045a117c32a91bf0b561b640a483a308fe285c0bd91b709aa1d4c28a41498126117c59280e70292575415885308293024c22f8b2501ce41bc1ac8148824f25bc049822d08be37544fc86d90c8a2dbc0938a3b07060dfc571412796de024c01d845f084a54ac119948305721d4c093911901c62c948fd83a315b60db450c4a3b94960bac50c49f992de024c988496f845a00ec22f865500ca1094553828908fe2dfc4b78dd513f228ac36c85ab1476313c49e94f329c6238a51dc03b045a117c4b78dd516fe2a9c032828908fe27e451586d90b56195421289632ac653cc157829f29c6137c36d84030eea2d7c52683d1148127e66ea80210caa10945938b5123f604fc2e08eb508b2064494a896292df2dfc553828908fe0084116803b08be19540328425173625bc59391fb0b82116494a89ed9656565c4b1496f954e117c32a8b9b20c62dfc144847f045a00ec22e8065084a25bc2288d5b0ea61d7c35989ed05aa090490d49ed97362dfc553828908fe0084137822d0076117c32a845d1656474406a8b1f159125be831824113da258c4b78a3b14c527b683189ed165627e45e18b6f171e2fb4ab18227053e2ea4a5e930317dd27b628d8b4513da28eeab182b1163e28ea6adc17b09aa14525cdcb7f154e0a2423f8021045a00ec22f845d00ca2e6c6a3c17b09aa571a628ca3106d22922627c36d06e62d7a5cdc6d90b56195421291bb0efe15ac10682310db61d7c2e086b129c60b6422c893d12c626349b684a106da05542fc80d5297a13dc16083ef074e3a425bfc45f22012a9e01d8b7e8c8b375436592c70d8a191482544af85d22b4a116c06500760a3404a84af051a117c11680e70b8a52440a4c1490a611c0e5af8aa7152e0f6c5cd414980ca039c1ff803b084a046ca99821d004e052456182b12355137e82d9024895f08b40738b73051a51dc16c82af0ebe1d543699113074908b6146822d237d104626a8500845b0a3401d8065012a0a341168b3f074908b611983f900ca0a34592847f00420e8c5b9803b08be1094627822d0ea61e04208925d07420b041b28115298908b692182330b06195420b82b907c208b425784590d5e1aec1d0422d8e06049c116823307de0b02257c3f90042005c32a84250da6497426f8703024e12ba381c0e9095d137e2c185870b0a1164aa285150eca137c3814c4f851a46fc2c2858308fe008422f806505620abc627950f28aa444c88c8233024e03a43a9875108b2557caa34c4f88fe005c5bfc06501292dde3bd938296a3008400b91ee95932bb45b68bdd012629544f080d5070e28ee7fb81071c5526965a88a3b06fe2dfa43ed58513c1122e2e086af08b111fe43e848b08fe190c2cd83a328c610b2440c59b085921f621280650076009c23f848b0b360e8c22f887d1e2e16dc4d28b770baa22dc45f908d10ae22045644b778d961b046ea8b732099269623f845f10fa3c5c2db848b0b360e8c2e988bf10ae2694564c59b2876392a4d2c47f0746117c43e8f170b6e122c2cd85d3116e423421280650076009c440cc830152410ca048f5490fb11fc245859b0746191c43e8881189e1762440c6cb0d823bd45b98f2490fb11fc323848b074612c62cd85b7189e174a245c47f08be19541d1845d096240ec323848b1e9621f4722810715da024c4f0448b88ba12c478682c508fe117c81d86470caa0e8c03284250076009c4408e45020e122c56480931349220621280650076009c22e8f0d0b6e117c32a8c83291a40dc564828d1ff61b2c2eb9489116d21f60328425006e31423fbc2c50bc650e40048298896311fc1d186430b2e2ddc2db85d31176231c45b908d08be195422e8065084a00ec0138097091612c464180a921161fdc9c88d5b10f91fde81a94091e8d12c632185970b6e174c45d88c7116e42342588e41264e3d1c05a90b9206912c632185970b6e174c45d88c7272212c405a80ad1c7e1fdc6a344b18c86165c2db85d31176231c45f888109624e3a6adc2c5053112c62f18e0d020e12c25bbc59708be)) (q (ReplayFast.packedGroup 6 0x196299fc17f02ca50fa99dc6b129ad495e112837f0fb5121e24384850bea14f285dc21d2176196256bc2250796495c56b53338cda5202995c1d90cb14c0e006800501854c062cc8685277a175297bc12f037e057a3f5c6c10fd54bd62dd87eca34f198c18551878b42461a84dc65f067e517484d91a6a5e31ea451d52c782660c7620f823901460c7295fc65d04cd4ad6a03922ea533190ca9e5297a52e091287ecf1121fa28ea17ac2c50c860bd2946c01325194a5e0098268a52300e49f752878f9621c28c3c329230d4a1603e80c4a4ff06445c04d098a0e48bc6849316a4df00e40b352658afe42ca92ec1cb232d49260419247a81a05628cac035232910be01a815f224a10ba917c507218d488e343857f221932be855803526811bd637a9452930b0b944c244d7995e2edc26b8a46a4430a2cae4521b85ca54fa90bc7f523f71e9c51d51eb80a647aa8f9c6ad0d561d7c84892faa3e341248a8513d802a44f28f7c03724c547ae283818f0266147c446878b110a4cea478c65f0b3a1c3c2f1868711be423409588f08d671acc0bd8512a3b71b04216908590aa214446788b92109475686781b8a3a71eac98951d1a0ee22e49c0833d265546ee3728545080d3d160d08f44a353155c24451a589e611a28bfc54522fd01b63bf92f080d301b40344c7d870208ac1778c7ca33742ec0f740f181e2009a8c8c0d3019a05fa8bfc1a1234a52b4a5746b38a224a7c3598318a2eb0004005815c85eb0bd4a2844cd826613328b3c75f0eaa1b528b0c54f0ade082c07f4ca18222043c029802b013e020c9e480c690c7218c20c45d98c8e042404287a91182175e2ec85750bad28ee0168ca08b7b16f49d04019803228ea119c0190465456600c94cc975300645d4515180324a5a8a3c01929e5451600c95c282270064089455180321542641c019190511ee00c847a8dfb006437e437780320dda0dbc019036d446600c9348a1db00648d450bb8032491a856c01929c5428600c91faa12300648f9508b80324922839c01929f1419e00c95528c5b0064316505780325102829c01925ed413600c927e81cb0064072504b80324bd2824c019228d411e00c9264a08700648f8503b8032428239dc0190e7540e600c90ec8f2700643c95035803241ca0bfc01902fd40a600c9066804f006401345938032164a812c3d12545349e4228841104e20cc6934a258c0e561c512950a985319749b78c2927f1407e1f28166a02f00cc2174f0987b23c2200fc621003d2a5e2008a96a0070f9c9104d2f895234ba668c3d919a11bd613b935a866f1bd419b4bed8f022fb2800c5a128753ffe115949e9ff70a248e940878366021a638c6ab288907ee0fd8c70999f07ec6674d2d83f634b260ac1fb182935760fd8d5c9ab307ec6ac4d0783f6341a659c1fb196531060fd8c409abf07ec6af4d5783f6355a6a0c1fb1a813fe600c917e9fef0fd4a4a497b879e25ea7f0c54529d10bde13a82f683af08a40eb4f5f8d6a42ea7abc56325313d561fa92b49ea70dcc9804f4fa3565292074c0e909413d2e87889089e9301f40854f478ef2488a7a2c54525210a4e1da8293076d3d062ff87ec9e4b1e0c8694d1783f6345a1a2c3991cb90a4e14983449e4717343264f1981ba528a78ac0dd1ded0e2e1c585cd18f9109e11584269e1f0e24a534f0d8a8a074a784c5450e313c1e113807d032d349e693834a9c570ef41048e2b077d3c1631782da9def1dc4a514ef18462156c0f74eef8d620e6a773c6352a5d3b3634995ca9d8f187c63e4e6d83ce38be05591ea9c1f08e42db93fd0fd9375601a8dd49c1b1ab42e34ddd806a04cc6ead3cf0865101e3b693c1080d34e61eb8ab29a3300bc8594989a15a377247dc8fb1311322ea18840498fb1dcc9e24a3780321a3434a92f493671df48c7495f8efa1b4a4aec77d0da9256e3ad873492b341e43fd495787e2068468c49558d620d8a4a7c78107c210524a4c02f1c751b8e37186e10b0124e63ac87348a8315942a0478d8f1a020a496c38d0452527a48fd09126fd10f621e84c522b12466aeb86529107221446f89b28fcb0e34a57458987a628da2a0c62318f912963a9856e88531dec95f44278c3e34e200cc019123e0064213855d1c5d109e00c92e0884b198c7364423a28a141c09c86631106132a012c525279610ba011c76d2945007e3b982e50c99006600c801f191625742a18b3f129e12cc706816f0ab615642a7895f125a256c48c94f512b225543b586e5034224e406e87e507e2162200fc423084a12ec231401992ae3b1c2ac8025003e008c00c89271292088421294f70ebe109c2148513042e129410887590a820fd410587531baa25744ac895512be15840d087690dca45048db895b123224e406e94949917146c706489b99164cb23f2c561040e1f94459889b1c1d3b1e2ad892c92931094214894883a708940d081d28e331b943b687189d6b088c8e74eb38d62238a755c6b106bd3a4e36c8b6e9d230a348824e6d827220661d4830b10321fea72fc1ad0779133e2b18561099d2a763c09112952f2a5c54e4475827210bc427885b110a1e2423a843f262d39763c084149c93140439784fc9c1b009400f80230032249a49cc6210c3e24e470689549c8b42fc2194e3ba8f6020a20cc5bb0831383e284852c929f108c21284628b13) (ReplayFast.packedGroup 6 0x262c1738ac09607587416f82ed160558764da82e1132d586e0d08e409acf00ec8958d668bef17dc2f9948eac3351fc3bf86d924be549c1cd561782aa3f82b0ac3fd0d6217a2af7c6d12bdd584e2f48616aa130ff4a8456118ebe4462b07c6152bc957f687f8500abe70a8cafe4ef795ba2b7c1e68af091b3129c7c18e151eea3e047bb80330b3e10cc2da884f10a21e2c45c88d9088e1414afb80dd2be6146c77b8a46abe7173caf98bb6ac1b28a41c78bdd1f063dec3208f809acf359c04a55f38c7e3c624e7d5f3155d0dc61b889cea23344f48b4911911f557963ba95e4ac170a9401356099db23e8c7b48d091f65581e10781ecac0b16dc86f4a2994523e043608f84ac0718b42515601a0920b6270cce19006239e2affc2df05da2cd2984caaf0b9a2ac254dc03315350b5e98580632612039c16b55fd84ca164aafdd4a5214157e69e38aa8a35f163c8d755f792da278c28d89dca2d3005c8b455f58a0614042a784e4abe72f7c5da917f17b557c62e689e2a1032c942e28f4e902f205c8408c52abdf1b3c2f48550ab5312ec5c746b5a1421ad435c909125dd4dce10581eca1370cbc84d48f1864e23c22ecc2810bb1255e11289568c4f08a49b946258c4e1892456c03511594bde01892f6a28f16148a35185806646128dec0452b510aae07582aa8df312a48de40878df2021aaf6c091011a009a8b2c24722c9383e2cb8e0e9137088c44d4e418442390223bc4a908ed4dc62d0937094b700bc52d454187ee15024abc56112ad4d4e1fa9352a6e718849b951b18ede46c253fca7f253d19ee3b7867aaaf30a0cabc47ef84f61fbaaf3cadf142a0dfc56851ef83ca077c8f74b8fa76e19525a8cb8f16a10c4e0d88312952f4ecc87f4703952e1c0a2abc5010a06155c27250c98cd6579a1b8d0c906e109b6110826cabd7524ca2655e9a06a0d82aaed55d154956a69ef8587048939261f390f71c9141a61c09068a2070bf40cf8d2689c3138448544bf897e440aa9bc2af2a6d5616ad48a56897f0af4ac284be8467184c11953ada3e64eb2189c313078555d65db867d17710dc652383711471500601081b5280112fe25f82bd2205496e7f88f730502374225fc4bf276e440a6bac0510b6e496a4e9cd7513a552061cc83eea2cf1da433e86cc975355d45b74313854e0c4c1e0490b82fe1452058c0b1055908ce3bb948125de2ea48b3890b046553ae1c694eaa46b48d43b2546fa15a51baaf3c6690299509e8569426abcb42b4aa3871f0ec902ce0598484abc708942064b1b8b3e2c6c302516584324592af0c6e5080d577e2cc917aabbb084405b9034944f00cc5139016abb30f0c0d8938f077d51361fe9035004e08740a383649ddf3bbc36953e58b364f94216417b82f65132aeacaef142a146c574536984661cca84ed09d028a14028bdc27b26d1319e8bd8c66ab97114c01355c380a6014477d55bb9f2636e413d8ed2a153166485441838d5e060aad6c23328fd56a652c8a4306de28e2ad1c59b0b2e3e7aac7ca47176e146c5d85585812612fa814c11b205135fe0c881951b1535e66bc8d7eaae352941b2544d89aa144a28cd44d2bb214628f3c08b23cd40a608a909d2051535e1e286fb29ad558ea76866d0a01557ea888514aaa71bec1e255458eb25512aa3d0ad0da555162fd94a4a9431c04a50553f8b561b62a87d0ad12bd542e2e385928c4b1894a4a426d82aa56ea10dd18304d9048e107821b024549d693a9180a67753b4894411f8f024cea08bc11f022e0872a84d4a50ec94bc600d92f0a9f32854536815515a153de7f08aeaa9e7049c23146b3a19e1acaa77c5eb0df6164a978c01325e148d691a86b70b25502ea058082a9d3278c4b689d11ea626ea32bc7830cad538e8f283c529af1bfc2c954cda7463792a53c3ff0b7a43e289fc103010935e689f81911af135fe89f8d7ea94b1ae435a8592981f076c60741b78dfa06dc29f549f8c6618bca4ac55128fd17d62fa8764a92313cc36c548f8d9e1b443b254898bde164a71ace310d8238d2a41c14d1ff151e61409444a06351e436586c5206152063ab87630ca527366058cad139a346aa3dc413082a083491554799fea1b047f854658d861664ad654638b8e40e2a2fc28d08d138e6a3594649bb7376c71c545d9b3e063c72d5167a2ce4bea6edc1070206376a337c247043219bc1ad85e90b254bc600e911883e3084c10681f09e2307940ef821c9bab063c7888dd510b2002c9785389a712181aa2bc5b71df5515609f938ea6b72d0c360935b10a10c4e189859295931dec56450858d8242145a154458b36517a9d5c59b275650ea9b4c0510b6e4da2a20d3ad0db2168c8565421827e009aa03c70d0e263e5a9fed0390e614f3e0db853c8e3b0a9c2fd45398dfa14e20d9c1b30e3a436c10b904aa113064484453c985be0ba457f53c59efe072c70a53c1829a0f0c18b53a1912614727d2c41d08423e929cad33923ea1eaa9c7c66f063141f62f1907ca1130cfc8444be780622f9c9ca53838a0e04cc32e9337245d4db60a680e4a6cb06d40d88026a6b722e42eb52f3805651e2909c56d0ad6082c9794fcf86da3f3a155c2ab036a484a1dcc3b921ed4d462a784a501fd4d260a5867526854d1e0298283268d41d62cc9074a68f06340168082a24b0ca4a2e48ad915a4494a2753418072))) (q (q (ReplayFast.packedGroup 6 0x457272ac6c50d963952a2bcf711f623cdc7e0831f084930e66058cc7020630e2a1bc1031ee150a67b98dd1020638a2a06d40d065e0c8c746540d9d520c847ed4ddba0721cca6c0cddb020e04246c053999c2e3e340828db8a71f0c7cae25069976e41a45af5373827e50da9a0c4bf16a14cce00e80f50a614c7e2da9456a023530c808871120114c2e7cb8f950e1a3e4295ecdab058a36ca4a9c2c50fdd244e4a9891312f94a2e01993aea4c7178c9d75241842e5772745c32706623a2a8f7c7590b8d46f60b181d900d2009a8aed15d0ba5464e34786970b2543fe06980cd214117d62fa90fea2fb54cc06a516981aa02ac15485faa27b058c826511989a614020ddc01d0375432e268850b2c31416625d84689b3b12cc2454d7f94aa25b42548a4e96a735fc5a94d398a0257d4a6e933296c714c418c483d96c620f47bd4cc18c82175a633d4a506c503ce31a80f305b506ee00d81bb20b1303ea52835e979f00bc03f4bc38b36167c8064bbf80fa089c3e0468990aa1b049d046838d1215e43414b8fa81a056a58dc229130d2a0621c802694f716dc9fd45c3a14e41bc28885130b863672524c1470785285e298831a94234e3c867813f09fd19463288bb891b30f241eb8ba48f03141c43146fd89523c6220bd04905b60a8ca52950a870727442548bae83c74f1c52741dd8072078c0ee926286ab50a4a31430b977e2f0c28d8a4885af2f3c5e4851b149d0afe310861f14f50ad608d8b5f15160f645b8422f8fa2495a0a2c60f2c1d046e08d8bb907b62a7a08dc3d51a710456392871f2a1102569cb909880cb08449b940618eaa4bc202bc05700ca018408d80950f020ae420b4095812a0e0c03240e98362538a04ac8d900c9018e37e853c80c3015c01b809500c201943c092d919190186032838300ae44f401b80d5012a0194030916900c60ae45b982b124be4aec1cd86b119820d92031c06500ae00dc0318095023603a43c090e7045e105a074c057006e018c04a811b022a410c0328145142203a20a2c39b00c6015c01b809520864c2c08d8115028a032c08e835525164e6415a912b08c50ad650b8b24845f0ad416b40e985620b5a032d12b00c9022e3af954480cb015c07483a100ca022c15c952a8243160c8c9408b80ca015c08e94f3071e015c03281150236022c08e80e90742330c7c08f750b3603449a08e75006a0afc7b99043025a05142988f7d1ec610cc3318325109e04ac18582b103f1019607483a100ae00dc89e8065045a0352032c065227a015c01b80d5024244643aa876323de46ca090c0650976015c01b809500c6017c5c788fb02330ac41694065871e015c01b809501d20e847c082b91ee632347ba8057006e02540318ed100ca3ddc66181bd024239d401a9459109e21643c587cb245e3df48678f63064a432a074c05701d2049c54080e900ae00dc89e9169012a40d4117811895870c6ca8b943682330e9408c40e987fa0cf402b8037181e0474045811b022a034406593411636319c8899043206a1d4c3aa8145251651349cc80e91586118a633c2b900ad2c6e1d2838f1f023dd473a859b006a0afc7b99043028a14c47be8f6308660c9463342bf9eea3dec15a82bf1e523e0c2f186411635303e6078057006e025489e903522d208be1178c8c9a5739dc7cb83291ec908be02f822f25b24af43a994931983330418d4c0f80ae00dc04a8063227a40d48b483a51a560d74850831b0eb2303c646805705624aea607c3e519191ad6013853182865312090c03703b20784931411980ae00dc04a806300c244f41b186b52c21015e8be8531263e490402b81270f0205248de81190242022c607949ca37b4c7c920916925b249ba8bec531097a4c7c9208039227a45a48be809524de018402f822f045a4b6495e83a10ea646f4af5531fac3a56a402b9241007245a488c952124dd490629884610a6212f492052cf874a0e6c3bf88118d621b4a178c81105e117de2fb8550a4834c4498f91a322d2490402b95a9227a049c01d91190ebe4b3a98fd311263e52548b4947f0a0614043bf854f2972558c272549580ae049c1d0929f2b5257dcaea82ed2bb50df61be9494ac3b12f429856198be2120a02bc53100ae12f489e4c0f87420e6c1fc8781082e4d04607871709e252e2b0bce851f960ca47b65495945e0e245af40578a6212f4298916908c2015c1fc9495007245f49378095045e018402f9047257a076c0ee914f082e1d4c3c083a106ca4f5487b84faa92b4c44a4a560d9cea3e141948f62a92b525402b853108c245a48df85872c1a1e04a5c95f4ac1b0e848d15495a6225252aedca5517aa146c5ee54958a62117c94f846122d24906afa8cc18b0e46fa02bd3b700ae33041c14cc5a30a3ca2660d3b700ae23665b9961880b7374cb0b40578a62117c23084a700e60e941c78cc519823dd470a8f771f06236421880330012012c02b805b10b202543da80391cea031c0618223037e49021c1d53f237d0df61c1837d148d17d6aed85028be317c42fa46318be218c4a4a431186220d92af2ce7b1f560cc47c44e199c3200d40198dfa9acf2694ab94ad395ce2bb4254898e8a63359c56991012b5214c407389f695a74edc8808d6716c256a48df85ab15a531c663890492bc92c0e0a0926e95a70e94b064979827e25e2560cb0315a6) (ReplayFast.packedGroup 6 0x185c2f785eb2b620514895940f09ce0e5c8a3845b0efe15a42ad84b3263657645b18dd89d1b16945a2c60f284d051615e89cd08c2129c0da800f0b4a17f422d947f24be4c6c0a28617235e17bc895940f09ce0e5c8a38963131a1dfc2b48fd7096620ac5b1945d0c4e05547468ea11a123a6a57cc2ef2b21270e13d8e5881df185c55391af228e03bc00c495babee576cac7842705ad06d61d289cd001e2be4143839f00920af415d828d12b646bc2d286170e920acc1fe826f0bfa2d140da84671386429c32294d90d76114c80e90f6938717f44e6800f04de2be4143839f057a0acc15d828d0092256c3a485a50c2e46bc5a281b525820ad49cc95f6836b0124920845b1fae01c4381886f1f263e5c6dc8e771f1200ac4e14071a44a427c1048213036a0d4c038944c968b0ff459589632032119c28d8b450c8a536435d8453063640762f4891d004d406679f959692b7169430794a5297a116c4fd855912b6171a7b5d3010cba197c7b54e3f9c7e139c9094e3f8a22144c3a994b295f327342d28e3e93f71de481c95be932b26544fd8af89e7f116c94f4efd85de2a7a007c00f277538de8418e2092772aec15f94c3154924e612e909c863b0974826400f857627342d289390c2e17bc2f591af008e24ec4e685a51272185c2f7909f008e0a1c2ed84f509de1d2418e85fd057a38dc0078efba5c61c0a007c86f1f263e5c7698f911f1e3e2c2db8599001d38de1cf924106ca1d4c2b590d308b63766381963a863b0aec18e493ba7de4aec9ef431d939a169449c8617008e17bc143914709de13d4ac6874904de17f41b3893b22b21c5c5a282bd051a119c25392e302ce20ac0968efb063a141c4e7431d9bb2407479f8e372032570c18e4efb9df6141c77e515988b6567249dc963073e2cac85395969273273402385a50c1e51bc27a84ef073e24ec49c855d27dd24e61fe893906ca58dc108820b042e58940f9865892770e7c49d826312724562b1dcf891da63e3c6848f64ac6f256cb1b56399f261b047cb5423839e508ab1bc9390b8e4562b1ad47f1c190e761fe839ca70b005c9a1858d2709554e81d82d30426554ab19caf115d62ba456c8add25aa2b42b18cb6f16d2146c517562f8b6e319264bd295192d31962cd8c64ac5b2c0c27d562b81da128a69cc5030966159c2b4854f1a7158a604895ed1dcf0a848ee4c97992e3b9ab13c75329395896acd80cd23795846b088a8c99074df46415623851a015ab10c09300ad27364e68057051a2732b0fc28b00ad58768628702ac331de48dc5613a7be5362313ca93153e281c557862714f158465388a891402189c54254339656263433e855489cb13eca1984e4a3cb40ec8f291dc9e3b38ac1e186fb063137c66f882731e3957765f784a917d5560e06889e6a20f441c6dd5573841e15ba8dec1e123794e666c09398aa8b254482e8070861f0c3caee548389b6520aa19d5830a052e3e5c78082939b273415d911e89b740ec26d91dd9ff20b4a84ec2d1209936b613a82811b5926ae4d889ab16d925a64b8896906de25ca2abd09d0aad3d560d382fd1ea90c7601585b70639273615d89cc98e32d9c5b689b1084e2d7a4e7c9cf1a0647744bf45558aaa27924e6c2bd286631c44e654b99b723e4c769827b14f527368d795732a8a17bc89492e3139950ce15e92cf286631c48d78fd7297149b693694529faf08c497190d30ab63f5aa5cc9e718e250cc15989cd0b4e46bc81d826f29720ad47cb8e171f0e3e4c76980332beb1b04b0254b988d211942d394b92b8b140c27d8141226d52e625992350ace571424594b9003a4a34afa55c592c60e7c59586bb2b2d20ae4c6882b122550cea198287259d545e3bf9546816308c40f99155016150ce123821918e2551291ac5672c254426a8b84688c9f193c2b94c978c0e4422638cc710aba183c30a846908ca126464b946f073e571408a94d0992f119423487792a2e325c91a4c718c1e18541ff8c711c7f0acc71f5235a86648d289ec1652279583e0698026a18b00fc86293ef027a0ef2aa2d1af154e5512af7d0c5022f566c09d813d022d57ae0228c73123545668ac90390ced5776986946294f73e4c6dc8f8714f63b4aae2d4a52a8524364869380aa874ee489b813b06c930e641d9570939b550c10c824f198e30e44e65571934a55c41cf54958b325252a41c2d30426085ca4155a9842608340f64e3f874a0e7c11f8287062338fc188449b88d2126c23255a7a93e0b5248dc2d520760b4c3af875b1ff204fc48d5563a93e55767fc9096862340ec169821706223fe2896d12d25615516af792b0aa870fe41fd8702a7a3550caae4fd7a0ba3f5c3a993d0aa2f12cc9f348b3a0de2ca48c040f18c4222ca076c0ed01e153ce5af8a9f079e2e4aa6ed28d08b1256e3aa895a952f2a5c87b51dd93c227448ee899ea98b1d542e349398ea624e2a61d43111b945968b29158a93b1d8428a528fa89e16849475495813a296a525ca4b14ce0f6450654938d82346a339d2a120d619cc95d50158c2a4052a31d03506c9405639a875b28c533ae1df83bd0ea233aa809c01d27093f5e0fa915527bd2d8e5b183172a2e19c25b1c3c32bb2084ca8b8b629df33be48098fd71a1240523b0c7590ebe1d8491a45ed8bda569a627c0f320de313a71dc02f00a238ea8aec0510b6e)) (q (ReplayFast.packedGroup 6 0x3ce00c80f309ee3142079c0f30c1a0584a2080190b4654b49588665283e09bc82c87850c720acc15e828906be28ac2ad8b951fe23fac71491151dd9058602b905881e712ec079862502c103ce49d84bb0032447c07984f31ad503ce2d180f32a2a30e249dd11f0cae18941d241139bbe09cc78040199276044c309801893e308ac8e1810a8227447c089805702262ae44ebc9d7225611a24ebd41108b64162089c2bd1a722ae449d86572bae044c14689c9945209845b7411395721e0c306861102262b6c6b584e72282082ca4e893b0cae575c2a18209043e153c95c8a750bfa0acc1e18703273258e44f889c913ad29d653a8d39822613d455c8adb1ad52dd612f82b321f518a67ec90272036342477f411395722b6c231811316ea2ae456d8469011a118c3148656822734e455c8adb08d20244046861127e6044c9f790570cad34e656d92c096eb4464228909095b712ec55c49afab6a035239dc1630e75262e9e48ada85bb262c4d782dd132d2a265448b6e93e32dd44f84ab9803224ee49d8ab90db2320e89589cc95731b641cc800f12771844306950e8bdb17b4a1d40af815e580a15fc93b057e2ae428d8a0a9543563c2ae83c907aa2a6246ed6310ade15ac3b0820b292d0afe15f88dd140a146c5504c678d1e1c7c3929164972b44b43814b6384e62d8a596c21516591fde13a87f6836f09e40db4b77991a320a35bc6b71b010f8e1f18b7688eb107423a443d884210f2149c7450525094619482508a33161c28c4b638c8635d2596c2092655292e3ba93688c3b00bca3c461b8c3618743f64a49a7ce0a3a4fdd24118cd113e227962a938b0274989913905311c260d5861582ca058c01344258632292418b43d1a4820d82102c59923b503ce1458468812b0254079414786320c5c0a3915683e7096c59341b78d8641d20d4cff92092425a00cc019223e003a00cc1b7056618542d386170bd64aec54382bd235e2a9c53a93df035200648a7898d03e6135c4fd41f3a29e263427584d71efa3dcc7948f79084a3d8a0d4c615235e06dc15985a70c2e17ac95d8aa7057a29d49dd8a87035200668768018835346bc9ef8231229e08144a8905d03e606ac0cc81a92bda4b0486984b30ece1d4c1b08a2b203a258c2aa8b2b286624f4a388ff52016375c0b686a106de2e54596870903261502102d1af27be17f42a18a4b1ed6258c2aa8b2b286643847fa820507a22cb417389c494eb156c0fa4a4b89ae407239dc24704321cea4fdcf731f0a3dfc3888b70879b2dc45af83cd16b11d863a987608c2b15740db45ed80664faa24ed3b30bda4b721bcd4a50b2618b4131844d0b8d0c36485817f2c4d09867eb8dd8836f447c0078615235e06dc130830d07fa169c159912b276e56c4234837914ea34e21bcc4690966119455395b116c6114c841952c861b09840db86150b4e4edc007837901de23ec5148f7316a6292a130c1b7001e18548d78aa70bfa090415e82b3047e185cad88a870bd627ec920909d04c245b4ab68b270ea60c3482a95c4861b118422e8573093a0824912870312b5098630a800f036e0acc1208617235e0af455385eb13f608fc84e828f04c20c3427f814b1e75427684f87031ba340c45b7866fa81a5542186c615154e09048d7800f036e0acc30b85eb13f60af4ad8828f04c2420c93b83fd06b619bc91a830d0e064e6481895951ba1420e1fe846920321aec91a50558a9e57f24fdc2411456413484f87032aa227ea79dd0f71e76009a540c7532b810c36186891d1501413618c8313062d06de0db93baa033119480ac4690966116279dc91d276615bc2b5820d09664ed45bf41b7836e1854948926f027a003c5538241056645b430b94d7228e4a943818a2b206237465958f72836f18546e8800f251a566c553824105664ee45438ceb0e06135c7f79429047e06dc2f74dd1a51a566c30a91af154e13d4275846508d212cc22c90a720d628ac0078241056644dc09e94e30e063fc479d8ff51ba23fac7149429292927ee8188b6e8c2b1de488e861513f6156486849fba032135c00786150ef23a0ca5e89fb2b7e1564105820d041e16343ac875b2b8a45c4825845b202a098c50889ed203b3dcc7c283271ec540660078b6f203212bc514501996de003c30a8a29131a3a0c4fd820d0c664fb27ebcfd71d120cac7cb4fd7865a0cbc73b4f6bab3e2caa544ca89071a2802746cb6d13620bbc5af4dd99ee63e141988e749b0311442884b7592e6146c4fe4a3596ea146c51a4b63a1f2460416d4b4597be12a45e8438387062ed24e4d20d241e1b9c4e449cf904e0dea39ad51f153d17be4f2897f0a8a277a0dad5730bd106ae0d580b6801f0aec007406d896601b20a2c9e517720bbc5ef400f836a1dfc0a289cd0e6a1d2400785a50bfa0d9cace856f25c2129c82a8209041a083cad8925f0bde58541e1853f212e19c438182bd09fe13044e789891a56584239ac145036a1dd492f8734828b06d400789cd0b4a05145a295b10c2e46bc2f585ef0efe585415e839b04de1dfc35e940f09ce3f5c98d95d90e0619c47c98f971da634ac2db8f6a828b0af40a281b5139a16945a286170efe58541cd85ef0bd646bcad88543281e0a348a38fd72636258c4c68555127a20acaec8d8112fe403c4e34b45939a16945a281b4828b27342d281b51d1a) (q (ReplayFast.packedGroup 6 0x3f1eb1095569ed714ecae54f3b842a581a530c61f14c13bfe1cf9067074927be4f78432998b3e0c70a8cc51ee9006625e80189df34c4c91d95b29ddf07fc07e81d49c9b39340728eef0749024e04980e49c9b0ff498d839e9c2f12fc0124e138b0e160c80993429be319049bd4deda19e4b9c953464f88424afa225c64f0895376e25f87089b4f53f4a6c4d9fa9e2584a0c1d52703052e16175838908191bf63b986fc889712cc225912724a2128a327c4b308961d543274b6180ae04a24c0c1e72bdd0df61be95e68537178c14d401f85ca260400f4b5b86e60dfc5a74ac987d62b22583cb0713192af62a784d122c215bc3ac94d295771d941a98670951b1c4c3044a8786525182145c28b2529184e30989cc9417282c6e24a6181ba3fda522cb651f2528c68998a868227044c14082751b3d282e0c78e8493b3497ca3340e5967e03944f3495baa860e7a2d2c08b06c903962d282b901ca0344143911f236a0e7c3a995428b4b039406895ee8aaf556c5db42f1a77e0b1417887f289bf16944e6430b8c8245ea0ebc2e5167103964f382bd1bb6447c25e92611bb6279c14380f701a20ac46d381d70e0603947c68ed31b723e5c7c98e7720b637b2072c9e71bb612f4158926101ca075e1e18751236d039625e8ddb09be279c020828701a20ac46d394772a22498405c8367097e08d45b091b7025250d48f3839f0ece1d4c905846701ca2e142a1854f0a760bec18585570452102442487df03ae256c54689d916b5075e1148409108a20840eb8335157a19f455d4557897e282c5188a61148a069c92c430b897e0c2a0bfc5031e2205fc2ab4ded805a577a6edc2b913cd376638894071f99375e7e2870f1f8d369e2ac87389b033e3c7c48f930fd63e5a6bac3291e4d35ae01580311b1534e62ce85971f950d56398917906a9340e2db82568e6710646de46278e66189a641d4850ba91cce3aa875b0e6531c626f91f8873b0fe45b9839c98cf1bdc61cc7790e652e56824948e970b536496d845896f300ac99c4119850e04624e1ce851386362a5b2cf331f963db44788fc89623178c5244b05955e0b9453c47b18f62056256dcdf504ea36aa307c60f1b8d2ae65888ab9207e167481e4ab98b2e16648204aa791e2372a550cdf906623652543cfc91bea09cc7904a498b3a182485890aa94272e241b78ba08a6f03940fb40b38a6e02ca4fdc7530eb248f427b87328f2b16843ca4531842a084c298905e93171664a01495b960a2de41728b6492a352c4042454d8396153246ec75b2a15236631d94be90fb3e847968f6711e23e7a3a4c217029a03b2395cecf1dc23b8c4788ec48e4b07a427d83e521ed1c7e012865483bb07748ce42dd93160b72384c02529c11ace13d8fca8ca3236432846298bc64a2a313c73323de376a307cdaf1b7237244788db48b4737c414082751b4d14ee010853989aa242a24ed29f0d6511d612d9294889f37ec71283291c250de67718e5906523b3a15fc4870a75076e0ed8166836b529c16c41a984f63b6a0bccd7d04f63812079c0f31709051e009801d089d0456a188a0481e7340c43e40ef9bda39340818fba804b0aec00cc019004a03bc2d18c670d1e58041068e8281df009407980190c1e168c07790ad25c903be01280f301de0acc00c860f0c2604547fd8147047e0af4159860f0b465294ab6835f13f605e424e93d4828f1a3c8c995650e4a1cac2d185fd028e284ca5e8e830966082c8b888dd1542256a0becf631ee60c9473a411598ce0a3a079c0ef057a006401287250e3e183c309872b0b4617f41b389cd16e613e40fa869323261a3c27686b7223e0e7c1fe811506f216f410084671312129c741821f057d03be15e80250c1e184c00c919f1906559447d872b131255940fa85a301de42b447140ef871e39d47c0930929f1009600c80f309da009407781b502fa5324159823f146e1a34ab184f90426085c89a93c081e7009407781b502fa03cc00c82b3047e46ac2d191af207606a41448d47149105f600c847509f205f2245c73b2b3505f600c80ef0d1a11d427b8045057a0acc2788025036a03cc2d185fd154e2a1c30b848b0d6205f41e887092771122e29c91351cba5264826821b0e92427c04687090e06238c036959d0916129c3148c712c7615544b18627127a15147e78b9e8e132544384474984360a3a23ac2bd003211d427981f5056603cc0da87490b4617f48d78aa72b62185c6b385eb1d663974826909f0e062b6a23ac01901e6359c9718025047e0af400c80f31ace168c30b85eb235e2a9ca4481b508ea3acc21244759ace39742d191af154e522430b8a872b6217f484f8703157211d456dc06d2b3a129c56d8c711ee639dc1908f6488eb359c55385a3150e46bca448ab904360a3c0468e5d0c2e427c38185db2b6217f427488e300da5744994848b094e3be456d8e191eca3e2c7c78f891c2e08f404f847495b726344b18627127a05541b68e8e95731ac41e84a7580420c4c15640ef81e6359c00c4025803203cc0da85a3004a03bc6b340258032168c12280292256441498881b501e6168c30b8d670d7a397447d8b530efe58541b880251ee924ee5238a550c1b0bbc4b640ef9d6603ba25dc753298906d60798019139a168c27986171ace1b3c36881b482c31b9c3728b9e81e703cc00c84f318a1) (ReplayFast.packedGroup 6 0x3e249fc841d04ce237a245c4f914f50ce6acd84b5067215741e6833905620ae424544b58aba0ce415882b90ca2122e4eb8e5e8673157c0f38679091612d402f82b901723dcc551833909ae30ec39d8fd686730ae415e8f7300be02e41bf896d14aa1dcc1bf814f265a2114410833905f63f948f68a2295472c044d88b6d16be036c3b991e9132b129c960455f896a0af415c855f1ee63e547cb89951eca0c8cacd81e70e723e44a038b70932b07e412082b1057200fc4ca813f03f200fc950831b1ebe264e06693f28abf264c15e82b913ae157c9dc49d7827e07e401f89d725420c6c38180cd1ebd275e0fc824105620ae401f8995a772076406686730e764894afd499385620ae44c98e5f2189264e15c82bd056207e425a8993163a265438181e703b20784066873b247e411c14749958c4a27ec2af87391c5e13ac972931928ad264e7948f831f0a23c47b146f38c5e1bca2c8c1e103ce00fc39d923f23b912d602f80f30917566c01f82b10e76058c8ee41f9a33e017c15882bd057256842c3848b20d6566c0f381ad0e7212d41cd837116c2265480e81f916b912d62c8914e89170ae488f848b09691876017861c896b275c1c789932256015c8cf805f05620af415c80b913a62a8c3af82d501e612d46db8f851f063e047ba870f21092a8e87f954293af264c8cf86d89327122c1d286b12256015c58e803f2a8603348de84648c4b407418f832d038512d66dc8f731f263e5c14186c315ee2b8c4c9905b0ee647b469a8acb23562bca02fc05f00ae275a02fc6252b36033415e81e103b20ac439d8655163a43ec147805f208e04ec25a8b1e8c4b0af49778aa3057200fcacd80cd24621ceca31839f0c4a4bea551c13f226e07848a0497d95462be44be4b97a26e0e7c09d85a4963b02e41fc83ff07f61d7458e8b97173a093c18a82b1057233e467a8d211cda0af461c8ccd26362cac3818bba999b331c66f8cbf194e336c66685a107521c3c83e4d218eae46da67cc20f0eae079c2b74933867e24ca67bc3a915f933d63ab9572973b1d5c1078b9c9777524c6904b978ec61d5c5dd4b1d8eae083c27b856e85c708641fd83fd07fe0fe449e898d163a0b1465c8ca9196e190c17e8b9705c64d5a58ec3fd07f20ffc49e821913360bf46028cf319e2165c32187ee93370fec1ff83f9163a266c58b4b61a0223fd47f7870d1fe525762be857905064d9a375c27b211e4e02183c6eb060e49c2483c2a105a21d7c11f90a0819f518c1b280cf290d206e0738b60880f3b847628e05230a3b520b0c161080d203e7b38e7906523e820d6c1ad0ce60ef20edc13d03b5203607283a48f0b5884aa446b5a4f602d435a46ed827e407c95046c9a6ca455a2f2c00900960a6416182688bbf493448345d9a4b609fc13e8dde882b197434243cb8ee60fc41ba86a125fa3ffa1d6c4b329790d86a79836115320f24545436187960f545ac4343a482022c1b14341832a1b2c2ec42f38db24d32178c0f700490b261d3881a858f049401241c383860aec15c82af1fd2389c7b88f390bc60b1c6e7802b02064ce43da88cd266a3f9a163c1c305763fa41578f390bc60ae47138f7119ee3f547f382f3266a3bac4618ffb211a564a0e3c6431ff9070e7f38cf71faa070c7138f71057a3fa432181c70f0a104c72e841504161d4c1b09062838f070c71382bd19ee3f547ed82b10082071c97791c722e625741df8703019a57a451541c79ee20af47f4864319ee3f542018bb48387070c4078dcf038e0a24775826f1ee2041c7f18fe7058e11847ee42c79ee203dc0198ffd0c8600947f441c79fce4edc89591bf1fd23f742ca8033038e10cc42888b91ee2049c32193611fbd071e7f38cf7038e3f520e1cfe719ee3f540e181c784fe3dc20e1c80f1b9e3f9c7ed8cf71faa33e467a83ad0d920a242f28f711dd620344098815080616dc83b87b31182233412a825705e20b1c164834106863ce41598fe90b2e190c99a80c50ba2177c0e181c68d93203c02b8dce8bcb3f9c67b8fd505123dc4775840307da0be479c864305663fa21d6cf71000200247f38fdb19ee3f5420183ad05663fa432180c32a0e0be21d6c0010012203c6e78fe701723f6c67b8fd519f233d479c82c1276e0a24775805d07da0b142db805900aa3f7c4068813102a117484690770f6623047ee8299052a094c05f914d0dda17941d68343038f071c3649148901f203c1598fe91ee23f6c7f38cf71faa100c13e81030b2e190c17c8815118255e2407c02b1fb63ce4a1b93390f5a1e84407901b1fba44ac1378cf71faa3dc420182f91fce191c7f1845b2a9a014c7ef501b9e7200aca1b93390f6a2164a298fe6861704141854cf7a03633dc81f903d225540fe813901aa07b024c01250279c2e273280dd6231b9e3fa47f3859720363f74895940f04de3dc477586430b6e01443f793a5058a22fc79c87a705624d54713501b9fd23f9cb118dcf005e3dc430ec6430b2e18742bd937a965b5884012405fa51a017c0098b2d03c2458a7a8c09d0ffe1ebc4639331018e0f4cad94df78b2e174c567d205216d29ae2f185e11ea129a653483db07b22b3a534ca6907ae29aa6d6cdad1bed3d362f185e11e99404e01a80331c05402e14383a49fb3027c851923b244d3a2e74595551d2d1bce37992009faf1ac487f905d12a9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ce40fa87112af91a1e2ce8687231210c2551c41d25e92a365f28e7694f7532c4034a6f8c420b3a535c76f1e45262e0aa83d5067517969ff85d4860716b473c8595060630bc47343038bca0ae418185950b4e3a1c36086791cee1c3c341867f04c215f432e8a6a8bcb169c74386c10b5a39e42ca8e190bca39dc38792650cfd17962d68e790b4e3a1c6fd843110b21ed470c830305f60abc5378e670e1a10d48c28eb526710c0e2d68e790b2a169c74386c10cf2106c2c18e730cbe28b44c583270646583473b82b91bf63864218884f10a2423445c8e0f1cb20a1c1578e670bc610d42f2830323e929be1578e670b5a39e42ca85a71d0e1b0433f865d1d0243dc1d38435057237ea535ce81219e4d2419e8e590dd6588c6c54a698512015a2f4c593207217a439b4a5b85360e9c87b4819866204c432f881886b30d649c649fb831e37724f3cb1d205114662c7851893af4dd4a2a4981963a26024eac59f217125ae1148b848caf18ac32b4531841214c226fc61109bd10fea0f9570887b10fc21e405b87b6016a0d9c4d9036500fe01f91bc92332c74af743cd8ca20f3246ed191287d204e2a793868f871ab436d477787ea1da4350874e8ceb471c3bb87310d1e0dda314c27b02f23b143148ed48ce7456c51d40af891202bc24146178442088c112896a8ba703941cd45a594d22b9456a83d514dd164626f86168abf0af4012962113cd12d6073904a891737140828fb6825f04bc3e192f687db0fb43b9876d17bd0fb65da876b17710bde89a94990bf5001e018843310b21f2c00385ec803300c469e81c9000f00340ac40038032001c7618e891d82000c17b400787da000c4e680071b2e3a2474b827d00063ab476082bd1c06040c23dc59b09690b1e86d847a8007000c00cc0071b2d000e7448ec10502006470182bd1d86165c321800302123adc22d8eaf26c222dc45d878b118e0ac443f8e711d72178c27386031d7a1c4c15c8ea880073b0400c8e03057a3b0c321828107da122c4c880031d5e116c75b83411d2e0ac414382c680070a041f686430b2e462c9b08003116e230415882b9211a20547388ea9136a0be41e4829a8917122c25e8eb689173b0400c8e0300e60af4761864305020fb464083411d2e039457642c79ce22d8c73240199d82122c76180b9058e0aec00c42c780e60b1a245cbe51d5e190c08180b900e60fb422d812513c10fb60038d971c2e3b0c74483ed1c063b0432a8be51d5e187424544b5a8fa002452d43ed9d12385c76180071b2e3b0417b8e171d863b042cb80071b2e3a2414086550c720ac422d8e711d5e2b3c9b042f78c3a3ab2178c647020e2752003ce89000e3ab42d682f11d86118415982bb057a3adc7388ea91c0646fc0838ec10c8e0a341448e971cca100c16283ed05ee204c00087b32b6d0bc60038ead1d120bc470184b5055e3aa429d8ec10c86165c137828d05123a5c73284032916230440a82f9020e118475b453b8b5a46fa25ace031d123b0432185971ce242dc461908d28a24c9c25a42f19d123b0432185970b5a0ac473890b71186423483b87f7282a3992003ce891d82166c1788ec30c8614ec80982b11ce2001c85b453b9d123b041788ec30c86166c219937b10a215ec45c85d304de015a178cec10b360acc15e8e711c06404c21988590f6a0bc499c40079186423483b80070fee12d61618ffb1cc9122e22d8eac890f014c832932280d71e0c48c4067848e0864646806700d63c4220cc8bd119e262a1a9c1052bbd0ce6109820d03dd095e9858dd91bad04667b28f9706463dca02fc2b9223e017a038c53b0eb21d7c2fd876080bf07e419c82870482017c15882bd057200fc03880f3023246acaf5831120760b54a468591042613dc830868d21b650f45cb407183f20ce4146828704de0af424580711b8e3f24770825709ea13e42778fc51f9a3efc38886c10b32197483a93bd0cfd095e2db95a31f3e514c0ecc84f23a22142038c48b03f20ce4146828704de0ac415e82b9163a00fc0388dc51dbe076419e8487019a46f47d3886308321fd442b82571f3a00bc888425789de141c7de41d983b20ce2038c48b03f20ce403881d9873e4b8cacd40718b2e0a34143824104de0ac415e82b9163a00fc19e8397090e079c0f080cd247e18548de906701da012c03885b704ae07643f98daf1b86231c2f18a8c80e340d42cb8ec51dae3b7411d85e3083a16d4389835300e2518c39589fb2ae10d4e32d90bc83b32c7415c82bd0562121c066803f237a0cf42cb82390b6e4e043fa87f110ae514c0ec80710cb619d45d58fa506a616042f18f2e890f550c4fd961c83b30ac415e82b9163a00fc0f381d9019a40d4a3185a50ea61d7c4fd8487267613bc43e4353883a10ec158803f0b2e0ae49dc80cd00e2196c2c78675167619ac2c084891e9a1fac535407186a20d4c9ef807111ba4aea245c1f906720a3414382b1057a0ae405c8f951f263b4c6dc859709164ee425a833d0ce512d67c985b727021fd4375885728a6443c27c9638891707e419c828d057236e4143826f1eca122c1cf82b91f263b4c2db82bd1f2a02e419e94d927021fd483b8857116e514c9b5910f1f1a13e4277845b1b01122e15c8f9303f20a1c76985b7057a3e541588f2b051a09bc35e848b1f2e197cacd8b1d007e079c06691bd1f22) (ReplayFast.packedGroup 6 0xa7c04080e503b60fec8958093039e119c22a802726ca13d4273814d0ea20f04845877f073d05361fd85bd077652cc0a641cf8b5a164c895826f09ea116c25d83772a8e189c2578dc71f92073c74341db8ab602020e7c4b71dc1039602680b1855e447a040c04d055e447c051804d055e039427792e703b6020414f82a70b5a4f7489580b109f207dca8b81cf00d64e5c24441f79be640b47e28e510206244a0e7c2af0b5a13e4a8b80b103ee12bc7e48e231f2a3f3412b81cf0d822afa257c82b131a1554a5b8b2a8913388c7ca8fbf28463eba0fbd02d10563f120edc4f90e71039602682af2472028c02682af07ba02042d693dd281e44ac07281db09da07da1eecb1f1d4e38040e78eba83ef07d41ee8ea71d0e07dc70043dd83ea09bc1ee848902062eaa244c18f12c10f767048e4f068b01440998295805a063c92441db852a2c7c0ed42959d0e38040818aca83b707d413781db1c7a3e54781902f151e40ca0edc1db1cae3f340fbc103223e244a0edc33102a625dc7e281031ca1054e19884ae81cb028c02682af03ea02042d693dd1bc236546f98d8301ca37bc2768df9154212ba072c5ad27ba028c6c38031009a0abc6f08df5026603948548df881cb16b49ee8dc7009a0abc6f0829f074e44ac07283990da220ac346837681cb54d434c8dcd0cb60c941ee84dd12ed0206b0c83fb2256024c05185ad27ba13b427c948728d60134157804901020d140fb953526d90206a0785ad27ba44ac05183fb0126521c21f86d12371013605183fb225616b49ee940f05820f841f3804d01ca521c21f807f8da213cc8dc404d81460b041f383e507c20f1ca0780490b5a47941d3912b04de4f741b3804d029e02046d98dc71b564af46c3807f2296041c3fe8deb0fe2116ca66408181460b0402684f507ce0f941f083c7281e01242d691e506ce02047e48e231e6a3b84015823b013a054c3fa9381067a076c376839f078a13e492f415389de3efc210940f1dc201443cb812d226d020627792e701023c7c70481030bdd020627792e7074e02047298e1126960b143f987ff0ff60a5414b8e47012e176c244408189de4b9c0a7810300fe0b142f78f5a80ff25d44ce8997135252bc422884910421f7c19982fb29423c344d1404d81460b041f2940f009216b48f283a727ba054c0268d951cde3a1c7318e01058a4d2c83c914a809b028c16083e707ca0f84a0780490b5a47941d3912b04de4f741b3804d1846307c6d98dc71b564af46c385b722961ff43f882552746015402c8de500fe041c22d8dea80ff25d44ce89a9038a06fc68794ae809b028c895826f281e00b40268e111d963cd40818711031e3d8403f81cb09e63d6a026c0a305820f9c1f283e1078e503c02485ad23ca44ac1378367009a388c77080811f7e13b425bcfcd05e3014451d86c10c150206a078ee100a2027411d802d225609bc210813319390136895826f096e382408187a50102013c02689ad0206326c64f802d08b6195478b818f0aaa0bc403f822511f206fc68747a58842243c78d81cb09ce3c7a040c09d047602043d687a11475020601680bf03963c7c2738f1b2ac2020225bc0511581054e75f8df51f923c847ae8e53005a01440818239058a02744ba89971222452c0a9926a81470fec2d693dd281e44ac02482b9056247945cb90c5096e3afc6fa902f1f923c847ae802d00a208e43d295a5135e41145cd841f014650241c98e2b1002433c82787968f4b503c7908fc905623d7416282b9205e16b49ee8df52256024c2799051039a063c4ff44b7a81e16b49ee8b9705620ae48958049096e2e741c980d526fa029c78e44b7a81e16b49ee8b9705720ac49d9804923ca0fec1d3912b04de03dc04984f309da2eac25b89590f4a2542504c02d00a216dc96349519b2a39bc73194691d611e9650487a5257a37cc6f781cd14fa14a46f347a5805a063c04289510f4a0b143e38bba941336ac7898f1f1e36063c29481cd141112de87a90dd041212da5ddcf5b1e863d640e693d89757371c7438f951dc23f147df802d00a207340c78a3b0266491a5ced1e5074e09bcad289af173a371c7438f351dc23ebc02887fb23f620025ced5a5074e2e6c4ac49afa38e26ba5cdc82b191a1b224accde11e863c0c810895926952e5e15882b925761d448694b85a61e005c9ea4b6183f203449dc4ac1a42e4d2a547c1030e230144360954d0c17456c2c744af8e222a3a16ece392b520b742578ac124564b6216ecbd70c160b723d8c18f00ff2d8403f800900161ec405f4b618f4a1e8c3e387af27360562516c1030212392a4c8cf950392388a480c5c321011e562d08d7087bf1c3c1ef4687a9c226422c7c27b20e9094601a841b0cbe04c43438431195e465c3858707109e215411081bf0256233c8928a87145a05b490886a1106e20e441a8827040e24041a680990bba0942299c0350f290f7e1d483de82ff07940558533190a125c2c7817e943f190c85b9205274923fe3878a1e8e37067c38d88ff173623f48fa804d040d0f7e1ef8a8696bb0a1c83740ef81de04140848e24963f2c7c0e681c91ca12c7e71e81cb20592bde0c78db887bb30941ee4af38e1e16749114ae58d823b7a571c6870afe292240cc8f1103240da43ec87d1f0d2b3e4f095f1131d1e563ca944e9597380475380031d76)) (q (ReplayFast.packedGroup 6 0xef41fd8e9f00e6049473b855f1d4e190425f828115da03445578a550abe3a9c2cb80f7056239ac5b68b63216e396c4668287102a076c17c43fb8abe3a9c2cb845b1d3616d42308d8f07f637fc1588e77143e39aa1fdc45b1d3611846c7855f151a3a9a1fcc45b1d350d061a08e8e87bb0ac473543bdac42363a1ddc78500490ea62da84f309ce000c75085990cba4d7443f41db82aa076a1cec29f212e1d6c0d84345868a0e745a683d916a90e761ed83d517050d165488a8507ae2a5218ac29f23c90c3e177921e85eb151437281a1044a212442187df107e23940e981d5239214b48a9813317cd0b8e15382a52bf509e61f38c6681e30fdc078424f853e0ef410985de843316dc3754215817e010c8be41b1853e0aac1e181b1047e009c12e91dc841f359c00741db86fe3a3a0e3ca9d22260e843a980ce8233189408c414d9f6e3dec7dd934d1cfd048e20f809f0f21045630b8dd3022902fe67a80bf09e602fc8958219048e251c14780bf0eae083c63540bf84320fec1fe80bf0246330c0a68315186232fc58e82b1067e316465383210572331c1d48b4a829b02fc1278033029a08640918cc304f216dc1fe83f914561af486f4123873a02fc10c814d0b6e093c1fe83f9180209ec99293fa817f1d8c3ab80bf01720ac418a8123073a0af432982e3017e0ae43b18757029a048c15e8653073a086413a824f07f60ff41fc80f701a20e7c35e81f718424a646054123824602fc05c8b1d062a0ac43b1875707fa0ffc1fc82b9057a194c49e898d038e100c62b832b1955071e10c8cfb067e339a091c0bf01722c7418a82b1029a12fc15c80d1057a0c3c1fe83f919f6347c32183a2817f02fcb10802507fe1d8c3ab83f90ca603ca05fc0bf029a086413a824f0b360acc0918c4b268a3082091c24f043205349b18275038d02fe1a284bf0246053410c83fd07f202fc1d18a2b0c864c5499e81db0576085416282e5195a4e3c654421587fa0ffc1fc821515fe286c1b98afa842b0ff41ff83f9042a2c241b68a20842b0ff41ff83690429076e10c83fd07fe0fe465c81db058a2c2457d821586fe287205fc345097e03dc091814d043209d41278cab186a00cc05f82bb05ea343205fcc35013a086416283fb07fe0fe467d821526ea338caac83a910022c5c57e87b307aa02fa10accfb186a0fec107821507fe0fe463081ed039254f453b921b14e10d16091834507f2053410c82750b6e0ff41ff8025160e343465586431bed0d163b18757004a194a091c14d049e0e74091834517f618740128cb8868b0e7410c82c507ba0d1415d83ba873b0a341ce43dd8ec61d5c0a6865304320b142db824f0b36106c1fd83fd07fe0fe4091898d133624f417e83dd17e23084602937911690f763b18757029a194c1278219137a040c18a82e28777093c0a6859b04320b042d389cd27ba18e43f78c0a868b0f1c81382c0861f08642018c57195232ac1928932829b093c187814d196e0ac462383ff07f6358c6a88d1b07f20acc6b683450e0a3f640de8360868b0c3c1fd8d1b07f20f320a6c3bb068a0f741fd8d6d057a05321ddc30f1a350d161878cd5163a0a441608b1d07fe0fe41a283ba87bb0a4418785fd07ba2c7416043dd8bfa0a44187821907f60ffc66a8d1b18f20b141ee80b9062a1154678440384320b141fd83ff080631846718455864a33da201c21907fa0ffc1fc84030d022c2419f8c5c87bb0c3c16043bb9c2e03ca1a2d62102450c3e127830f0066335410c83fb07f20aec1578d6d196e167c9938801211a1ecc4619313159a56ca187c2b9188d07de028802f0b3616dc64141db843232ec679414d87f20f1c79d836081cb4cdc99040a38ee6578a03fc49d152d0136895861280970134347804d0cca19ac27985ad27ba503c025868d00fe032c06792ad073d01fe34684f90b5a4f74a07804928d6521c8648537087d012e026868d010201fc026866909e6012c895826f0b5a4f74a0784f901461c0c1f78de11e0640ac75383dd0689028e27c85ad281e50fc21f408189e64ab203fc2b9223e0ac402f82b9009a19a4279804b225609bc2d693dd281e1a345d5807f0e0656946f08f03205e40ac7538f431412408203fc2b90b5a503c705843e809b13cc025912b04de16b49ee940f009a13b434c84f907321b441bb807f01020ae41588bab2076258c77d94a8810301fc2d6804d0d3244ac1cc84f909da13cc025826f27ba503c971870307de3784a548e3d17560f749e9407f8b5a013403f8698809b52f4040804d09e616b49ee940f09da13e434980a301ca40ec8a39049055e164c91e845b0b8d03962d68675224244ac13787790e6e0f1c15c89ed1b8e3b847e28fbf1d0e21bc028813303960a52051d1212ad502062799618809b1d6ca0787590b5a013481c85c708b652f2026c04b225616b434c839909f213b43ae875b0eb213cc13793dd281e013422d85c70bee40ec04082c125c65202040d1c70ea20ae45d591b9131a258c32894a8809b1d44279856a80970204279804d054a01242d682a7029a1bec14f82af0b1a29d4013804b07f644ac04980e50102028c13793dd281e139c27a830d03b607dc977895f061e0e7a0fbd51713d9076e6e38e871f2a3f344c8802d031e0cc45c741cf9c4604147dc414d809a0a9402485ad054e164c9ee940f055e) (ReplayFast.packedGroup 6 0xac43878b111b61030601480190b3609d4a2c8d7b10a60af446382b114624cbc6cc4029803209bc703828104e60af402082b91e023c8498782b11b5a3b2438788f10bc63ba45b08a491cc100661378029225644bc06080191c420af415c82b100823f24add8f33261e178c1218b650e1e2d8452489c280330304014826f04a6274c8958019204e3f2200cc1512b7600a40608edf00a209bc895912f005e167c218884f10b2215442990770f961ed446788c71ea200644e18045220a467c2c382430e1e2bcc8868577064e15ec2bf85dd1eda19fc835813f0ede0cf412c8179020a424a0bcc7b527b6031200cc01903924a120a8c0c11dbe00a4137912b225e0aec7e4843110a6231c42c87b5109e42342cf80510472334c66b802f08360abc79990c1086a178ca2892632b6647d41d386e70596092c3b5812d212a1fb4330865b06363db2060c02904de44ac897827b0b36514c427885910aa214c84687b5119e231c06089c32776467c770824302a205e40d495bb055e09dc76284070c524c0c9fa90c1086a5144ad9863f02021f5c2c441a98e1e44342bb857f0b9a19fa0a8c26f0182270c8cf8029277609ec15c82b116c21cacadd40c1805209bc895912f28a6214c463827b04ce090c0608e05057a0ae41588ee12b763b1438783310bc627ac2e695288183099c121802904de44ac897945310b21ed43d4884f04f60be4add82bb1dc2030403e91871d9e09dc09981a9077243dc9fb8ec4818309dc017800d001603040a88bce85f3514c42c87b50b3600bc19881c9085e4654006879884cf00a4137912b225e514c42c87b5109e166c13d85ab2b4205e41338edb026609dcadd81c913f509de017841b055e3b148fa80772671099e014826f0b5656840bc912b225e166c13d818f000e13a476e40078396001a129c28304ee3b7a0d4c1a91f7900a66e2826f04a63724987804102f2467c4e1912b1b76166c01483a91b8d00a66e2826f1b36094c6e4930f008205e4014919f138644ac6dd859b0862213c42c8853211a1ed446382672b760abc6d79185086a498ca2893392b662fa411181cb0dce44c406d90a484cf09bc8958dbb086221643da87cb109e41dc429930f0052005c2cd85b718062ffc0e48f51003234f406282270012003404c809b232e0c946da905f067a096413385dd059a202c0c3820684cf166c9458df12406390a129c26f1b8a44ac6dd867904a6270c17c8017008205e41ee8dc70862099c429857f0cb6197c32e88c71b6a370418d83a7086a36bc1dc910d2b750f766e2867904a6270c17c804102f209bc8958dbb0b360ea615d82b32b7636bc0e48341813a17b2133cdc50cf2094c4e182f9008205e41378d9b225636ec20d85b70862213c42a885304ce233c463834085f309bc8958dbb048a169c6e382f91afa0ac415c8daf2b761c3c58842f984de366c6e282450b4e371c8958dbb083616dc218884f10aa214c46788c705f2099c1a0cdaf055e56ec1988af285f309bc12285a71b8e44ac6dd8431109e21544678853118e0d046e0857f0cbe44346da95bb21ee0abc1d384351b5d094e1378dc5225636ec12193bb1b8e094c0bc8431109e215442988cf118e0d046e082f90afe28cc2758dc2868337142cc8d9b0b6e19743278daf055e56ec387867f0b9a15da17cc26f1b3637148958dbb0066106c2cc85b704721b0480b93e5251e3d044274253a7760ac415c8b610c1d090e6e486b31dc507de53f84530486009a093c25f29dd024e1438e13048902267528e7701263a642af8ea70c86022474f81271b1e0a040fb8dff17ca0fe20fbc55f1d4e165c0498e9908b60ac474d8e6b083a4d8411d85e3116e22ec1d4878b118e3a8c43f86031d421c342768002824f024c2308e988113024c74c85ad03ee46fc0fb828d1d1e39dc0938e5b04ea157c25386551d4e190c2cb80931d3216b4024948b116e230445d908d20ee205446387f7272239ac74e80b50bf257ec04482b11bfe041c17c89bf06d226d20fbce77024e396c2af8ea70c86165c6c7810912a645ec735802b03ed049e2af8e771d4e190c04481271b1e0a040848687050e0d02093c0931d320a2489540938126363c129828907ba10ac093846287bb3a9444083fb1bfe3a942af8ea71cee190c2cf8853118e42dc1ee43fb9d4a157c7538e770c86024c6c78253051200ec22f8e9b0b6a167c21888511172173c98783bd8d82000a093c1271ced094e73b855f1d4e3a943218e5b04ea167c1298e6b291622dc171d08d20ee1fda129ce771cb63a942db855f1d4e190c13a93ab03ef0ac46ff40938abe3a9c73b861d1d4902261de8e990abe3a9c04480031d4a39dc32180931b1e0a049ad4093817e3a942af8ea71cee190c0448003077a3a642cf84bf0076015c137824101260a24747952b1cb61b0c1d185b7067a174445b88bb211a41dc46387f704a6275473582c31d3a0b8c6b140899d4a0ef474c855f1d4e02241fd8d8e8113022425f855f1d4e2dcc747952b1cee190ca3a4089897e157c75386bd153a0ff411f8e771d4a190c0fb8d8f16e6504c0448e8f07461ac48508eab12aa008406580e327aa082c16086b516fd07de73b855f1d4e190c13783bd1d3203dc0fb8e5b0bae0a1c45f8e8f0f4e065404243fd8b5646fc6c78ea50abe3a9c1de8e9907f7187473b43bd9d4a))) (q (q (ReplayFast.packedGroup 6 0x566ca144259855e06ac12e80e907aa24ec1bf82ef07e2055408a80f301c646ac93b8bcd1712159406e816d01f62e841f383ed2a32212410381a117b652842a78dec81d306ac12e80f301c60964acd8273078e09dc1388b93277244dc12080e904be554a13bc1ab04b2566c1578273835603cc071824b053e0d84a1484d718761ac4483927884b324ec0d5825d02aa03cc071825904e602241b082758dee06c2139c259035609741e383e717260abc138c93b02aa03cc07191ab24ee2ebc129951316f9096649d81ab04ba05540798259051d09765578efd12fd096607980e304b6094c12381ab056a24ec6c6808907de0a7c734825d29d2096436c425d9b1a040c15c8dfc84b3038c14f83a701e6097c12d81ab058628dc2a882130bb656e414b905f10024df46bc87b325e506ae07180f304b209c412e81ab0ab608c415c823f233509c607180f304b209740d582678462156c8bb923f2c1e07d212cc28f01e506ae079828f03aa06aa129c3a318762d6c306424b804a0b020d5c0f301c60974876913d0c2a1cec31a85bf0356289459d824120910916ac28a2e8487008477341d7a8e62db20dcc31d22a10546555851b140d03ce07981d501c6468c4fc8235097a206a079c0f30d7a0e9402b80e302a212f4875415181e605440ea81d7048a25b4a8e8243255606e2122c1d502a2075c07986bd07420bb4122951d17bd09160ea8a5501e6146c5ea8181255608dc557826d26a22f6a121c9e505da2f7a0ebcb6d05da26c20a8c0f30d7a0e9450a80f315a254749558af102a229b20e3c4bf038d075625f80e30f06071e012918e81e703cc57781c713c60bb41748bdd23c62eda0e3c0f315de12fc5ee82eb0dba2eda079c0f3167e038c0ea8af1038e038c4fc8cff249e28545368add15a2468c1ca92ad15b2150c80741d581c607544fc8cff249e090c1768bdf14aa2abc5d08b6d044e52ac52a81552aee473c0eb8b88848727944b6897f138e26c4a7a8155295655dc8e789bb03af0bec5e241d581c6071e01289b281e703cc91b80f3038e0754a8e89f883ab038c8e0829100ae039c3ba90032486555c1be836103ae07545768a1514da2b743b98221033e10244208833076e0ec436f952715b20bf456841d581c6400c02b80e72aae490c1b095c92382090c12281d483af038c801805701ce555c92183612b92470456f824303ae091634586912be60e6a0ebc0e32382400c073955724860d840eb8243855e17620ebd24303ab1dd472640f381c618ac07981c797ba2bbc17582ed176e490c4f140f381c618bc31995ac81c7038c11b914101e506e64bf826d15ea277a0a8c26d02a1057e1cc93ac81e7038c079815f13c257fc57681b917be26aca7d91a3223e2f741c983e1142506e6a8e80e282bf038c0af81b92a3a2ce20dcc15f01e6267c1768ac701c626ac0dc92a9163106e6a7d91a3166e0e4c1b78b0a82bf03cc07182e705c2263c0af83e107d6271c4d589e523460e641c989e306de26ea0afd11f01c5054657a8aea825311ac0dc40f38dba038e07181c723fe03ca071c12901c6071c0eb8bde8253071c07980e323fe2ee2071c1c701e612f40e380f302be155cb10812501720344071812904522c143f283d910921f7c90585430a9e07540d08bdb05ca2cca094c1c72a9d038e0e3815101e647f411a96210252038c8f38cc902be563c8da87530a7107e68fa91d2838f12fc012815102be01aa0d4c1a1176505e62a8951682bf376c59f80f282a34d044fb4113aa822bfa014c0291d09030608c8b6e802f09bc9888016809b2d7c5b68b670dfa26c2014c303000500661378057002f006406080290066054400b8275009a0aec518864324c60abc6cc404d8032005c13a80c10b360544014803304de044c0268a310c8610c494593b1109e215442992630afe368c44288cf118e36640d485771b5a1c4c8cf85a31b1213a46d294c70999013600c801704ea03042cd8151005202e413793bb056645ac1a08d98802f054401480b9018210ac00c826f1b5209c44e981790226057c56d93bb139a0acc6c98d9121f636c4162804d06620c946d680171b95013616e8a70802f169c12280170856273425f804d20be20ec5f68b5082bf044c6d48033017209bc218884f10b241dc3e587b5038e36b48cf930f1b26364400b8d3d018a002400682df05da057c94583250af6372c12c833d20bd071e2188853118e215446788590f6a213c83b803304de2bcc0e390b5221a0c9c6c982ed05c215ec6e591050186161c004906b067a09620bcc01902a236a401480c1057628c4218884f211a4c9c1578db082a30304014803300320a04081827302f20a04139810302a23984019811303921ec20e3c3310e1e2b8a0bcc2bb1e4210c442c87b526720abc7644151806609bc02293bb233e3c846d6843110b2215442987b5119e231c99c80c51d9206f4157811315e60c9c9f78ee8805300a4060c01904de0304140827322563c2a060c01904de030413a912b1b410306137912b1bc500a600c826f0052054408980c102f236146c982bd233e28c46d682b116c22a9c6d8417980320544089826f04fe09d44e98d7b1b120af40fc8b61056228c425f80cb01a2071c32190c52a79054600c815104ea0ae46bd415185723612060c029003209bc0608d85057a0104518930f1b5a) (ReplayFast.packedGroup 6 0x96417781ac84b32eb45ed4253879e04a411982532ad2295a129c129148d093e17e8129104a208c41a8841076a1cf42048a4684670bf41e7819f02aa05b44818d27049e512c1a58bb70e7e5462117c2fd0252038c11782330072039c125815506da093cab3824729320b62127c2fd079e209440f833284970bf41e7819f01c6291c52a822506d255bc4228841104e20cc1d883b505221d14a3b8247069108be05f82fd067a0f3c0cf812901c60d9c1178a47044a092c127862b14aa24ecab785d31082587c4198d2328ed093e05f824b0252038ca67893b0ba6587cae4424b825203cc07186910d16412425a94cf127508be05f836705fa0cf41e7819f0252038c0aa816d1a4e07cc117855f04961c8c348868b1729092e07189b304420d9c125824f01f61d0c63f8c7b0812190c5da424f93a255bc4f0424b817e58842e9422f8d2603cc9f9877501c6157c19b95870de60904a3741f38d26157cae641db879e067c1d3812907de2ee40ed8be101d22e341b482fd14b205540b680891a4e4a84a8c83ed097e33a407d89e481d303cc07183970d624824074803883b72ee411283a707de0f3c07980e30ee20e042048845104e076c5c6825b14b2055428d80891b3e2f620edc6bd074e0cf417e837b048904a607980e321d204a20afca9315622a641b78ab28253038c92780f3223e0fa41f5812902be26c40ed92d10732083401c91ad056e26ca0edcb7116b21b9c545819f044603cc07188e9169e2dbc3b491e316da4ab42a7910116d612cc2b08a6116cd057e07980e311d2493c88f83e907d604a48d1839902be27945d28be1171a25ec559415f81e6038c474815f17162a4c1368af5170d057e0af8ba317822ac20afc36f153209b457a8b9e8253447c1f580e301e6493c47482450732057c01c40eb81ce0e72074d27704b6241cae440c9945e0da451c408796b630ea032c03901c6039c7e34039a34600e4746406196fa0bbc5c440399276038c01c80610eb618d40328253010e0a7c1f2811504ba055406480eb13a22df45d780e907ea05b42b280dd00e6065c95987cd0332068443983c517661be4867812881d7032401c808707ca097408a806504a601843aa875f078e24ec07982ef2ade07cc42287d124ae01cc36d924529d1032601c808707ce0fb41f2825d00ca094c49d89e1176a2e24074951902da01cc1178844810f019403087550ebe00e41e3893b010e091c0648bb517123d4c36d8bdc819324ec064822701c6018404382d1048e0194129863500720f1c16182ef16fa2e4c5d783f502da09c417e856501ba0974ab3855d105220940a28879040e20d437c81a7102e539a064c087048e019403087550ebe00e41e386db29d1021e07181db05a603ac06b8061192e1d7c0798241047e41247fc808709c2019412980610c321d7c01c83c712762f4c12588e301922df45c98bb717661dbca6f424b93c22e245d08bdb17aa089c7aa41db855e00e20d5d5db01930bbcafb406581c60184079890724ed018601c80f301c60184157927680c300e41e3893b01c6094c03080650aba05140d589e113a226ec4e38229019255ba0d5c0650aba0514030825300720f1c49d80e30586089c08382ef16fa2e4c17e81ab048e559c414882510f220d4a7392a303630a4440b91ab035b1be45d741ab81c600e415782d4820f038c5da8b8917424c1c064c2fd108a210441388332ace49f4a73406580c2094c01c83c7127609741f7815500ca03241778b89174205b40cf82fd01f6349c3a19518819302fc0aa8b7d172605b417e897b01f62edc6318ce50eea4dca032c25d022a094c01c83c7127627844e881f31376271c881956e80c3094c01c83c71276038c14f83e523be46ac16a811504ba035c123806101d227844e881f31376276c1f8956f0aca21144248207104e0684ab389df05f65282030c28901e500e649d80e300c203a401c825d02aa01940648253020e0ad48018360820f03cc13780892b3638a401281071fe60a247f684611dda3fc47f586430961032605f80f301c6096c93b928305b20a7c10b836106ba4dcc044406581e6038c3af8065047e076a032c0e30c6a1d6c49d803904ba055403080e900e6089c1298065175e2df42b280dd07ea05b4959819f03422e4ca248bb280cb094c49d803904ba055403080f301c60bbc1ea8b8919fa05b407d81b1174100e603080e901e6038c2ae814503560bbc0d6875f0eb625045d0803917120dbca4c8bdc8073096c06490ff03b600e403241ad80c203a407192f104ce093c07141ab83560184074893b01c606b401c824b049f4bc489e424b81e6038c3af875b12822e4c0ed8b7d25423f3a0edc25b24ee0a8485041ad80c203a4a9080e325e2099a0d5c55d028a0fb407980e307ae0f345da829f242a093c1558941235649dc0d695a9219e1d6436f875b175e094c5be80d305aa187c48582471eae2ec2030c9d100c20f5c1ea89e50aba25fa030c93b03e606ac03989d106fe08a44f0877301c6102442287d103b625fc0cb814f04ce018486941f381e6038c0b6816f137607cc4ee41db80e606f40ed9257160605b40b789bb214e27720d5c93b13a20dfc4f08773035609741ea951903b62104acd8833049603cc0718291053e271c0cf83b105fa26ec12d828e81d306ac12e893b01d20dfc1ea825903b6)) (q (ReplayFast.packedGroup 6 0x2aea0e3c0bf0bed06ee05f81dc807f02fc01f41b9817e432a0d8c0bf142d06ae05f8a10828b02fc0dd4129817e17c2093c0bf2675042605f90ba80d302fc03440ff817e19c2079c0bf2a6503ae05f866c81d302fc86140e7817e1e4a071c0bf0cb1035e05f8764819f02fc10e408f81fe13444fa406b817e2b0c010933280cb0c94193800280c3291c03e8ade8073023c01c812901e6038c0938065176e035c03089d101ce4884aab4061811e04a40798065176e035c5af80e916fa038c03581db17260bf403083cd13662ed45238367024e2ee406795312ace2ec4123929505b20b545d782170522539c41c8879285610ec27140cf811e04a40798065176e035c5af80e916fa038c03581db17260bf40308bb90dce0f344d98bb5058620a44128879106a40940d883b280d704a40478065176e035c03080e31c2e164450c85eb019d019601c80eb00d60192075c0f301c603ac143914681d704a40478061177200e407980e3021201ac5da80eb13a206ac5be81db028906ae35e81270252023c0308bb901e6038c23a825b175e0b545238b5f0c3e0374148829f0ca22e4c28d8bb1141e0bec87b94e7258a52d441c406b8d7a03cc70b806a828b05145c941098072038c25391d70e3e04a4047803901c6129c8eb89d1021201840798bb50b220e0c1458de8824f023c09481ab024e2eda0d5c129011e01845dc80e300721d6c4a08b930dce18ac032836707da18bc31987550c3203a45be8b5f253a45145d841278252023c071803900c22ee43ad89411726049c5be814586de2d7a093c08f0252038c07980390c560194075862f0c66096c49d851b176209045204107802a00840dc408f811e1e0c07181c7011f023c07180f3025200e4032839f04b6038c07d9147011e03cc01c806501d606ac32281f7253d03ee00a824281d7039c146955681af00e407980e304060192047d2e3007101862ae803981d604a40ea825d00721c140478e8c807302fc08381d50252083c1178061056a3a3401c836704ba24ec1cf815502da049c3a8875b01ae0fbc5c9867105fa33a407d40d78eb604a4071870123be1cd45d980d70ac2586a083c1d50252083c117825d04460ad4746814500720d9c07980e305de0744093893b0eb6041c11286ff04be154492f41d18252075412e803906ce0514a57884311ca08bc177820f00c23a340e88bdd1e120dbc5ed81d7174108be09481d5045e24ea0ebc70103ad08be09481d504ba00e41b3814513a252bc4228821041e26ec15a8e8d07da05541cf812724be19e402d942d13be1c044e342258252075412e80e3053e0b543ad812703ad083e09481d504ba00e407980e312763a3415a815504b6451c12081db294a0fbcaa18088840702fc8f989b30efa18ac36a94ed16ea4242093c0bf01c6049c315877d23e61d92093c08f07b61c1409480f301c600e449d80cf02aa080c09383ef0112566c16082a30482545a093d47f024d080e05f803901c6527ca4741db850e090411f831483af038c0478705024e04a401c80f303ae0e7c14f825b2a0644a20ebc08f01c60a7c0ed82d304260f149dc81d683b704a407180f3298200e20ebc12903a204a400181551275074638295750cfa075c17789e2824f00e4071829f01e60a1c16a40cf817e083c26f800f2b62523a047c0f301c6033c04783e704e9023e07580cf0252023c0718b93138e0bbc90e8ba081d703cc87480e2819f04a4067808f01e6038c15a8ba517c20a7c075814528ee074412d8b8c81d7038c14f8129177203cc87d824704b62e347a98a58819f02fc047812901e6038c06780eb056a2e9414f81d1028a18ac3be89b323e643ec3b28611024d0746071829f02522ee41b48225097e4784a3b8bdf07da29643ad82472ade05540b688450fa2209c92b956700e60bec1e2819928d602e40e840eb81d204a407980e30eea536c0ed8203045e0f9c075422f817e038c073836117262e84521822506d255bc0b688450fa2209c92b952500e6174c36b42038d221a2c25a41db81c6536c07481290072076c1018b9305de2e82101c29f07ce400c37b9417077e18cc3178531001e292a0edc9c7035b0f9c0f940cf81d204a407980e316f62e341f394db01d601844dd408f83b606b404780e91472023c074812901c6536c03089bb16fa2e243b98155010e2b5c2a19618811f04a407184d7019e05540478b7d17160e7c3b88ad70a86586490e8038811f04a426b83a701e6038c12d921d011e369c07980e304062f7417790e913c5080e0aa87710a362b5c5ea854305de58644ee408f81e6038c12d81550252135c10189d128ee572414882a10ebe023c1e7819f076220dc4108332840703cc0718475175e159412d8155079e0e9c07d816902de2ec435d94fe819f04a4523812903fa135c1e7819f01e6038c51c8a5704b655a44208833243a24eca3b95c905220a843af83b1011f0bec067808f28c506b6094833d045e08cc0fe81ad06d241a20fec225148d06b6094823304960bf41e7819f01c60b0c12781ad148e278c350944b2ad24be40fe82031092210412387470dde21e4419929513be0ec44ed8291102e123c16a84a7192e15c2125c4bf049506b60cf83cf025208cc12782fd01c60b0c1298849108221e441983b125460ed414888170e8a46ac1a4824721f60b541698c970426) (q (ReplayFast.packedGroup 6 0xdc2b285610ac613b41398bf518ea31b4145942518be04b49ea849d25ce0a5e2598be2851715942b08139284a0962139c1cb18322c4c6b0427184ba34b40fd827104e6010c6ac81cb006e15942b0828b08ae2ad2145c0431ab2072c01b85610ac6112c22b8ab684e309c41398d58850313b46ab427389e600da138c5432885097601b825d03d6116c14541eb806e07ac27c8d2484bb13e469641eb83d6097412fd62104be009469d425f9a6e321c3c588b70b6a34dc01b94130496332a12ec46503d713e401b4103990e090c60e4043806e010c615810309f230f2081c10304be310c0218c2b006e15842b185ab277230cc65a88871116223c42a851d18921b2ca298c371d222fca081c25d187e31040de827103d600bc081427184e231142b0884a84e3010c61584f7006d097e01b804309e230aa12ec25d0f16213c430888b008630ac01b85610ac613c462184c7099215e4002843284bb321c62442338aea1d34446417f8cc604e42674043989208cc42a8893008630f4620856301a6147c0bf8c3e8467010c61e803503d731240efc59b086505fe0c7810388be2fca069c25d28b1010e620846108b62fcc0f28c3e806f040c021803704ee08cc22d8c3f095a3122021c03703be139c0f5817f04ee08cc25680d30086096622d8c6c808700dc021827708b608cc255888f11c22fdc3608893117a163c25682531a8a352c6498cef27f2024c4ae8d0481a708cc0f584ad01a609dc01b8461182507ae0bf8277006e31ec22d8d4903ca118460e41e58ac6063ca91824283bf077c039803704ee08cc22d82aa83bf09dc01b81df08c2305a0efc277006e08cc688888511be1184119817f04a6308c5fa8e95057230320bfc277006e1184119845b09de0aaa069c03700cf116c13b403781a6019c01b81e5005e077c0bf41e5820630f403381df80be00dc28140d380ce00dc13b810304a608cc2b080d3187a34ec6998c110e1a32f4694845f16ee34940de854b11461e2c140916d1921034e0f28067006e034c60c81df00be31da0efc03704ee08cc01a845f1a8a097c6b440d384a608cc0ef803501a635bc119803504b1077e03381e504a6077c02f8c7e83bf08cc2d081de83cf017c63d41e58466168401b810304a6313462281df8a8e229c6b940d38b42034a0bfc2330b42040c1298c4d188a034e4f7854680cf12f413b403784ee09c401b817f18d2019c08e8c11031e15942b084b90a9e2972033c233006e05fc63480d300ce094c69d827100820ac415c80d51962345404b80ab015220644388ced1006296a054c0ab01520a5a0bfc4eb01a709c401b80d318d2260413b40d3846600dc6988d11110a237c1298d3b1d2a345415c827080cf00dc11982531a761674138856103ce07ac6348d150e1e0cc40338d3111062072033c037046609c40f58d1503ce31a41298d3b066206f41588cb107be33b406980cd01a2077c0f2827702fe052c694802708f2019c03488691922349442e8280806f00dc1388277130209cc13ac02f006a2fd2139c23304b2513c42a8893058a2fd4119803504b2307208bc5650ac6147c44688930f162154139403784ee09c401b827503ce045c0b3427584ea08cc13b845f18da12b463d4275846609dc138811d006e094c0a780351a7e09646b78d650566354c0bf8b7684e3040c1198c3d04e230ac01a8274856711c4433911084eb09646244271820613ac62181030466179c6244103820608cc1298d5f0566355c13a8d590e1a09c469682cb09de07ea165c70d0a9a229c464936f19660b2c19882af1a2d0b2e386854d114e232445488e7147a15fc5194275820608cc1298d5f059634b413a8d5c85970acc2738d568567158c1598d2d194635646888887111e13d40fd8b130a3a30543628ac51a0d0ace0198c26850315942b189b88207094c08182811a7600cc129823304b235ba140c2530466116c6a58d6f190e16d42cc86c10f1622dc2f241038466158c081845b08c20aac15986c10a3a2234448878b114a321c2a38280856715942b18d49183a014c2218861112613bc16242ab8aca158c159886105960aac6a442cb8ac61b04643851d285e350a159c5631116224c688851d0d823592140c4e71a89040e0818d37056612cc15b41038466040c0198258820708cc2b181031822117c6928c870d824e84430410382060b2c692410384660a042b186c1020634040ca8523112e1ea489f8cca82071b0414085630206324483a88bf112a1472081c2810b8a01bc143826905860b4465882af19963454081878e85a351443fe88b90bae190c66542818502332a165cbe519950b162b1958b18f50ade2b285610ac62f242688bca856708cc0198d3f04b23592155c44300a6307214bccb108f234a2145c039199509de01c8cce84eb158c360851d27962202139d419088509662b1825884e315844f9900084cb1684a27913b10a215f484342538072094c012425fa89e097685f8c8684b31a24a274253897a333a127c1bd2771092e2cb80191835090e2b28563111108ce01c8ce0845f29ec484421d843a1602112c3010dc24a6a10ec62110ba22e499085d521de2d1a107cfff2a3650aa101c22b25fd07de33c917883bb099496d41db833e0ed20ebc97f155212a455740bf817e17a20bfc0bf02fd045e05f811683ab02fc40641d1817e) (ReplayFast.packedGroup 6 0x8d2145cab1155e25fc503811f153e08a41f8877f0072238c36c95cf1d6652643568aab25862a4c1b98b1b108a2104413926925ae0bec1238551151654c454c95bd054e066410982db020608d606d8a78823f08dc08f8e8315650496558838d0ed60a2c092851b155504961148039130e212443c87bf0c7214142258aa9024a25fc0eb942b01ba1be40878f19013e01e49919273018d0496b1091b7046a12f4092428b845200e41c68987108e235c28d8aab08962aa430f93c720f625fc2539621236e08d4092d1e7024a1d4c6ad904282bf2a2c1458a6d2346447c1c983e102bd0a2e558851b177e2aac2258aa8823f447c1e394fb14da0f845458a99255a1b9c2a1828b226219e408f8a930a9e0dac55692d51a9a2aaa145c8fd0f7e53ec5369101094e52ec59f8aa912fe03747218a0683ef1a6c32486cd0bfa07da140c43727f909fe5548773278e192c37c942b1a6a165c616920726fd09f613d82f081d713ec07584e484e71dc41014271850e2c92112d1472bf5073e51681ce83a32be4acc406b8ef256ba00ec72d00d60074394872f237101ae1f393e11c910076397872915c219ac1f3831721ee429c18d801d00d6010c35c845906b616a439487232a4e54240e8827127c21cbc8a3835b21ee0fac2b58461051e0e3c47d827480d71cbc394856b0e5e08942d4866b07ce0c6c138862d0d264124394806b043e0c5c87b90a7003a050c9f083c70aba0bec33c8461255a09cc1b383a50402563cb188405108a208419a42738ebe0d8c4e0820104e509de5068a0507022802139cb5304e509d66db8f7d1cea47ac7bb427389ae281c9e28e7484e319ac2d4872906ed097e0e58e7e844b0f9c335855d2afd0016002822481e300140784259800a1dda129c0050e3509460028250848700141e54233800a2362103c0050fb907ee0028e4083d700149a941e7800a42520f2c0050e29078600287e083b300147fb41b5800a23da0d7c0052609065600288b082ff00143f1411d800a1fa208bc005040d040e002879a81a700143f340cb800a1d3a054c0051209019e00288ae80871ca439180d6807f46040da40378b6e0762005c5b51dad001602180370ac6002c01f8035000a019c0548c1d031e0104a0d80190a3e326444b805126b102a603380050016010c2b18c1d1a16335c0c782b904fa147c68e889706561f2c3d491751475019e002800b007e00d40ef8067109e063c0c88c09008600dc020941b05620af45fc8c0317fa0b8c6114005801600dc0028d5d16e6019c0c88d0680cf002c01f80350ac64f340ef400588be00146a0804300ce304c08e800b007e00d401b856316e634140c8851f11262154219859f004a352a033c005001600fc01a8563031e147c44988550866167c1298d4a807f002c0028037007e34946a08461182613b4145403f80ce002c696845f1822053c02180cb015200fc694849321ea12f402082b90e820352065c00b031e158c6bb886c807f06bc021400b800a002c01f81fb04b231a201fc00b007e010c0f0803709f2032a01fc00b0086264c0f58037007e032c068c4f308b615b2065cd2d1232010a01fc1eb007e010a005c037001613c40fd84b3056e002e002800b03f631b422f800b18f6002c5fa827518ea032c068819518c5034601b85610ac6514c4279077110a13240bf812d18be417c19e834f0485032e2b1851f0ac2158c4468893110a215426385790865002e0058043006e017c8cf80cb13cd002e215804300be034448c8468800b001400580d302061e2c4278117182e514c6b24117822e034c005827502061e2c42784330b3631ec0f28c1c822f13c401b40d38086045c0698d5d023a079a08bc0d3000a00dc08b8d5709e207ea08bc043023a002c643878b116e16d406981170466318c365914d04fe316a119c05f0085045e5b9803681a7002c01b85650ac6034c5b98d0b0322147c1198116835f11e41588cb08017002c01b80051a6206bc60881e509e231a20d7c25f001700dc002800b08c20a02005c037000a13e42768c7503ca305a002c0050016221c42e81af0016221c42e827108c2040a138c00b110e21746438d5c835f321c69b400b800a15942b085631aaa05fc26484c7001604b42be865b08922194430879d112600dc2b1851d035e31a40fd8c5f18f611843658bf518c6417c9a1833d04874e0462a41af806e13e46968ced20c2090c9f040058aca15842b182710992131c00281ae84e315942b188871116217442a8441088615d4a0c41af801615e4722844280870a5c02182770aca158c25982b704e22f22021c04304e611cc42d884f202e06ba139c29704e606bc02185611a9e31bc0e58549114e215442642978a9e09dc2b2856109662f2a139c277096600dc27b85650ac656ac0478bc884e315942b0825d09262f2c047cabd0ea6023a12ec5111502144a121c0370aca15842b184f709e24b9c8538296811f1d4404741af80860974121827104e615942b0844b035e2f2a139cc690aca15842258aa91796072c2a78d3284e309c42b2856309662f220d7c553035e08c40f7424384ba09c401b846108b609cc27984ed04862fd46098c1710f6040a121c24303ca0a2e5898d42848700dc2d485610ac631b463d8c7718ea090c9cf88610cb6224c453851d0a961af49eb4273806e13cc230804308b6))))) (q (q (q (ReplayFast.packedGroup 6 0x215c1dd91111f710ace27c81b685573ecc6148fb4836f588c7bd82ab1f6e3eec1918f69036e44ac1448ed907763ee41968f8d055e3cc42f1823b04de1b042cb845d20ea3e8c9ce88b70cb62a8a155cfb71f761b041b38e92836b16cc0da42a785723e320dbcf7b1f36166c14b8e7f2c42017c70d80330866214445c81b714d23b6214bcf7b0cf20bca145c6c304c906ce4869452835b36fc0c68f69064204c41378fb7035a1b2c1c8882d105e04ac45e895d061106b61458ed9035a01242d68fb71b7e06340168f69064204c419e815d0f8a1e849a38fa3191e0a2c76c802d1ed204c40c6832102ba1f143d093471f461714447814f0d9641c42908fbb0a0a13cc8c08f4f213224e40d99396835b3edc7b48321026206b47cd428b9f6e3da419f832104de06443658391105a20c483b87c922ea340a0a6c6d902990a060a7814d2a6a157400e95651f1a0cac0e68a8883db4e9c93381de82c33f243608fcc81e70cb4195800281d300ac2cb830a81cf3d8c7c281571ee903468d189ec816f43cc118874121ea07b2038ca4714aa25b469a8a4e804f009c25e91b72c4215b43a984e92abd009e07480e7002e03a4228802700e24e1c971868d0aa213a41f795c706b20a2a038c2b9002e023c2259535225226945de86670906084410b953705564cfc15780b6804f009c9c392e309ee0582013c017011e112c01389a50905009e2d580e908a6157c06882b10082017c038802701e61434140829702c1034606882a7055713dc2ad8160854f16ac00b8699056a41745de40d1802e54d407480d10abe141401c8f651f0e3e54a2d884f110a4c5cabd8f8e84d70884111896712d22592074c0e90e2e2e9c00b912881d30a9c135929f2282112c27884e90a1e4ab42b69387094e0a14a82807301d2237401242a78a26145c27484a484d712f4b10826a85030a042b640e7a55a13a435b90a70f0e434c0128543046e005c073868d25a2571c1ac85510b860844ade801915a2285456e8af1201e2b62073d1a3134a478c3c3844b074216ac8948b5d047e1d8407380fb0a310a5e2ad92c10503097422d84fc82c305841b395d109ad058627486b7214e150c00b82b5004a19e4047827f02c20a040aa82850d2a1a34ae383590b260a2e10895bc850300e45af8b712bc22daa0b0c2b5004a00e41f7808902aa2d7c0b08b7084ff00e45238a592376294a0dcca4714b245fc5294017889615747418559297a54748ff820b18a2129c8b8828b04fe0a043498297004a005c074807308c903a626b8039009a05545238a5712da3c5452740178516156414b84fd09aa3a0c105917104fe157c34b903900d600748c98281041a08243bc855d0896142c22981b901ae18bc2f982b9016e009c074823f002e53e214bce83041645c4145827f297a156422d84ed04b90a2e741820b22e21574047844b0abe4fcc242828b0d2e13c48c990390a2a01ac3af82af0bf50a2e741820b22e215643bc855d0abe4ff421b95c485033a0c10591712a3a157c13f86930d2e40e4035801d05010a16515839f034d0a0626b81a7073e0e9435d954a84ff15643bc855f05025342135ce3f08c9023e2a7808e84bf097c70d42498ee21db45f7405d80ba4ad451d4243807228a211acf891b7247ac7c7421d80720d847c841f9abb60b5c25495f683af01dc8fa4145828a09aa0d6c59b24fd069e01c8e7482f3247c43f415f849224243a5834c82af197c19489a682a31c8439380d6824b01f4110884510921f443df811720fe3c1a08fc4bf0e3d00960128151140e04948f18aaf023e25fc01282370d7a10a40af4125824a047c384412580722a7c08f9431004a1dc4503838d081a211c46b884910f225fc2258aa901ba1414494892b155e075c0bc861f0c9647349e3942b040617842e485cb08764c8c04f929f10be2174549886b0b021ba4121411f940e12fc55780250d7a46dc8ff87871566049454f40259bb62ac45038039155e047c54f83f10ee608a40ab826f071225ac422884910821f443fc87bf107e2cfc4bf807d02f212cc22593f11556150c0b781970ab2153c5598025155a1b940d681f914f2036c46880571b8e27c40818031034e4d7a0fcd099012a11ac123852b050a142431e8066835b01f478788a103fe29e4929852e82f325fc557877300722aa40eb8f1882af2ac459f8a6d155e2ac408f8a9f0ee6281c494892b007225fc1458367072e2c6c54988451092211c0b6882710f2235c0ab926906960d1c55585b90d4a112c55481d7278e1be4a15864b1e321784a6a85970439055e558828b14da0e5c5498a8b05fa2a640d68ab1155e047c4bf8ab3056a055c503811f153e08a401c842715524fc42a1920d0a9e2ab20abca6d15620a2c557811f056a2acc1cb8a9315160bf454c830105f6281c54f803906ce2c6c42388d7109221e442287d102da21044bf822907e218042ff8157032e01cc03c81f9048e08d413f84b308ce11a4226843702f109fe4bf8aaf007209fa0fccab1140e047c54f803916362114413816d125224ac96b834d15561a9c2258c072bf1055e54582fd15320c0417f8ab1140e047c54f803916362114413816d125224ac0c7815703f24b5c1a6851d0d4e223c2c041f9925600e412381f914f20a7cad341f98ee6036c468824d03f227c211ad5bd054e066410981031e0a) (ReplayFast.packedGroup 6 0x940219101017e01ec527844b14a225b401c800f14b2291c90f8849107e1f7c1ec81fd0a86153c52981b904fe33440d091c9241a074c262867d017a4e2c943815c817f0214012800f14b2440452383d90072487c07b920b05ea028e2a78a5280f712340fe8a47001e29646ed8a551246249401c896d1afe028a021c085004a003c52c8ddb14aa248c4928039094e12f4259896d29ea293c30f80dd0146291c95685430a9e294c37281a110ea11bc2368043142a1f048d8807b11b6234c46b883f10f2239412c852d092219ec51c843b253e2944261843c808708dc8d1911f07c2010a051c0dd0c3e1dac1f8921f1e324f1c4f4838b0406212442085cb0b9217fc05e887909224d3c3cf87a10fda1b8c34e8066810b376c52a804f142a4aac52392c125c612f42598a57071e25b49698a4e8047008c119404f809e4aac523404f809e25b4b109582809f09bc11581bd1bb629540078a590ed600e451783d7265a21243df88792582129c2598a4f28561be406e8ca08087003c96883930489008e34d86d2801f547400782a7071e376c52a8a1514ae17345238779236e52f44b684b303c5003ea8e82a709ae003c2ae8025145e010c137855f12da376c01c8f8300460eb46bf4023aa3a291c3828ddb14aa00e4000825d09663dd4527859f004611dc027894880870a9ca8e84d701ee5474007855d004a09bc52380392c4236dc04287a30f5e28bc1ea8f7305720abc70a8b791e51003e8ff82a72a3a0e7c021855d004a54745238a2f07aa25b42af8ddb14aa0d9c01c80a310821564007868f0d2e20cca8e855d004a07f43bc8a4707e248f47a38737247202fc5298a4304c606848ec90d705220bec8918365144605a406d81028087003c34b868f054e54746ed8559073e0cf42ae8025148e28bc4b68a57055629541b380390146211c46b884511d61de413787730e46076c02186bb03ee0d5c14a856f14460eb4106803f082d076e4b6951d148e376c52a80390c32414c63e82951445003e2ae80252a3a291c6ed8559145e0f54153839f14aa0d9c01c80a3108220cc3bc800f22f21cc413c86df1486076c17d828706ca082c74142ab894e52f2153c7750abe1a4c2ac8ecd0e61008e06e822b0072442c01187bd14b2211c2ae840507aa009214ac62101b61dc436585c91ffe528c1018841005643c4484805128164aba12ec03904ba00020d6c55f04ba195401c8001015e06b422e91011c7e135c01c8f831f021904aed41ad8502097401c80af035a0a9c514829513c50a9e01c80af09f22d4c4b68295a202135c41e41ad84ba00e414080af00be2d4c52b9101258252f415c8a47004a29641ec81ac8503097401c8281145213cc905428184ba588401c80af14ae2d4c27a920a84bb02bc230845b04ba13e427984ed255a0a5212ec461015e00e4514828109ea4ab427a84ef08b602bc01c825d09ae3e047be8f850fd63dda14ac03909ae09d2057c0af1d66118436c84f908b600e4a4892ad09da0a5214bd04913810a56043827485032d4c52b425f8072094e4c481f5004907b601c8f808193166c0f640879876021c0644201941a0dfc55241c59f0636dc7ba8f790bc234620c4c18908ed064601c8db6829708ac177814a829b197c019841b065223cc0988533215622b40ab9187109e07143b481850256094c543414b8eda47dc38c40ed831e3a1a01ecac508c200f4057c6d909e6567201ec45d007a2cb4b10846101da02bc32a8e3f03f103b62308b2d0caa31c45ee403d965a00f4b10846108ba10dc95b825f158a14ec32a8c71052a022407684a3050208047b981ad0322298a076cb2d2c42118422e803d086e097c562853b052a0a24109821701da1b6489a814d12aa13b4346904d0e9103b601e80ed165a5884230845d086e097c562853b052a0a5c276814b1ba10a5e562820d08262cb4b10846108ba00f421b825f0caa4adc14b84f30ad90a5e8188b2b1b010a5632a92b709f213bc36c90311b020804595924b09450a0624f86310945097ea80907309aa58aa0dbc0391f2506b67b986cb1f25022e04583d0829b526470640af9fda1b2c8114001836e44ac0d680af1b7e000473f814d1f7606dc2768fb3026613cc7da826f1db2014414a81cd054e097a0d6c1b7281e02bc0db80011cfe05347dd84f31f6a3dec0d6959d050102be0db826f08ba0a240a68fbb036e13b47d98fa30a0e000473f813309e63ed47db85a91db2582491788630cd621843c5833d111622dc26584c90af2149c294937f1f5a1af49cb80af0a62269464a801d22ad06de23480011cfe3e6c01a814d1f763edc2cd85ab27ba3dec0f694131db1053633c80011cfe06dc895814d1b7e0a5c1438fb704fa3b6214bc0011cfe19e47bd86c5065e3a4a0a6c001158a05320dbc0011cfe3e6c01a846900763edc36081df02ae21447b488b9052e024c76c801920e9000600085ad220a09bc15982ab1db20eec7dc81b71f7613bc27a8fb31f6a19749fc88e1117241d47db42b3836e574a155c0010b5a06dc7dd83bb1f7231cc7bd86c50db22dbc1968f8d055e3cc427784f5055500060008468836f06dc27c8f9a836f0004215846880033edcb118f7b036e467c13782891db20acc7cd93a9116e41dc15b80011a060cf419f90611ed10adeb118f7b036e467c1448ed91f6e0acc7cd93a9117e)) (q (ReplayFast.packedGroup 6 0x1ec5d782ab24aa2ed205fc3f50072036c0868111094e4b0401281a1023a05fc4048827017d042e5be800f02da0dc456f830d0172042c591827b021b1eec3db882721e202fa085c0b9002e2ee4186800f044e01840478bb315be00e408587bb0f721efc47587d911b606945af410b861a00e4085810d01ba129c03d8bae853706845be83f5061a226408191cb01ba11ac6278bae832f05b41868227029e065c5dc8b5f0faa23bc3e988d70f9e1f640478bb3007206960a380251e4a4b8c9608bb5176e129c1c041a3834606945c98bb30e02511a10ec08725ad00c60c281550062040a0b8c1710f1906ae2f1809d0056020c3c6879f0f4642343f68f51060e0a6a023c0470efe51fc408925f07224e1c1048b5f043a06ac1e08703060508761c8938728fe1dfc408925f041206aca9b40478efe1b4c356947f1022497c6a68391270e082494689d7043a54dc92f83c1008d0876946962d2031011e023873504390e462af89d886ff0ae411f891d01a9011e277804724be4f3a17acdc90662362a16fc3c907aa0dfc50142c5abba0c8a13dc2df05890946360858e83ab00d417a411f823e07520bac67902e9012e2af804a8443157c86c403784f600da002c6a50009013601c804c82bf167412840bf85be057a018c031017d073611087da80c301841864153839a054a1c7c37f131503be03980ee81831b6451480c08717395471a4387a20e00645058c650b6e366c0c78e58870b1b9c065415182a2097a01fc6d324be51fc357803e87070a7caa94381870a1734535874b22cd01a680c806908c90b2e1de8e84812b51fc92f809483ab075416540d183aa0342170c1d505c107e60ea81f884d70754135437783aa35fa08ac1d5022901360ea804c842b075410a436d83aa2b3a0e8c1d503a1017e0ea805e837707540dd436b83aa0e0a1b4c1d522d10d960ea8ad280b7075402d436383aa57da1adc1d519150d660ea898c86af0754646435383aa258a1a6c1d526f903560ea80d481eb075407a434b83aa263a1a4c1d513510d1e0ea899e868307544b9433f83aa278a19ac1d513610cbe0ea8970864707544fe430f83aa260a186c1d513a10a064f281d5897a440425e920b167e0a04b1084bd234a0752140c28106190a2e1f9830e82d34b2429f4159806a05643e3885528b244447e4403d807a02247698f931ee63e1c01a80c881cf28a40b480e7034d05a60b4828b006a0c8c001428b80320a2c7428edf1f9642247b6428b81920a2c77142a194521b64150432b883646342184329807236e20ccc14f030a0662192cfc91f961c347e143239cb23a14a328e72863b19047fe43178066581205bc4b3016d096e2af92ec83df157c1604093850e024a0ccc0b901f207bc0cc8116844b08fc120825b04490c3e0cf8116861b588425e846886170fbc3818088822754ec089430995ee003a181c0391a550c0601c82ff96a6003a17cd275191d0bd61928794818b49b406242f184f61c42175c2eb0715033e0078155004902ce8038f7f0c86402200dc5350166121424a8497019e006c010809481db03b46e342ed8bb6301a09cc139234d0ba632e841885cf13e436c42e5813a49aca2842e3808a5082128c32904a10b86381831510550b762d693dd03590526a9a814919290b6eb06832f064639ca16cca691d550b5614f94a084ef0074ab2941e84032a2413b838704010b46a0f89a505a10b4e34c87030cce0f02071c04501c50b466078a2a858f187c16342cb91f60002162c22705890b1e3b7864c858b036c7a442b7825a10ba159c51b001d0aae254910a8543006457742958b56568213fd289245d09e63578f6a84c726dc6e2425d8d5619da124c7bd023907464be81d112dd091602b828d234508ce8cc88590f6a072469e800d232d089693b82a104490756b1081d4840718844c241fd8ec20c346ad84d323e1024e0498013270907de1cb8eb281e703cc33741e3811e2ba20edc30f295a472a0dccb6f17322dbc48b8bc68337129c08f4183866239ca032c0651a5505d60328329011105a67ce8e791f423b5484d8f6682bb1bfc38e414787b63d12079c0f31d1504be3b98248803b0074a0f4123844207f207bc77312d502fe04d812e80b706f402d40a3883a121a04ac18301ad02460158352810b088c777407ba56e41bc04a404389664b02007c00f06ce468c0078367008601c675980868087135c00740238cf21dac011400f945e01c401c800f14b20214012807b148e487c424883f0fbe0f640218b3f29ea25b4491848d08964fc45288543033602442a78a5319a206848e480a3017a036409140a3a43e212441f8cd1034247244ab80bd02ea048a048c543010a00940078a5900f6291c1ec8043167e53d401c920d014501c601c800f14b20214012807b148e487c42488790f7e0f640218b3f29ea25b435e8ddb14aa1dac5278d7f00e23c6406e8427278e50ac05e86010876457c9ff8b2080f7447c021800f14b228bc956823707c2290c2a78a5321ce28e496a8a51004e3532021ca57010a00940078a591bb6295401c80432202291c90f8849107e02fc03d8a4f089603dc2b5856d0ea21d54104820d028e1284251846b089a472c529853d08fa0b1c26c8437124e05742e68469012228520aec039001e2964523921f14ae294434f884511d6459cb1840f7810a) (ReplayFast.packedGroup 6 0x1dc7e48f9f28a6214445c858f1dc2024c7b780478cbe3f2403b8f9f28a6214445c858f10aa233c427908d2b46001c02f8e2300561a1433f83271f2a0abc79a8a9b013a0414050807d008d028686f85d70af61dac402829880ef001c02f8e231f9201dc7c1940f00963b847e682f1015a073a03bc3670359001e7e480c5021e568c0848f9f0836042c7438dc7005a46644279077000e3dbc0498ee1003208e4028960527024fa408092e9067a036c711818b021a0ac40f5878901423cd2003c10f02123e7c7438dc7000e3f3466c813503aa388c15c8f94800f043cad181091f3e3a1c8cc884f0f16031420d810b1b8e00b4003826f003201dc14a80931c46073c7b7823d02621e248fa809f1e6a3ebc6448102800f043cad181091f3e3a1c8cc88590f52371c00395891dc1001e085810f2b4604247cf8e87233221643da87a91b8e00b4143941d1c4603b49a78083000e3ea40048fc51a7a3e5415784e9120103160878f9f02163a1c08e8093050e3dbc0628e23052a0ae47e681d51f2903160848dc7021e568c7cf8e87233221643da8123013a3cd415780c503923e5209ac1d50299048e74381091b8e00b4061411d821e568c0848f9f1b8e3b8400c949a821f042c74381091b8e012ca078fc91f9a09f4770410d826604c47df90cf1edd03b608480ec821704247438dc71f060634007410985ba3e7c743803500ae588c7c182891dc203260648fc88207027c7d793891f5104062db80f902020414015805104723364ad18f9f0836437c47a8ffd12921dbc4279077270209540b691a111aa236c413811706f604d49c940ad80e644ac147845b015903862bd953881b34abc39940d7878e07cc15a40d38b16161494b40bf81b20442056cfa904de0a1c0258ee11f9a1664360827d02f23a1c2778fbe815337dc6d7400b8b6e002a036c6930721018e424884110f243c45a390c701c1018605580d480b7063c0c8804f056e57b2027c1ad00723dd2023c6c116864f2c292403f801e009e013803f25c6563a01fc025061a00fc5d780dd004e2ec40b7800515be01f4113803900ae2ffc023805b0f761edc02787d1020635f478382b903820ca202dc30d000a2b7c03e8039007e2ebc11382ab01a6442a027c2270f761edc3e88103037e3c1a023c00506f900fe186800515be01f401c84b304b62ed42af803f0c6a047c02b8262807f0c340138bb1000a2b7c28d8bb7096611fc01293f102de01f4036846b06fa0a9c2a78bb91766472c44e87d1009d00160028bb7004e0acc5d840058efe00fc2c1858b2a8e1a4c3e190d3004a0c34007822717722d7c33c83670d5a16340138bb103ee2df4354817707ea252c4a680391bb62ed41f6805b1766153c409959d27e2082410684a7175e412c06e861f1646001402386df0dce035c0b48b930c0e5004a9740478c3e03c42a081e7040e21e40ce85970bfe48a201fd2e3061a00fc6ed800f1646036c0fb802516fa2d7c15383ed056a011c2a18060808f0a9c5dc802516be055402393870cf2154434a820900b62ecc6f680632b7a13c4185406183f6153c0d4403f8cae2ed40138bb103ee2df4354817707ea1dfc186806108763d3c14f8b93015220a40568baf007e187ca15869310ee2ee41f68384815b07dc5be802717624a54123821c81532e4c3bf830d00721f7c43c942b175e2b842598543000211fc012811506c20214145406183ee2df405481ad06ce2d7c21b80ad105201845d784b3256d02b60138bb125ae49a4a98824705f60e0c5c94061861a03740138bb1001e4b8c01282270cae2ed40fb8b7d02ee0fd443c81170df211ac03040a98cae2ed40138bb103ee2df40bb83f5061a00e42318465094e12cc0398baf001e037411381110f6e21cc08186f908d6018403dd2e3004901860fb819f03422e4c5d991d505a9013e0e68b5e804f013c85384c1253e10ec2258baf004e0094186808f002e2ecc5dc8921113e21dca15810a804f4b8c5db800f061a3c945da802715be2efc0864027809e4a7c96090d30eaa1d442ad82310302157c0138f3f08a6140c0b28615021202b41208b28809f252c4a6830d00722df403080a91646036c05f81bd0aba08c40278bb9044e05b42259141175e0dac1f68623023a2edc51586a1045e0934047807b17661edc372810f0222076404d802b03464f0a08ed2e3017d042e6ed8bb481a7066c5da40bf802e023c0128bb303421cd418680a91646036c08540a996fa04743bf8bb70ef22ee43b380610cae02fc5da82c30a0a112c5d7836b02fe187c350826f07ea0c343728259032a02a443b882701a650ac01294d5259a013a069c30d01ba0fd44a5894d0072048c0d082ab021e034c0f2802b017605cc0b8411d823a05fe0478bb2823b112c8698025061a2ebc06e85270342005c39a802502172df45af82b503f6003a05fc7b700f60094007808f1766068409187b716fa0fd4186816d02060374086407b811e2ecc5da8b7d07ea4b8c2ae8bb717720fb435086e500ce187c086406196fa0c3456f808f1766003c0308371044e05b400b8197021602fc591807b0f761edc413811d10662ee45d9802505360a4414f92111725047697190d31de22edc3aa82132a1a4b2a03dc00f15be0dc41868b7d02da023c0308227176602fc591803900f6129c885810d88962eba03dc30d0072))) (q (q (ReplayFast.packedGroup 6 0x9840328f970abe024c17d8ee30052001c7e580031f4200d42db859b1c4a10c40e493ab2c0a213c42985ed0c7641dc7a88009001a0264a1c8d03059a201c4e7815880b301642af800680b3018417d82af078e00447d08fcb0b36000c0148f370bc63e8401a8e2500b2027485993af0bda1b9c0e592df20da44c2030c2af1e6e08ec0088fa11f96166c00180350386157c00385e30052389402c809d21664ebc18285ed0ed618ec19581cb036901667d084351c4901560088fa11f96166c00180350032015403281c305720aec19081311c4a001c7c28431109e423403f8dc9055e001c7128431109e106c79b81d71535015600c8fcb00223e8404982611f0a0ae415d82831c4a001c6e484311ff6213c15782c3211a18da008c00305ba37240168029225609bc7e5855f0022001c0c78d3922be3eac02a8ee3281e1b64197845b01dd01562db80510ce61752008ca29158a503c6e480611f96000c00c805114761e7c83b9381067a157c003802d1a72063c8ae8641000208e40088029219e38947e08421026601743c691f51f56027c79b8c891f6100460308019059628a435e855f000e34e4b0b80650d820f1c0e186c700220ae4562844f1b920abc0158051031e457479b8a3b0c761e7c846907726624e041d781e0802300a440781c30262113c008828d1b92014487e40119bb600d40ef88590abe001c18e8cdd00aa00441b640559baa015c6e44011806a106c11c8155044606fc05d92e90022015405f8059049101fe0498ffb055e0b0ca288f37194a057c793406195ca3b8a020cdbd1b16366c6e493831b8100a601482b9008201fc98782b10aba0d5c364834d00c200e41ab834d00be56842c1858704d20c6c00c806515a101fe014855d00fe0d34030407f857200a42ae82b100820af402f80b906ae1b2403f911f06c101fe0448ddb03e6157488f8025001e00140aa8b6d066a2c045b7905b0ede47b2030c02905620104aae9053280900a601c805f057200a401bd11f056a0f342ad8231252500a603f82bd000e00dc014824105620ae402f80b901123cac7c385e3006a42cc888884f10b6447c00280611f16314c668808b0049018615c805f008202dc030408b8ab64b8ca96407f808201fc960806080ff0af401b82b900be4b0403f911f056901fe00380891f0e3e2c01a8c712761011e57b8088806f00e416e80290562010415c82bd00be447c01b845b008e022c06a81f104ce4b848338eff00fe28ac27682748117011c01b803905ba00a4120845b0562010415c82bd00be008406680a701161af40fb877f012a497caa3947f06d1025688f84ed20be33ac185870315ee3e3c7c484231ec9022e88f807f09da54d467582d3046a0c2a03fc4ff04ae272403f839f00ca3cfc51a8b6e808f00dc22d82b9223e00e4020805f09e6139c2ad85690ace0d3406a8357042a02544e4940f073e0d44b1d930d0e0500de6ed82b9223e00e416e802904820ac4020805f00024b0406a80a7006e15ac2b984f309ce082c02383c3244a1d6ca4e80a524be07e2023c30b0e060c2201bcddb0082035401c800105ba00a415c805f0eaa0dfc052830b0e062bdc1bb402980720a5415c82bd00be001c014804704c2024c00c9623006e022c3878af0811702240db8ed304fa0ca201bc2b900be0984b11805f22563e8415c826101263b8c7e58f972b42161c2ca82f528a606cc01b833d122a0d3418c4047a2560a54014808b057a001c158805f012e000c3878046812f0a54014808b057a001c158809701423e8401a911110a6231c427908d0b3e3cdc0558fb126ee156c01240ab8082156c03040a1808200a415e8007052a022c38780c501420ae415880ad019a02ac6ed80070e1e3cb42ce80970a8602e47cc911f17720fb4012899920f902b606a81bd01590316049801915a902b67ba86c50d06239c3e4815b031a015c6dd40a180520af414a808b000e1c3c524857f0a65025e02f850281170ae40db912b057258e47cb805f01123e1c01a82650032024c1798f7280530af4003829505620ae402f912b2b4221f42c28a4500ca14042818029190a00d40ef884f211a022c7cb963902ae3d92045c8ff1e6e070c9f18fb080cb34ac0328183038501de81a835c808f39e4733859f085a42c4ad94007808e371c5348ee1008e371c16e800700be388c7cf80332c4603247c14047800e022c27c8007011616ac0238fc900ee31cc3658f8281170584023407780323b84003805f1c463f247cf95a30202526a023c00700be388c01580451f92336403b8f9f2b46514c427885510a2423446788b901423e0c14186f521be4c742eb8ee10af615f42d985b11f5201bc0458fcd008e3dbca1080ad012e3cd433f876b018a041440282070dce0a72062c24f144d011e04580471f9902b60458fcd000e017c711802b00ee3e7c7e480a11f060a0c86f857d055e3e54196937081173f2403b8f9f01423e0c37a8ee128a6214445c8283263a3ea4037800700be388c01590df0b6216cc2bd85d7109e04ac846804519b213c47df847b039e041404582af1f2a02b47b7813f2c164f82056c31f16de04e472e83ab16be1dcc103408b800e16ac02f8e23008a3cd404e829922860b0c1d38c8f05f24f84249808a814301dc7cf800700be388c01580451f9202847e6919f283609bcb028ee08143) (ReplayFast.packedGroup 6 0xa403c8ef31c624c9c03f82af1e7901de7e98ee51fa23d8c2db824a80d700845b9803d009e504c01486bd007200ee00c8f811da20c5c70a401d80ee00f401480210b562dcc16e803b0abe19aca099061192a069c1d383150156007489a806b084a45bc1f2808680d7008400e8b73262244d435e855f007a01dc830805b10a222e482f826f192a013c2d582af062616bc8a681ec803b008403b8c950b56157ca9a801d0dee01aa03bc02116e600f401485ab05ba00ec2af80770cd64c44a09808d044a2c9c05580972a6a0074064855d05823dcc8458360812f00a44aa80ad0416085c16081b1273a0e9c1f281a722de021e04d80b702aa026203bc02116e60b640108b730b5629a41ae8c0f04163a0c4d2403d812e00f435e8029004216ac5b982dd0076157c9889535003a0234ab282c11456422c2ac9580807b00a401085ab16e600ec2af80972622504c04680ab010e54d45b78077145600742ae82c127720804845803d05be2ea2056c9552116050c9ef94e4810f021c0108b731d65021e0108b73010e02ae2d58d1304ee253c0a44097804200ec98782450512008404b869309ad025e01085ab16e60b44755808680ef025c1128a2a80b7013c5e19199034d008616e803b00ee008402b808d00b64fbc17182a521ee156c27d405b80ee588c15780390181008603b82af01560b74014805714d2588c36c80f301822dbc818838b015a04b40108411254a0324a3d82851456072402d80cc815b0abcb1180c101e6015c5349629048a026a055c07705ba00ec4bc8057011a582ca724077ac4601dc16e80290076157c0558501219e015c5348241164e17d41a140ab815601dc16e803b0e4a4fba03bc0390156157c05c80ad2c461b6401482dd007629a400c82a1048201dc05f80d501a20f8451540d1a346034206ac019009e3b44b178f8081a328ac1f7804f1f023e143828204817f00a40de822d1456331203bc343215e0d7c9528077181e1d4c3af9137090207a407540b9ac4602e453480bf05ba039a05fc2db000502e605696230076015c14482410db2520c122809680f3190c03c40adac46090a055c02903dd01fe7188233036d0046323801080f303449d740618aba2f82013d2e30aba2f8400780270aba017e28d8bd8804f018497192ab00721574225802700fe29341a08a6714be02e43b98d2f1e3210ec1ba929f147d009e22580390aba01849718027017e01e4191805f015a2fac6978f1908760dcc94f8b90804f4aac01340798896157403082810aba4b8c05f8039071a02ac78c8bd080c34b8c95580390aba06f406a855f000e2f8401f800f050201840218229071a01f4496807917a202ac422884101ba083c7638001104e43c413985cb1df248b428d8bd929aa3cfc9668b8c81ab01cc97192ab0aba2f8401f800f050201841c6804317a24bac10740d18af65112006c325001903362af81a7009e2f0c5c040c99bb60342063cddb05c103166ed8aec817f376c09740b99bb60dda026cddb009902de6ed81d0816b376c1f640ad9bb60b12055cddb1689029e6ed8364814b376caed40a19bb6126204dcddb06b102666ed8352812f376c2ab40959bb60c3a049cddb166902466ed8bdc8117376c5b6407f9bb62992030cddb17bd017e6ed8bee80bb017cb11805c80bf376c02f919f00c201fc0908399022a13c40228167027a13dc9f9814f0cf20d9c04582bf007200941f68005001e0ad41ad884510420e3c5b88fe116d5022e27b806100fe4fc4090407f80be13dc022928d0b56059c09d84f900c2506cb11807f255a10fa03fcd47202901861d6805f251a005c27b8693008a506c02f84590b824ab44ad405f82ca13c427b84f90aba588ca0d85ab25c608c49568121073e10fc853821100d1017627c846480b3503c0d6405189f20bfa006c0290abe001c69c8fcb1c423714015800d1d0a01447e181cb1df23ccc15781f50e72054c0db4051801a3a140d6940f1dbe00646e280291c42014424584e71f7a017422d8fa680a306b4a078edf00a200a4710802b1f96157c00384e71f7a10840998e2d036e4e541578f32801b13d47e581ad09de3ef47e1855f000e00a4710940f1dbe006402c8f6d1a1200347d340598cba371401582fb001a3e9c91785070b7609fc3c0886510c203940c987b5119e04dc98193f901f207aa02acfcb0e1e06da008c641000d003627c805f05ba157c22d8007000206b4a07800d1c4a37247e580e91dc5003602f84ef09ea13e42af81ad281e0064003800d1c6e387c70e8e211c0a41d438682e8801b13d42af81ad281e116c000800705ba00346e18fc301d23b72006c45b0abe001c16e870d001a122ca5e8280801b13bc2af81ad281e116c000800705ba00343208dc101223b6a006c6c10e1a13e469c865d0cfe238445c81ad281e116c00c8cc10001002600383c70006098403281750e1e0cc40498e5900323a1400482dd05820bd40068dfb00a20b746b585b70b3a004430488c31196231483b87a70f6622e42c792af27d2020c063809b2a9a036c11381ea8023176c2f08e7d016a00948d482528013000c19883c704c23a1403280931cb216dc00c8e1905960022006c007000601944c482f50b3a0cc40498dfb1cb235ac74285b701d2000416580190012139c740845b02f25792004d0df1cf1000e008805500b2)) (q (ReplayFast.packedGroup 6 0x150cace892f018a12cc01e806680e3005c2d2406b802e169400b8af1004a018c002834b018a00fc00782290072471442090f1223608ec42487df01b618843bf86bd00ce150c2a78aeb03a6061c4ab4067818a24c411491c50ad62b84253807d15cd018e1a580630ab60314007803f15de0e34031892d108e235c42090f110921efc00b91b328861d4425384b300ce0b0c4a08af1007e0314496884711ae212443c87bf10820e341148833018a00fc1778773126224bc5738ef715ba037430f86f9055601cc3258d35035e027c2f085cb00f21a748ec922880cf06f401f82ef0ee6001488d91a12432009c300809d074a17b48958f7480c7005c578800f007e2bbc01280c5125a211c46b82ef0ee6019c0538ae70c3e01cc0318aeb0a36078a033c44b2ba9018e42188e510820fc437280671e11015e564800480871e2c846884121e248b44248879108a209c91980632a621fea002c005255201da002c04300ae00145634043807201ac0128071166e0d1c118808d00e2003ca758093163621243df8845104208a401183f1011e19f402192c10ab6129c5978d352216066419d408f802e2ce2046c01700460f5c59c406b80e22cdc00b800f00460f5403894eb01262c6c42488790f7e08a428d808d069224fc5a0844b167a12a469a84772856442c9e380bb017a01aa046c00f0046146c1368b31011e2cca03ec08d134101c603e81f3167201c40118093068e0bbc11583d7238a21243ef92e3001e00940a38b3280e34b8c049834705de08ac03e81f30802044c8e2807d03e601c2045c08d00e501f61e3801701261dcc59c834700724cb4971802500e22ccc2a2877300724cb442487df004a074c067802280e3015c56381f7161624dc49a834716721af4049854f001e56749f88373094e01c45974077801e2c6403b801b002e2d241a4822700ae2b1c9558a832346008c0cf8393162a0bf40f580dd220212cc59e407780362cdc58c8057158e4aac8d1802307260dbc539826d0a362c3c0478b0c80af09bc02b8ac700362cdc0078093068e146c5df8b3108962cba02bc057001e00e403b8093007e0d1c1158ac701ee01f442487bf05562b1c1a3807d007e00e41c4801707e22ce40128b2f07b212cc2258329023e2cc415c816f1afa03f40924077812600fc1a3822b158e00e400780f700fa21243df82ab165e12cc225847f1662146c59b40738c3e41ea038c08d278d01ae0b580a280b70bdc2a8405387ae008a026c0c50ede088c33e83db019e53da011c08b00462d7c00d8b6f009a0cd42598b6700a62b445df800e80a7013419a807100a6008c5af92ad0a9e2dac0d086e509662d9c30f80dd0446006c5b78769001e468c0ec8393169d014e0118b5f0f0e434c012404d80ee008e011808b0ee60cd4177800f00a6100400b8fff265a03dca7583730b4a07dc1a2402380a60094424805b001e008ca758b6f10f2210419a808b00a608ac1f88401128625140358b67009a037469a942b00e601d421d80310a36119c2328b691e7e10e40bd8167050901ae011806a80e3005c5b8405b8802005c02982b48047100400b8053056a005c5b88053004a1dfc35e884311ca212441f884101161dcc19a82ef00b60fc44a1894500e22dac372854502964a0449090d50046197420a89a10c36237a038c08b00b6153c9f8807116cd019e35f806680a7010c0138b6701322dbc3b68097037a0cd411580dd0116016c177861f1a6a4cb41758849108e1efc43c88d705564734a1582c70056014c6508c2d0b6a1eac3c5946c813311fc2538b67011601c635e840101320d9c0384097878e100400b80970799026619a82ef0eda3ffc9e38f1912862514007807d0119025e118855b00524552046c0dd0c3e1dcc177822b07e2212442088470f7e21e446b82ab0922192c03a85b50c0217fc60385d50dc222dc033878b0d46111a043c01d051d02168c98b8503b901fe34b868f2095007e310822b0ee6102c101801f1082165c10c8f4a80f33ffc42488790df2178401593c7041e16d4029859701ba210441982e5138a205c0d5816b12ae11da02dc335094e016c03bd10116bd016e02d84a916ce01ae225963080b7265417784010952129c00b959d0a86003c5b88b67004a035c225921f16d221240b787df010a255c2a78b6a80b30fac0f9401b846e1e1c872823710264e1c3c39101073252ec00d92e3072a157c1b3801700b213cc21b8d4d28fe22aca8b815d028a0064b194059846e4e1c3c3839925c601640dd84f7251a22ac6a6901880b30e6402b800f073200e41ca86bd08ca41bc1c3404fa5c653e201ec61f15cd00d601482c0802f00d4349951d09ae3a0c10f951d002e0eb401a86930aba1c14012803f004221243df800f00720b5c1b180a503120aaa01ac55f0ab21de439886f1066e52f400b84e508b610dc02c8354804300e45ab89870121007600e803500422dcc01e806b09e255ec0d3855d019d00d6010803509e2007601c8021262209bca09855f007a00745b9804f0052001c7b18e151da23e047be8033063a0004684845f1eed00d60358b6f0abe00845b9803d009e2f0c988826f2826007401481a700b6213c428908d110a22e403b8131019a465c28d931700f200d47be84e9278901e65e18e331dea4034802925d0392522cabd80b30e5e3fca01ac0351786) (q (ReplayFast.packedGroup 6 0x641a78ab90015000e004801d000211a423280130022000c4d280790f0e049a001c001003a002423280130022027c00c801b0726008c28090cf005200e400c80a70005004e1cc839500362d7400c401180020074004846500220a1c120823f013601f40508013024202c403b401380021404058809680230074004846908ca006c00c8011134a16ac25988b28023008c2af8009003600641d0834f157200e4005c0290abe001c70c8065101e113c0018433055e213c84694511aea399a004c029003a008c005855f00020fac004400d8852083403f822100ad002e2af8023003a00a4005800980720022005c00122560e641c980230abe0f8401c8081000e000c0678025059609ac5f08b8b17461c34abb4001802e002c00686d90d1a54fc000801f23065264022855f003a4c3c23285c50aa2004401080990c2a0aa40264011813a01d413c8072801b005c006800b00ba000400e945f08ca1dfc9718d4d096622aca6e400d80160174967400b8072002c00e82fe801700e400b80010d7a157c00e846500161a4c0068035038e171401b94b8801b005c0058001003a11942af800d050e1af4041400d855e1a3434a86930d9e1b44014801b261e006400985c5013e240414b855100ce13a4094815d06720fba005c029002e00040118501259e000c1378397050e433c0534001802e000417380390002005c27a959d001e00fc1148367002e000427a806d016a10344228821086e157c003805d1a7200a4022802308c2116c006800b078e046c328803518e6058caa2960a801713bc7d2805d24be0d9c0a786bd06660cec11e82fb0cbe09748958c7304de58d400582ed0b25000600b80af002e00040f9855f006a503c02485ad00520074011912b04de0024008804b038e13cc2d781f5018e009c04481b70652116c12595c30ce500462af8023003a00a40008009002e07cca0780490b5a00449718027818e02249cc8c71001e055404a4011802e157c011801d00520004004940f009216b4895826f08b64b8c00b81f30abe031c0448329031e00b2004c00f01560024023400180720f1c1b38023002e003c01f8229080a211441080010cf20e3c03d4001807e003c1148367078e10144228821002e0abca07809300520074011912b072e09bc2af80270002004417d90cf066613fc2ad80ce8023001cb0b844f06f2004407485b70151009e01f800f04521014422882104de1af4253845b004e00ac17d90cf0666063c020402b8006585c1bc800b20ea22dc3c59077088a010c06c40279b7a063c73d402188d21194946805a802f135c00b401f810e00f200bc039002e157c0038023003e00740108045005613c48cf84f709f244a40438f7f004e199c8c180351ee64f3c3899397038900ae014801d0abe06b45148f7508ca00ec0378027006a04647b982e3054a06e2013c029004d0086014802b2a6a05f41578051004100ae01481ad04c2009e1578021998a0b248b7401f8046157c003839f074a0cf4137801d0052402c120805300ba007c013802100561b0400394b90e1e01849e8402b9a723e747108dc51dbe0154216802b216603844274021803a0174013855f000e34e401482af0042023a013cdc91f963b8c0d98fa08043008436080270d820fdc102842d18ca1c1c385885910a615ec2d985b10b6e032c3da88c70c0a366c7028809005e013a013cdbb04323b52010cf9d1c42371476f8f33083600cca4d8e3b0bc6498c8c293f5086a089c85986e7033e009a00fc05d074a090400e839f067a157c003800f09de13d4853803f016a003400f825700be2f8200fc22900422114410805d029e0f1c157833b011e0d8c05286c1003d014e1d28241201600a41cf80532a6a10fca6c821104160214090801d00d1021610884f3287e0212041c387001d014e011855f0052002400183a5047e0904805801d073e0cf4003800f008e00fc05a82af011a282c3608091067e007e32080db003e528a016c329036e0224ae1802d263e020c3d488c1274a014a055c4f304bd029e70c961706f257d44074085aa6a44a427986672a6e094a002c085000901fe03f800481470b0c06940a183fa001204fc2c304e102760838004813703ec00240998586086a04bc4db0009024ead38004811f57ac002408d86220012045c91b000901f68a3800480f30b0c05040779e9e001203ad04b000901ce87c800480e30b0c07a406b85460012033d0970009018e16182ac80b73674471404f809e29ba029cf0304a240ca027c0db01be030a026c6d900b613c485390cc807b006400d4031a49e0012013c3d301b618841fb876b00ea009c405883911fa03c416790d50525009e3ef8117030a162200dc027002e006c57780310ab6153c012834b15e201340114031a55a009e00780c5007e08a40318039069600c4013803d238a211c46b80390d7a031423f892f1262129c259808b15cd00f601f8053004f009c018c01715e2031401f806300d60d2c0128031094e029c84c846b2b3a076c2a78aea806300fc007822900720d2c0388025126224bc06291c510921f7c4228821108201ac1f8803d21c6013c03a80f90062074c2c48aeb15ba0a7ca50802306fa0bec199404f807e003c114806300720d2c06291c510921efc3b9811103fe013c44d403d807e003c0318039069601c4012877f0d7a) (ReplayFast.packedGroup 3 0x192ab0001000e00e80012346000488f8005050e0904001804500024fcc946805d081e0abc071808b00e2126c27a92ac800b000c02280010036059c00c81410b864ab427a9108800700741808001255600e4002855f0002000c1f5803500b20024014801d0046002c1c98241001e00343478e19000e1c1423291072166176c8c989cb0b820542006c77b07d60f8c11080ff00c9002e00d83a100320d3c05188ed00ca018c00a930e800b0004001800b00720012005c287001900162af800100060fac01a806b0062445c10580590012008c00d83a1000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33187 : (runProg 6 (evenMask 217) (s33187,get4 s33187 0) p33187).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 53] [30] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6285 := (m.poolC false [18, 53] [30] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6293 := (m.poolC false [20, 23] [30] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h44 h76 h82 h86 h88 h90 h100 h102 h106 h108 h112 h116
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s33187 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3524,Z7671,(R u1 Z3 1)⟩,⟨(R u15 Z734 15),(R (R Z4907 u76 76) u90 90),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1606,(R Z5974 u88 88),Z1606,Z1606⟩,⟨Z2764,Z6899,Z2764,Z2764⟩⟩,⟨⟨(R Z164 u36 36),Z3694,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z989,Z5100,Z989,Z989⟩,⟨Z1917,Z6166,Z1917,Z1917⟩,⟨Z2987,(R Z7089 u88 88),Z2987,Z2987⟩⟩,⟨⟨Z364,Z3880,Z364,Z364⟩,⟨Z1239,(R (R (R Z5422 u38 38) u90 90) u102 102),Z1239,Z1239⟩,⟨(R (R u106 Z2186 106) u108 108),Z6455,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u127 Z3166 127),(R Z7350 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4763,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1407,Z5606,Z1407,Z1407⟩,⟨(R u49 Z2524 49),Z6720,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3297 127),(R (R Z7509 u88 88) u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3566,Z7710,(R u65 Z28 65)⟩,⟨(R u15 Z759 15),(R Z4955 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6022,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2815 63),(R (R Z6956 u88 88) u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z211 1),Z3739,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u86 Z1052 86),Z5142,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2027 u111 111),Z6290,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u63 Z3025 63),Z7122,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z397,Z4048,Z397,Z397⟩,⟨Z1291,Z5453,Z1291,Z1291⟩,⟨(R u44 (R (R Z2266 u36 36) u42 42) 44),Z6530,(R u44 (R (R Z2266 u36 36) u42 42) 44),(R u44 (R (R Z2266 u36 36) u42 42) 44)⟩,⟨Z3209,(R Z7395 u116 116),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z622 15),Z4807,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z5677 u38 38) u102 102),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2549 49),Z6769,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3352,(R Z7530 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3614,Z7768,(R u82 (R u65 Z67 65) 82)⟩,⟨(R u86 (R u82 Z903 82) 86),(R Z4991 u76 76),(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨(R Z1786 u36 36),Z6075,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2871,Z6994,Z2871,Z2871⟩⟩,⟨⟨(R Z269 u38 38),Z3800,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z5208 u90 90),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2083,(R Z6353 u88 88),Z2083,Z2083⟩,⟨(R u44 Z3085 44),(R Z7171 u116 116),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u65 Z441 65),Z4368,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1349,Z5498,Z1349,Z1349⟩,⟨(R Z2347 u111 111),Z6575,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u63 Z3234 63),(R Z7441 u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z677,Z4836,Z677,Z677⟩,⟨Z1496,Z5744,Z1496,Z1496⟩,⟨(R u113 Z2634 113),(R Z6800 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3399,(R Z7556 u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3647,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z951,(R Z5048 u76 76),Z951,Z951⟩,⟨(R u100 Z1857 100),Z6122,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u49 Z2927 49),(R Z7065 u116 116),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3843,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1189,Z5265,Z1189,Z1189⟩,⟨Z2125,(R Z6399 u88 88),Z2125,Z2125⟩,⟨(R u63 Z3125 63),(R Z7318 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4733 u76 76),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1390,(R Z5539 u90 90),Z1390,Z1390⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6659,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3259 127),Z7488,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z708,(R (R Z4873 u38 38) u102 102),Z708,Z708⟩,⟨(R u86 Z1528 86),(R (R Z5816 u38 38) u102 102),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2706 49),Z6837,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3458,(R Z7615 u116 116),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3540,Z7683,(R u1 Z8 1)⟩,⟨(R u79 Z742 79),(R Z4916 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1629,Z5983,Z1629,Z1629⟩,⟨(R (R Z2778 u22 22) u38 38),Z6930,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z173,Z3701,Z173,Z173⟩,⟨(R u82 Z999 82),(R Z5104 u90 90),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R Z1922 u102 102),Z6242,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2991 u42 42),(R Z7094 u88 88),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z372,Z3884,Z372,Z372⟩,⟨Z1259,Z5432,Z1259,Z1259⟩,⟨(R u44 Z2192 44),Z6470,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z3187,Z7355,Z3187,Z3187⟩⟩,⟨⟨(R u44 Z574 44),Z4769,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1411,(R (R Z5622 u38 38) u102 102),Z1411,Z1411⟩,⟨(R u113 Z2528 113),Z6732,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3317,(R Z7513 u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z35,Z3578,(R Z7720 u116 116),Z35⟩,⟨(R u15 Z764 15),(R Z4965 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6030,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2840 127),Z6971,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3747,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u86 Z1059 86),(R (R Z5157 u38 38) u102 102),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2040,Z6298,Z2040,Z2040⟩,⟨(R u63 Z3037 63),Z7127,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4153 u38 38) u102 102),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1298,Z5461,Z1298,Z1298⟩,⟨Z2300,Z6539,Z2300,Z2300⟩,⟨Z3216,(R Z7399 u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z645 79),Z4812,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1452,Z5705,Z1452,Z1452⟩,⟨(R u113 Z2575 113),(R Z6776 u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3359,(R Z7537 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3618,(R Z7830 u116 116),(R u82 (R u65 Z71 65) 82)⟩,⟨Z922,(R Z5009 u76 76),Z922,Z922⟩,⟨Z1791,(R Z6091 u116 116),Z1791,Z1791⟩,⟨Z2882,(R Z7019 u116 116),Z2882,Z2882⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3814,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1136,Z5219,Z1136,Z1136⟩,⟨(R Z2105 u42 42),(R Z6362 u88 88),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3089,(R Z7304 u116 116),Z3089,Z3089⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4436 u38 38) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1363,Z5508,Z1363,Z1363⟩,⟨(R (R (R Z2370 u38 38) u42 42) u48 48),(R Z6591 u116 116),(R (R (R Z2370 u38 38) u42 42) u48 48),(R (R (R Z2370 u38 38) u42 42) u48 48)⟩,⟨(R u63 Z3239 63),(R Z7450 u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z688,Z4844,Z688,Z688⟩,⟨Z1501,(R (R Z5790 u38 38) u102 102),Z1501,Z1501⟩,⟨Z2652,(R Z6805 u88 88),Z2652,Z2652⟩,⟨Z3418,(R (R Z7564 u88 88) u116 116),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3663,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z966 u81 81),(R Z5059 u90 90),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),Z6131,(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,⟨(R u113 Z2946 113),Z7070,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3854,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1199,(R (R Z5279 u38 38) u102 102),Z1199,Z1199⟩,⟨(R u106 Z2168 106),Z6407,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u63 Z3136 63),(R Z7329 u116 116),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z512,(R Z4739 u76 76),Z512,Z512⟩,⟨Z1395,(R (R (R Z5553 u38 38) u90 90) u102 102),Z1395,Z1395⟩,⟨(R u112 Z2495 112),(R Z6691 u116 116),(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨(R u63 Z3265 63),(R Z7494 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z716,Z4881,Z716,Z716⟩,⟨(R u86 Z1540 86),Z5827,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2727 113),(R Z6866 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3464,Z7632,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3547,Z7687,(R u1 Z18 1)⟩,⟨(R u79 Z747 79),(R Z4924 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1645,Z5991,Z1645,Z1645⟩,⟨(R u86 Z2792 86),Z6944,(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u100 Z183 100),Z3727,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1023,Z5116,Z1023,Z1023⟩,⟨Z2002,Z6255,Z2002,Z2002⟩,⟨Z3002,Z7108,Z3002,Z3002⟩⟩,⟨⟨Z378,Z3991,Z378,Z378⟩,⟨Z1277,Z5440,Z1277,Z1277⟩,⟨(R (R Z2236 u108 108) u111 111),Z6491,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3196,Z7368,Z3196,Z3196⟩⟩,⟨⟨(R u44 Z581 44),Z4781,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1418,Z5652,Z1418,Z1418⟩,⟨(R u113 Z2537 113),Z6744,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3321,(R Z7518 u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3586,(R Z7731 u116 116),(R u1 Z40 1)⟩,⟨(R u112 (R u79 Z788 79) 112),(R (R Z4976 u76 76) u90 90),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6046 u88 88),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u127 Z2849 127),(R Z6979 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3767,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R (R Z5163 u38 38) u102 102),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨(R (R (R Z2056 u36 36) u38 38) u48 48),Z6311,(R (R (R Z2056 u36 36) u38 38) u48 48),(R (R (R Z2056 u36 36) u38 38) u48 48)⟩,⟨(R u127 Z3051 127),Z7150,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4219 u38 38) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1307,(R (R Z5475 u38 38) u102 102),Z1307,Z1307⟩,⟨Z2321,Z6547,Z2321,Z2321⟩,⟨Z3224,(R Z7404 u88 88),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4817 u38 38) u90 90) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1468,(R (R Z5719 u38 38) u102 102),Z1468,Z1468⟩,⟨(R u49 Z2595 49),(R Z6790 u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3376,(R Z7545 u88 88),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3633,(R Z7849 u116 116),(R u1 Z91 1)⟩,⟨Z937,(R (R (R Z5023 u38 38) u76 76) u102 102),Z937,Z937⟩,⟨(R u100 Z1799 100),Z6099,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2888,Z7032,Z2888,Z2888⟩⟩,⟨⟨(R u86 Z287 86),Z3826,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1168,(R (R (R Z5226 u38 38) u90 90) u102 102),Z1168,Z1168⟩,⟨(R u106 Z2110 106),(R Z6378 u88 88),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3110,(R Z7308 u88 88),Z3110,Z3110⟩⟩,⟨⟨Z460,Z4544,Z460,Z460⟩,⟨Z1370,(R Z5518 u90 90),Z1370,Z1370⟩,⟨(R u112 Z2377 112),(R Z6618 u116 116),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u127 Z3248 127),Z7467,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z692,(R (R Z4850 u38 38) u102 102),Z692,Z692⟩,⟨Z1507,(R (R Z5795 u38 38) u102 102),Z1507,Z1507⟩,⟨Z2669,Z6818,Z2669,Z2669⟩,⟨Z3434,(R Z7575 u116 116),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z139,Z3670,Z139,Z139⟩,⟨Z975,(R Z5088 u90 90),Z975,Z975⟩,⟨(R Z1892 u38 38),Z6143,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2955 113),Z7081,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3864,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1203 u22 22),(R (R Z5284 u38 38) u102 102),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u106 Z2172 106),(R Z6438 u116 116),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3151 127),Z7336,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4749 u76 76),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1399,(R (R (R Z5558 u38 38) u90 90) u102 102),Z1399,Z1399⟩,⟨(R u112 (R Z2504 u111 111) 112),(R Z6706 u116 116),(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,⟨(R u63 Z3271 63),(R Z7500 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z720,Z4893,Z720,Z720⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5954,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2738 113),(R Z6878 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3500,(R Z7640 u116 116),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3557,Z7697,(R u65 Z23 65)⟩,⟨(R u79 Z752 79),(R Z4935 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1657 u88 88),Z6015,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2806,(R Z6949 u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z195 1),Z3733,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1046 u22 22),(R (R Z5129 u38 38) u102 102),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2009,(R Z6283 u116 116),Z2009,Z2009⟩,⟨(R Z3013 u90 90),Z7118,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z386,(R (R Z4016 u38 38) u102 102),Z386,Z386⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z5445 u38 38) u102 102),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R Z2241 u111 111),Z6510,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3200,Z7382,Z3200,Z3200⟩⟩,⟨⟨Z618,Z4800,Z618,Z618⟩,⟨Z1438,Z5661,Z1438,Z1438⟩,⟨(R u49 Z2543 49),Z6764,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3326,(R Z7523 u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3595,(R Z7751 u116 116),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4982 u38 38) u76 76) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u106 (R u100 Z1753 100) 106),Z6058,(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,⟨Z2859,Z6985,Z2859,Z2859⟩⟩,⟨⟨Z247,Z3794,Z247,Z247⟩,⟨(R u86 (R u82 Z1119 82) 86),Z5180,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨(R u112 Z2065 112),Z6342,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u127 Z3062 127),Z7162,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4336 u38 38) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1313 u18 18),(R (R Z5480 u38 38) u102 102),(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨(R Z2342 u111 111),Z6562,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3228,Z7422,Z3228,Z3228⟩⟩,⟨⟨(R u79 Z660 79),Z4827,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1478,(R (R Z5724 u38 38) u102 102),Z1478,Z1478⟩,⟨(R u49 Z2609 49),(R Z6795 u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3393,(R Z7550 u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3641,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z943,(R (R (R Z5028 u38 38) u76 76) u102 102),Z943,Z943⟩,⟨Z1817,(R Z6114 u88 88),Z1817,Z1817⟩,⟨(R (R Z2911 u88 88) u116 116),(R Z7054 u88 88),(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨(R u15 Z305 15),Z3830,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1180 u88 88),(R (R Z5238 u38 38) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u106 Z2116 106),(R Z6393 u88 88),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7313 u88 88),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4604 u38 38) u102 102),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1381,(R (R (R Z5523 u38 38) u90 90) u102 102),Z1381,Z1381⟩,⟨(R u112 (R u106 Z2386 106) 112),Z6639,(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,⟨(R u127 Z3253 127),Z7477,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z702,Z4858,Z702,Z702⟩,⟨Z1516,(R (R Z5806 u38 38) u102 102),Z1516,Z1516⟩,⟨(R Z2673 u36 36),Z6830,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3452,Z7584,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z152,Z3686,Z152,Z152⟩,⟨Z979,(R (R Z5093 u38 38) u102 102),Z979,Z979⟩,⟨Z1897,(R Z6158 u116 116),Z1897,Z1897⟩,⟨Z2965,(R Z7085 u88 88),Z2965,Z2965⟩⟩,⟨⟨Z354,Z3874,Z354,Z354⟩,⟨(R Z1208 u22 22),Z5311,(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨(R u106 Z2182 106),Z6447,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3162 127),Z7343,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4755,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1403,(R Z5585 u90 90),Z1403,Z1403⟩,⟨(R u49 Z2511 49),Z6713,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R Z7504 u88 88),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4901,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5967,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2745 113),Z6883,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3510,(R Z7649 u116 116),Z3510,Z3510⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3525,(R Z7675 u116 116),(R u1 Z4 1)⟩,⟨(R u15 Z735 15),(R Z4909 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1617,(R Z5975 u88 88),Z1617,Z1617⟩,⟨(R Z2775 u22 22),Z6900,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R Z165 u36 36),Z3696,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z990,Z5101,Z990,Z990⟩,⟨(R Z1918 u102 102),Z6167,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2988 u42 42),(R Z7091 u88 88),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z365,Z3881,Z365,Z365⟩,⟨Z1241,(R Z5428 u90 90),Z1241,Z1241⟩,⟨(R (R u106 Z2188 106) u108 108),Z6458,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨Z3175,Z7351,Z3175,Z3175⟩⟩,⟨⟨(R Z562 u76 76),Z4765,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1408,Z5607,Z1408,Z1408⟩,⟨(R u113 Z2525 113),Z6727,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 (R u112 Z3298 112) 127),(R Z7510 u88 88),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3572,(R Z7715 u116 116),(R u65 Z30 65)⟩,⟨(R u15 Z760 15),(R (R (R Z4957 u38 38) u76 76) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6023,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 Z2826 63),(R Z6957 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3742,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u86 Z1053 86),Z5145,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2028 u111 111),Z6291,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u63 Z3030 63),Z7124,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R Z400 u88 88),(R (R (R Z4085 u38 38) u76 76) u102 102),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1292,(R (R Z5455 u38 38) u102 102),Z1292,Z1292⟩,⟨(R (R u44 (R Z2267 u36 36) 44) u48 48),Z6534,(R (R u44 (R Z2267 u36 36) 44) u48 48),(R (R u44 (R Z2267 u36 36) 44) u48 48)⟩,⟨Z3210,(R Z7396 u116 116),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z630 15),Z4808,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1445 u76 76),(R (R Z5678 u38 38) u102 102),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u113 Z2572 113),Z6771,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3353,(R Z7532 u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3615,Z7801,(R u65 Z68 65)⟩,⟨(R u86 (R u82 Z909 82) 86),(R (R (R Z4993 u38 38) u76 76) u102 102),(R u86 (R u82 Z909 82) 86),(R u86 (R u82 Z909 82) 86)⟩,⟨(R Z1787 u36 36),Z6079,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2872,(R Z6998 u116 116),Z2872,Z2872⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3810,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1129,Z5209,Z1129,Z1129⟩,⟨Z2095,(R Z6354 u88 88),Z2095,Z2095⟩,⟨Z3086,Z7172,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4385 u38 38) u90 90) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1350,Z5500,Z1350,Z1350⟩,⟨Z2348,Z6579,Z2348,Z2348⟩,⟨(R u63 Z3235 63),Z7442,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z679,Z4837,Z679,Z679⟩,⟨Z1497,Z5750,Z1497,Z1497⟩,⟨(R u113 Z2635 113),(R Z6802 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3412,(R (R Z7561 u88 88) u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3649,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z952,(R Z5054 u76 76),Z952,Z952⟩,⟨(R (R (R u100 Z1865 100) u108 108) u116 116),Z6123,(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116)⟩,⟨(R u49 Z2932 49),Z7066,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3845,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1190,Z5266,Z1190,Z1190⟩,⟨Z2128,Z6402,Z2128,Z2128⟩,⟨(R u63 Z3126 63),(R Z7319 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4736 u76 76),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1392,(R Z5540 u90 90),Z1392,Z1392⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6662 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3261 127),(R Z7489 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z710,(R (R Z4874 u38 38) u102 102),Z710,Z710⟩,⟨Z1530,Z5823,Z1530,Z1530⟩,⟨(R u49 Z2707 49),(R Z6845 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3460,Z7617,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3542,Z7684,(R u1 Z9 1)⟩,⟨(R u79 Z743 79),(R Z4918 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1630,Z5986,Z1630,Z1630⟩,⟨(R (R Z2779 u22 22) u38 38),Z6931,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u100 Z174 100),Z3703,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1004,(R (R (R Z5106 u38 38) u90 90) u102 102),Z1004,Z1004⟩,⟨Z1923,Z6246,Z1923,Z1923⟩,⟨Z2992,Z7095,Z2992,Z2992⟩⟩,⟨⟨Z374,Z3885,Z374,Z374⟩,⟨Z1260,(R (R Z5434 u38 38) u102 102),Z1260,Z1260⟩,⟨Z2229,(R Z6483 u116 116),Z2229,Z2229⟩,⟨Z3188,(R Z7359 u116 116),Z3188,Z3188⟩⟩,⟨⟨Z576,(R Z4770 u90 90),Z576,Z576⟩,⟨Z1412,(R (R Z5623 u38 38) u102 102),Z1412,Z1412⟩,⟨(R u113 Z2530 113),(R Z6734 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3318,(R Z7514 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3579,Z7721,(R u1 Z36 1)⟩,⟨(R u15 Z766 15),(R (R Z4966 u76 76) u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1712,Z6031,Z1712,Z1712⟩,⟨(R u127 Z2841 127),Z6972,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3756,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1063,(R (R Z5159 u38 38) u102 102),Z1063,Z1063⟩,⟨(R (R (R Z2051 u36 36) u38 38) u48 48),Z6302,(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R (R Z2051 u36 36) u38 38) u48 48)⟩,⟨(R u127 Z3045 127),(R Z7134 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4155 u38 38) u102 102),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1300,Z5462,Z1300,Z1300⟩,⟨Z2316,Z6542,Z2316,Z2316⟩,⟨Z3220,(R Z7400 u88 88),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z646 79),(R Z4813 u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1454,Z5706,Z1454,Z1454⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6777,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3372,(R Z7538 u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z88,Z3619,(R Z7831 u116 116),Z88⟩,⟨Z924,(R Z5010 u76 76),Z924,Z924⟩,⟨(R u100 Z1796 100),Z6094,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2883,Z7020,Z2883,Z2883⟩⟩,⟨⟨(R u86 Z276 86),Z3816,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1142,Z5220,Z1142,Z1142⟩,⟨(R Z2107 u42 42),(R Z6363 u88 88),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u44 Z3091 44),Z7305,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4517 u38 38) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1364,(R Z5509 u90 90),Z1364,Z1364⟩,⟨(R (R Z2371 u42 42) u48 48),Z6595,(R (R Z2371 u42 42) u48 48),(R (R Z2371 u42 42) u48 48)⟩,⟨(R u63 Z3241 63),Z7451,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z689,Z4846,Z689,Z689⟩,⟨Z1503,(R (R Z5791 u38 38) u102 102),Z1503,Z1503⟩,⟨Z2658,(R Z6815 u116 116),Z2658,Z2658⟩,⟨Z3420,(R (R Z7565 u88 88) u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3665,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z967 u81 81),Z5062,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z1871,Z6134,Z1871,Z1871⟩,⟨(R u113 Z2947 113),Z7071,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3860,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1200,(R (R Z5280 u38 38) u102 102),Z1200,Z1200⟩,⟨(R u106 Z2169 106),Z6410,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u63 Z3137 63),Z7331,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4740 u76 76),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1396,(R (R (R Z5554 u38 38) u90 90) u102 102),Z1396,Z1396⟩,⟨(R u112 (R (R Z2501 u108 108) u111 111) 112),Z6699,(R u112 (R (R Z2501 u108 108) u111 111) 112),(R u112 (R (R Z2501 u108 108) u111 111) 112)⟩,⟨(R u63 Z3266 63),(R Z7495 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z717,Z4889,Z717,Z717⟩,⟨(R u86 Z1541 86),Z5837,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2731 113),Z6867,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3465,Z7633,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3550,Z7688,(R u65 Z19 65)⟩,⟨(R u79 Z748 79),(R Z4926 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1653 u88 88),Z5995,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u86 Z2794 86),(R Z6946 u88 88),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u100 Z186 100),Z3729,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1038,(R (R Z5118 u38 38) u102 102),Z1038,Z1038⟩,⟨Z2004,Z6259,Z2004,Z2004⟩,⟨(R u106 Z3003 106),(R Z7115 u116 116),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z379,Z3992,Z379,Z379⟩,⟨Z1280,Z5441,Z1280,Z1280⟩,⟨(R (R Z2237 u108 108) u111 111),Z6494,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3197,Z7375,Z3197,Z3197⟩⟩,⟨⟨(R u44 Z583 44),Z4782,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1425,(R (R Z5654 u38 38) u102 102),Z1425,Z1425⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6745 u116 116),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3322,(R (R Z7519 u88 88) u116 116),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3589,Z7732,(R u1 Z42 1)⟩,⟨(R u79 Z792 79),(R (R Z4977 u76 76) u90 90),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z1736 u36 36) u42 42),Z6051,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u127 Z2850 127),Z6980,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3773,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R (R Z5164 u38 38) u102 102),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨(R u112 (R u100 Z2061 100) 112),Z6323,(R u112 (R u100 Z2061 100) 112),(R u112 (R u100 Z2061 100) 112)⟩,⟨(R u127 Z3056 127),(R Z7155 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4328,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1309 u18 18),(R (R Z5476 u38 38) u102 102),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2326,Z6555,Z2326,Z2326⟩,⟨Z3225,(R (R Z7408 u88 88) u116 116),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z657 79),(R Z4820 u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1469,(R (R Z5720 u38 38) u102 102),Z1469,Z1469⟩,⟨(R u49 Z2596 49),Z6791,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3378,(R Z7546 u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3635,(R Z7852 u116 116),(R u1 Z92 1)⟩,⟨Z939,(R (R (R Z5024 u38 38) u76 76) u102 102),Z939,Z939⟩,⟨(R u100 Z1800 100),Z6106,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z7034 u116 116),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u86 Z290 86),Z3827,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R Z1176 u88 88),(R Z5232 u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u106 Z2112 106),(R (R Z6389 u88 88) u116 116),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7309 u88 88),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z465,Z4548,Z465,Z465⟩,⟨Z1371,(R Z5519 u90 90),Z1371,Z1371⟩,⟨(R u112 Z2378 112),(R Z6619 u116 116),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u127 Z3249 127),(R Z7471 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z694,Z4853,Z694,Z694⟩,⟨Z1510,(R (R Z5802 u38 38) u102 102),Z1510,Z1510⟩,⟨(R Z2670 u36 36),Z6822,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3436,Z7576,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z141,Z3680,Z141,Z141⟩,⟨Z976,Z5089,Z976,Z976⟩,⟨(R Z1893 u38 38),Z6146,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2956 113),(R Z7082 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3866,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1204 u22 22),Z5290,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R u106 Z2179 106),Z6442,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z3152 127),(R Z7340 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4750 u76 76),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1400,(R Z5574 u90 90),Z1400,Z1400⟩,⟨(R u112 (R (R Z2505 u108 108) u111 111) 112),(R Z6707 u116 116),(R u112 (R (R Z2505 u108 108) u111 111) 112),(R u112 (R (R Z2505 u108 108) u111 111) 112)⟩,⟨(R u63 Z3273 63),(R Z7501 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z721,Z4895,Z721,Z721⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5955,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2739 113),Z6879,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3501,Z7641,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3560,Z7701,(R u65 Z24 65)⟩,⟨(R u79 Z754 79),(R (R Z4952 u76 76) u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6018 u116 116),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z2808 63),(R Z6952 u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z199 1),Z3735,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1048 u22 22),Z5135,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2010,Z6285,Z2010,Z2010⟩,⟨Z3018,Z7119,Z3018,Z3018⟩⟩,⟨⟨Z390,Z4020,Z390,Z390⟩,⟨(R (R Z1286 u81 81) u90 90),Z5449,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u44 Z2252 44),(R Z6522 u116 116),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3201,Z7386,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z619 15),Z4801,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5662,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u49 Z2544 49),(R Z6765 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3327,(R Z7524 u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3596,Z7752,(R u82 (R u65 Z64 65) 82)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4988 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1765,Z6062,Z1765,Z1765⟩,⟨Z2860,(R Z6989 u116 116),Z2860,Z2860⟩⟩,⟨⟨Z249,Z3795,Z249,Z249⟩,⟨(R u86 (R u82 Z1120 82) 86),Z5190,(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨(R u112 (R u100 Z2073 100) 112),Z6346,(R u112 (R u100 Z2073 100) 112),(R u112 (R u100 Z2073 100) 112)⟩,⟨(R u127 Z3063 127),Z7168,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4360,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1314 u18 18),Z5486,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R Z2343 u111 111),Z6563,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3229,Z7423,Z3229,Z3229⟩⟩,⟨⟨Z669,(R (R Z4829 u38 38) u102 102),Z669,Z669⟩,⟨Z1491,Z5726,Z1491,Z1491⟩,⟨(R u49 Z2610 49),(R Z6796 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3394,(R Z7551 u88 88),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3642,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z948,(R Z5030 u76 76),Z948,Z948⟩,⟨(R u100 Z1845 100),(R Z6115 u88 88),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2912,Z7057,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z308 15),Z3831,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1181,Z5245,Z1181,Z1181⟩,⟨(R u106 Z2119 106),(R Z6394 u88 88),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z7314 u88 88),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R Z482 u42 42),(R (R Z4612 u38 38) u102 102),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1382,(R Z5529 u90 90),Z1382,Z1382⟩,⟨(R u112 (R u106 Z2387 106) 112),(R Z6642 u116 116),(R u112 (R u106 Z2387 106) 112),(R u112 (R u106 Z2387 106) 112)⟩,⟨(R u127 Z3254 127),Z7484,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z703,(R (R Z4868 u38 38) u102 102),Z703,Z703⟩,⟨Z1519,(R (R Z5808 u38 38) u102 102),Z1519,Z1519⟩,⟨Z2700,Z6832,Z2700,Z2700⟩,⟨Z3454,Z7587,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z153,Z3689,Z153,Z153⟩,⟨Z980,Z5094,Z980,Z980⟩,⟨Z1911,(R Z6159 u116 116),Z1911,Z1911⟩,⟨Z2976,(R Z7086 u88 88),Z2976,Z2976⟩⟩,⟨⟨Z356,Z3875,Z356,Z356⟩,⟨Z1235,(R Z5418 u90 90),Z1235,Z1235⟩,⟨(R (R u106 Z2183 106) u108 108),Z6450,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u127 Z3163 127),Z7344,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4756,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1404,(R (R Z5589 u38 38) u102 102),Z1404,Z1404⟩,⟨(R u49 Z2514 49),Z6715,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3294 127),(R Z7505 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4902,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5970,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2750,(R Z6887 u88 88),Z2750,Z2750⟩,⟨Z3517,Z7650,Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3536,Z7676,(R u1 Z5 1)⟩,⟨(R u15 Z737 15),(R Z4910 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1627,Z5978,Z1627,Z1627⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6918 u88 88),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R Z166 u36 36),Z3697,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z995,(R Z5102 u90 90),Z995,Z995⟩,⟨(R Z1919 u102 102),Z6234,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2989 u42 42),(R (R Z7092 u88 88) u116 116),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z366,Z3882,Z366,Z366⟩,⟨Z1242,(R Z5430 u90 90),Z1242,Z1242⟩,⟨Z2189,Z6459,Z2189,Z2189⟩,⟨Z3177,Z7352,Z3177,Z3177⟩⟩,⟨⟨Z567,Z4766,Z567,Z567⟩,⟨Z1409,(R (R Z5619 u38 38) u102 102),Z1409,Z1409⟩,⟨(R u113 Z2526 113),(R Z6728 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3299 127),(R Z7511 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3574,Z7716,(R u65 Z32 65)⟩,⟨(R u15 Z761 15),(R Z4963 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6026,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2834 127),(R Z6958 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3745,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u86 Z1057 86),Z5146,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2029 u111 111),(R Z6293 u88 88),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u63 Z3031 63),(R Z7125 u116 116),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z402 u88 88),(R (R (R Z4087 u38 38) u76 76) u102 102),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1294,Z5458,Z1294,Z1294⟩,⟨(R (R u44 (R (R Z2268 u36 36) u42 42) 44) u48 48),Z6535,(R (R u44 (R (R Z2268 u36 36) u42 42) 44) u48 48),(R (R u44 (R (R Z2268 u36 36) u42 42) 44) u48 48)⟩,⟨Z3214,Z7397,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z631 15),Z4810,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R (R Z1446 u76 76) u90 90),(R (R Z5679 u38 38) u102 102),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u113 Z2573 113),Z6773,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3355,(R Z7533 u88 88),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3616,(R Z7815 u116 116),(R u82 (R u65 Z69 65) 82)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R Z4999 u76 76),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R Z1788 u36 36),Z6087,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2875,Z6999,Z2875,Z2875⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3811,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1130,Z5211,Z1130,Z1130⟩,⟨Z2096,(R Z6355 u88 88),Z2096,Z2096⟩,⟨(R u44 Z3087 44),(R Z7293 u88 88),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4387 u38 38) u90 90) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1356,Z5506,Z1356,Z1356⟩,⟨Z2358,Z6587,Z2358,Z2358⟩,⟨(R u63 Z3237 63),Z7445,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z682,Z4838,Z682,Z682⟩,⟨Z1499,Z5751,Z1499,Z1499⟩,⟨(R u113 Z2636 113),(R (R Z6803 u88 88) u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3413,(R Z7562 u88 88),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3651,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z961,(R Z5055 u76 76),Z961,Z961⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z6126,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R u113 Z2940 113),Z7067,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3847,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1191,Z5267,Z1191,Z1191⟩,⟨Z2135,Z6403,Z2135,Z2135⟩,⟨(R u63 Z3127 63),Z7320,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4737 u76 76) u90 90),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1393,(R Z5541 u90 90),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6663 u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7490 u88 88),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z712,(R (R Z4875 u38 38) u102 102),Z712,Z712⟩,⟨(R u86 Z1534 86),Z5825,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2713 49),Z6854,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3462,(R Z7630 u116 116),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3545,(R Z7685 u116 116),(R u1 Z12 1)⟩,⟨(R u79 Z744 79),(R Z4919 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1631,Z5987,Z1631,Z1631⟩,⟨(R u86 Z2783 86),Z6936,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u100 Z177 100),Z3725,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u82 Z1010 82),(R Z5112 u90 90),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z1977,Z6250,Z1977,Z1977⟩,⟨(R u106 Z2994 106),Z7096,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z376,Z3886,Z376,Z376⟩,⟨Z1273,Z5437,Z1273,Z1273⟩,⟨Z2230,Z6486,Z2230,Z2230⟩,⟨Z3194,Z7360,Z3194,Z3194⟩⟩,⟨⟨Z579,Z4773,Z579,Z579⟩,⟨Z1413,(R (R Z5624 u38 38) u102 102),Z1413,Z1413⟩,⟨(R u113 Z2531 113),Z6736,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3319,(R Z7515 u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3581,Z7728,(R u1 Z37 1)⟩,⟨(R u79 Z786 79),(R (R Z4968 u76 76) u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z6038,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u127 Z2846 127),Z6975,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3763,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1075 u81 81),(R (R Z5160 u38 38) u102 102),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R (R (R Z2052 u36 36) u38 38) u48 48),Z6306,(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R (R Z2052 u36 36) u38 38) u48 48)⟩,⟨(R u127 Z3049 127),Z7136,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z406,(R (R Z4156 u38 38) u102 102),Z406,Z406⟩,⟨Z1301,Z5463,Z1301,Z1301⟩,⟨Z2318,Z6543,Z2318,Z2318⟩,⟨Z3221,(R Z7401 u88 88),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z647 79),(R Z4814 u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1455,Z5707,Z1455,Z1455⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6778,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3373,(R Z7539 u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3620,Z7832,(R u1 Z89 1)⟩,⟨Z934,(R Z5011 u76 76),Z934,Z934⟩,⟨(R u100 Z1797 100),Z6095,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2884,Z7021,Z2884,Z2884⟩⟩,⟨⟨(R u86 Z281 86),Z3817,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1153,(R Z5222 u90 90),Z1153,Z1153⟩,⟨(R Z2108 u42 42),(R Z6370 u88 88),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3093,Z7306,Z3093,Z3093⟩⟩,⟨⟨Z455,(R (R Z4519 u38 38) u102 102),Z455,Z455⟩,⟨Z1366,(R Z5510 u90 90),Z1366,Z1366⟩,⟨(R (R (R Z2374 u38 38) u42 42) u48 48),Z6599,(R (R (R Z2374 u38 38) u42 42) u48 48),(R (R (R Z2374 u38 38) u42 42) u48 48)⟩,⟨(R u63 Z3242 63),Z7462,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z690,Z4847,Z690,Z690⟩,⟨Z1504,(R (R Z5793 u38 38) u102 102),Z1504,Z1504⟩,⟨Z2665,Z6816,Z2665,Z2665⟩,⟨Z3432,(R Z7566 u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3666,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z969 u81 81),(R (R Z5064 u38 38) u102 102),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1885,Z6135,Z1885,Z1885⟩,⟨(R u113 Z2952 113),(R Z7079 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3861,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1201,(R (R Z5282 u38 38) u102 102),Z1201,Z1201⟩,⟨(R u106 Z2170 106),Z6411,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3139 63),Z7332,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4742 u38 38) u76 76) u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1397,(R (R (R Z5556 u38 38) u90 90) u102 102),Z1397,Z1397⟩,⟨(R u112 (R (R Z2502 u108 108) u111 111) 112),(R Z6702 u116 116),(R u112 (R (R Z2502 u108 108) u111 111) 112),(R u112 (R (R Z2502 u108 108) u111 111) 112)⟩,⟨(R u63 Z3268 63),(R (R Z7498 u88 88) u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z718,Z4891,Z718,Z718⟩,⟨(R u86 Z1546 86),Z5860,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2732 113),Z6868,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3467,Z7636,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3551,Z7691,(R u65 Z20 65)⟩,⟨(R u79 Z749 79),(R (R (R Z4928 u38 38) u76 76) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1654 u88 88),Z6003,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u86 Z2797 86),(R Z6947 u88 88),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R Z188 u76 76),Z3730,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1044 u22 22),Z5126,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2006,Z6278,Z2006,Z2006⟩,⟨(R u106 Z3005 106),Z7116,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z380,(R Z3996 u90 90),Z380,Z380⟩,⟨(R (R Z1282 u81 81) u90 90),Z5442,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R (R Z2238 u108 108) u111 111),Z6495,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3198,(R Z7380 u116 116),Z3198,Z3198⟩⟩,⟨⟨(R u44 Z585 44),Z4783,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1427,Z5655,Z1427,Z1427⟩,⟨Z2541,Z6746,Z2541,Z2541⟩,⟨Z3324,(R Z7520 u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3591,Z7741,(R u1 Z44 1)⟩,⟨(R u112 (R u79 Z793 79) 112),(R (R Z4978 u76 76) u90 90),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R (R Z1737 u38 38) u42 42),Z6054,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u127 Z2852 127),Z6981,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3774,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u86 Z1110 86),Z5167,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u100 Z2062 100),Z6326,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u127 Z3057 127),Z7156,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4333 u38 38) u102 102),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1310 u18 18),(R (R Z5478 u38 38) u102 102),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2329,(R Z6558 u116 116),Z2329,Z2329⟩,⟨Z3226,(R Z7409 u88 88),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z658 79),(R Z4823 u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1470,(R (R Z5722 u38 38) u102 102),Z1470,Z1470⟩,⟨(R u49 Z2597 49),(R Z6793 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3380,(R Z7548 u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3637,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z940,(R (R (R Z5026 u38 38) u76 76) u102 102),Z940,Z940⟩,⟨(R u100 Z1801 100),Z6107,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R (R Z2908 u88 88) u116 116),(R Z7035 u116 116),(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩⟩,⟨⟨(R Z295 u102 102),Z3828,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1177 u88 88),(R Z5234 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u106 Z2113 106),(R (R Z6390 u88 88) u116 116),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R Z3119 u116 116),(R Z7310 u88 88),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z471,(R (R Z4592 u38 38) u102 102),Z471,Z471⟩,⟨Z1375,(R Z5520 u90 90),Z1375,Z1375⟩,⟨(R u106 Z2380 106),Z6627,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3250 127),Z7472,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z695,Z4856,Z695,Z695⟩,⟨Z1512,(R (R Z5804 u38 38) u102 102),Z1512,Z1512⟩,⟨(R Z2671 u36 36),(R Z6826 u116 116),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3437,Z7577,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z146,Z3682,Z146,Z146⟩,⟨Z977,Z5090,Z977,Z977⟩,⟨(R Z1894 u38 38),Z6147,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2958 113),(R Z7083 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z349,Z3868,Z349,Z349⟩,⟨(R Z1205 u22 22),Z5300,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u106 Z2180 106),Z6445,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u127 Z3153 127),Z7341,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4753,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1401,(R Z5576 u90 90),Z1401,Z1401⟩,⟨(R u49 Z2509 49),Z6710,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3291 127),(R Z7502 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z722,Z4896,Z722,Z722⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5959,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2743 113),(R Z6881 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3505,Z7642,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3563,(R Z7702 u116 116),(R u65 Z25 65)⟩,⟨(R (R u79 Z757 79) u111 111),(R Z4953 u76 76),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6019 u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2811 63),(R Z6953 u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3737,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1049,Z5137,Z1049,Z1049⟩,⟨(R Z2024 u111 111),Z6286,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u63 Z3019 63),Z7120,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z392,Z4040,Z392,Z392⟩,⟨(R Z1287 u81 81),Z5451,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R (R u44 (R (R Z2263 u36 36) u42 42) 44) u48 48),(R Z6523 u116 116),(R (R u44 (R (R Z2263 u36 36) u42 42) 44) u48 48),(R (R u44 (R (R Z2263 u36 36) u42 42) 44) u48 48)⟩,⟨Z3203,(R Z7392 u116 116),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z620 15),Z4802,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1442 u90 90),(R (R Z5674 u38 38) u102 102),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u49 Z2546 49),Z6767,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3328,(R (R Z7528 u88 88) u116 116),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3598,(R Z7766 u116 116),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4989 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1782,Z6063,Z1782,Z1782⟩,⟨Z2865,Z6990,Z2865,Z2865⟩⟩,⟨⟨Z258,Z3797,Z258,Z258⟩,⟨(R u86 (R u82 Z1121 82) 86),Z5191,(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨(R u112 (R u100 Z2074 100) 112),Z6347,(R u112 (R u100 Z2074 100) 112),(R u112 (R u100 Z2074 100) 112)⟩,⟨Z3071,Z7169,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z437 65),Z4364,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1341,Z5487,Z1341,Z1341⟩,⟨(R Z2344 u111 111),Z6566,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u63 Z3232 63),(R Z7431 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z671,Z4833,Z671,Z671⟩,⟨Z1494,Z5730,Z1494,Z1494⟩,⟨(R u113 Z2632 113),(R Z6797 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3395,(R (R Z7554 u88 88) u116 116),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3644,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z949,(R Z5031 u76 76),Z949,Z949⟩,⟨(R u100 Z1848 100),Z6118,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2920 49),Z7058,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3832,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1187,(R (R Z5249 u38 38) u102 102),Z1187,Z1187⟩,⟨Z2121,(R Z6397 u88 88),Z2121,Z2121⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7316 u88 88),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4616 u38 38) u102 102),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1388,(R Z5531 u90 90),Z1388,Z1388⟩,⟨(R u112 Z2390 112),(R Z6643 u116 116),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u127 Z3256 127),(R Z7486 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z704,(R (R Z4870 u38 38) u102 102),Z704,Z704⟩,⟨(R Z1521 u22 22),(R (R Z5814 u38 38) u102 102),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u49 Z2701 49),Z6835,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3455,Z7596,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z158,Z3690,Z158,Z158⟩,⟨Z987,Z5097,Z987,Z987⟩,⟨Z1912,Z6162,Z1912,Z1912⟩,⟨Z2978,(R Z7087 u88 88),Z2978,Z2978⟩⟩,⟨⟨Z357,Z3878,Z357,Z357⟩,⟨Z1236,(R Z5419 u90 90),Z1236,Z1236⟩,⟨(R (R u106 Z2184 106) u108 108),Z6451,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u127 Z3164 127),Z7347,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4757,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1405,(R (R Z5599 u38 38) u102 102),Z1405,Z1405⟩,⟨(R u49 Z2515 49),(R Z6717 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3295 127),(R Z7506 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4903,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5971,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2753,Z6889,Z2753,Z2753⟩,⟨Z3519,Z7669,Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3539,(R Z7682 u116 116),(R u1 Z6 1)⟩,⟨(R u15 Z741 15),(R (R (R Z4912 u38 38) u76 76) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1628,Z5982,Z1628,Z1628⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6929 u116 116),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R Z167 u36 36),Z3699,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u82 Z998 82),(R Z5103 u90 90),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R Z1920 u102 102),(R Z6238 u88 88),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2990 u42 42),(R Z7093 u88 88),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z369,Z3883,Z369,Z369⟩,⟨Z1254,Z5431,Z1254,Z1254⟩,⟨(R u44 Z2191 44),Z6467,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3182,Z7354,Z3182,Z3182⟩⟩,⟨⟨(R u44 Z569 44),Z4767,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1410,(R (R Z5620 u38 38) u102 102),Z1410,Z1410⟩,⟨(R u113 Z2527 113),Z6729,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R Z7512 u88 88),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3575,Z7719,(R (R u65 Z34 65) u81 81)⟩,⟨(R u15 Z763 15),(R Z4964 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6027,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2837 127),Z6970,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3746,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u86 Z1058 86),Z5147,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2030,(R Z6294 u88 88),Z2030,Z2030⟩,⟨(R u63 Z3036 63),Z7126,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z403 u88 88),(R (R (R Z4088 u38 38) u76 76) u102 102),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1295,Z5459,Z1295,Z1295⟩,⟨Z2295,Z6538,Z2295,Z2295⟩,⟨Z3215,(R Z7398 u88 88),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z634 15),Z4811,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1447,Z5699,Z1447,Z1447⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6775,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3357,(R (R Z7536 u88 88) u116 116),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3617,(R Z7820 u116 116),(R u65 Z70 65)⟩,⟨Z917,(R (R (R Z5003 u38 38) u76 76) u102 102),Z917,Z917⟩,⟨(R Z1789 u36 36),(R Z6090 u116 116),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2878,Z7014,Z2878,Z2878⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3813,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1135,(R (R Z5213 u38 38) u102 102),Z1135,Z1135⟩,⟨(R Z2104 u42 42),(R Z6358 u88 88),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u44 Z3088 44),Z7297,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4419 u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1362,Z5507,Z1362,Z1362⟩,⟨(R (R (R Z2369 u38 38) u42 42) u48 48),(R Z6590 u116 116),(R (R (R Z2369 u38 38) u42 42) u48 48),(R (R (R Z2369 u38 38) u42 42) u48 48)⟩,⟨(R u63 Z3238 63),Z7446,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z685,(R (R Z4840 u38 38) u102 102),Z685,Z685⟩,⟨Z1500,Z5752,Z1500,Z1500⟩,⟨(R Z2645 u116 116),(R Z6804 u88 88),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3417,(R Z7563 u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3661,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z964 u81 81),(R Z5056 u76 76),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),Z6130,(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,⟨(R u113 Z2943 113),(R Z7068 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3848,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1192,(R (R Z5277 u38 38) u102 102),Z1192,Z1192⟩,⟨(R u106 Z2167 106),Z6406,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u63 Z3128 63),Z7322,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4738 u76 76),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1394,(R (R (R Z5551 u38 38) u90 90) u102 102),Z1394,Z1394⟩,⟨(R u112 Z2494 112),Z6671,(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨Z3264,(R Z7491 u88 88),Z3264,Z3264⟩⟩,⟨⟨Z715,Z4877,Z715,Z715⟩,⟨(R u86 Z1535 86),Z5826,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2719 49),Z6861,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3463,(R Z7631 u116 116),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3546,(R Z7686 u116 116),(R u1 Z15 1)⟩,⟨(R u79 Z745 79),(R (R Z4923 u76 76) u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1644,Z5990,Z1644,Z1644⟩,⟨(R u86 Z2788 86),(R Z6943 u116 116),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨Z179,Z3726,Z179,Z179⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z5114 u90 90),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2001,Z6254,Z2001,Z2001⟩,⟨(R u106 Z2997 106),Z7107,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z377,Z3979,Z377,Z377⟩,⟨Z1274,Z5438,Z1274,Z1274⟩,⟨Z2231,Z6490,Z2231,Z2231⟩,⟨Z3195,Z7361,Z3195,Z3195⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4775 u38 38) u102 102),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1414,Z5650,Z1414,Z1414⟩,⟨(R u113 Z2534 113),Z6737,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3320,(R Z7516 u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3585,(R Z7730 u116 116),(R u1 Z39 1)⟩,⟨(R u79 Z787 79),(R (R (R (R Z4970 u38 38) u76 76) u90 90) u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z6042,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u127 Z2847 127),Z6978,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3765,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R (R Z5162 u38 38) u102 102),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6310,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z3050 127),Z7144,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4217 u38 38) u102 102),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1304,(R (R Z5473 u38 38) u102 102),Z1304,Z1304⟩,⟨Z2319,Z6546,Z2319,Z2319⟩,⟨Z3222,(R Z7402 u88 88),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z648 79),(R Z4815 u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1465,(R (R Z5717 u38 38) u102 102),Z1465,Z1465⟩,⟨Z2594,(R Z6779 u88 88),Z2594,Z2594⟩,⟨Z3375,(R Z7544 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3632,(R Z7840 u116 116),(R u1 Z90 1)⟩,⟨Z935,(R (R (R Z5021 u38 38) u76 76) u102 102),Z935,Z935⟩,⟨(R u100 Z1798 100),Z6098,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2885,Z7025,Z2885,Z2885⟩⟩,⟨⟨(R u86 Z285 86),Z3823,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1154,(R Z5224 u90 90),Z1154,Z1154⟩,⟨Z2109,(R Z6375 u88 88),Z2109,Z2109⟩,⟨Z3101,(R Z7307 u88 88),Z3101,Z3101⟩⟩,⟨⟨Z459,(R (R Z4520 u38 38) u102 102),Z459,Z459⟩,⟨Z1369,(R (R (R Z5512 u38 38) u90 90) u102 102),Z1369,Z1369⟩,⟨(R u112 (R u106 Z2375 106) 112),Z6615,(R u112 (R u106 Z2375 106) 112),(R u112 (R u106 Z2375 106) 112)⟩,⟨(R u63 Z3247 63),(R Z7465 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z691,Z4848,Z691,Z691⟩,⟨Z1506,(R (R Z5794 u38 38) u102 102),Z1506,Z1506⟩,⟨(R Z2668 u36 36),Z6817,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3433,Z7567,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3668,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z970,Z5072,Z970,Z970⟩,⟨Z1886,Z6139,Z1886,Z1886⟩,⟨(R u113 Z2953 113),Z7080,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3863,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1202,(R (R Z5283 u38 38) u102 102),Z1202,Z1202⟩,⟨(R u106 Z2171 106),Z6415,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3140 63),Z7333,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4748 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1398,(R (R (R Z5557 u38 38) u90 90) u102 102),Z1398,Z1398⟩,⟨(R u112 (R (R Z2503 u108 108) u111 111) 112),(R Z6703 u116 116),(R u112 (R (R Z2503 u108 108) u111 111) 112),(R u112 (R (R Z2503 u108 108) u111 111) 112)⟩,⟨(R u63 Z3269 63),(R Z7499 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z719,Z4892,Z719,Z719⟩,⟨(R Z1549 u90 90),Z5872,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2733 113),Z6872,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3498,Z7639,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3553,(R Z7694 u116 116),(R u65 Z21 65)⟩,⟨(R u79 Z751 79),(R Z4934 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1656 u88 88),Z6007,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2800 u102 102),(R Z6948 u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z194,Z3732,Z194,Z194⟩,⟨(R Z1045 u22 22),Z5127,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2007,(R Z6282 u116 116),Z2007,Z2007⟩,⟨(R u106 Z3008 106),Z7117,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z383,Z4008,Z383,Z383⟩,⟨(R (R Z1283 u81 81) u90 90),Z5443,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R (R Z2240 u108 108) u111 111),Z6507,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3199,Z7381,Z3199,Z3199⟩⟩,⟨⟨Z586,(R Z4799 u90 90),Z586,Z586⟩,⟨Z1429,Z5660,Z1429,Z1429⟩,⟨(R u49 Z2542 49),Z6747,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3325,(R Z7521 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3593,Z7746,(R u65 Z62 65)⟩,⟨(R u112 (R u79 Z794 79) 112),(R Z4980 u76 76),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R u106 (R u100 Z1752 100) 106),Z6055,(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨Z2855,Z6983,Z2855,Z2855⟩⟩,⟨⟨Z244,Z3793,Z244,Z244⟩,⟨(R u86 Z1111 86),Z5178,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u100 Z2063 100),(R Z6338 u116 116),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u127 Z3061 127),Z7157,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4335 u38 38) u102 102),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1311,(R (R Z5479 u38 38) u102 102),Z1311,Z1311⟩,⟨Z2330,(R Z6559 u116 116),Z2330,Z2330⟩,⟨Z3227,(R Z7410 u88 88),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z659 79),(R Z4825 u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1471,(R (R Z5723 u38 38) u102 102),Z1471,Z1471⟩,⟨(R u49 Z2598 49),(R Z6794 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3392,(R (R Z7549 u88 88) u116 116),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3639,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z941,(R (R (R Z5027 u38 38) u76 76) u102 102),Z941,Z941⟩,⟨Z1808,Z6110,Z1808,Z1808⟩,⟨(R (R Z2910 u88 88) u116 116),Z7036,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨Z300,Z3829,Z300,Z300⟩,⟨(R Z1179 u88 88),Z5236,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u106 Z2115 106),(R (R Z6391 u88 88) u116 116),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z3120 u108 108),(R Z7311 u88 88),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z473,(R (R Z4600 u38 38) u102 102),Z473,Z473⟩,⟨Z1376,(R Z5521 u90 90),Z1376,Z1376⟩,⟨(R u106 Z2381 106),Z6631,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3252 127),(R Z7476 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z697,Z4857,Z697,Z697⟩,⟨Z1513,(R (R Z5805 u38 38) u102 102),Z1513,Z1513⟩,⟨(R Z2672 u36 36),Z6828,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3451,Z7578,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z147,Z3684,Z147,Z147⟩,⟨Z978,Z5091,Z978,Z978⟩,⟨(R Z1896 u38 38),Z6155,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2961,(R Z7084 u88 88),Z2961,Z2961⟩⟩,⟨⟨Z353,Z3873,Z353,Z353⟩,⟨Z1207,Z5310,Z1207,Z1207⟩,⟨(R u106 Z2181 106),Z6446,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3154 127),Z7342,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4754 u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1402,(R Z5578 u90 90),Z1402,Z1402⟩,⟨(R u49 Z2510 49),Z6711,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3292 127),(R Z7503 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z723,Z4897,Z723,Z723⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5966,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2744 113),(R Z6882 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3506,Z7645,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3564,(R Z7709 u116 116),(R u65 Z27 65)⟩,⟨Z758,(R Z4954 u76 76),Z758,Z758⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6021,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z2814 63),(R Z6955 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3738,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u86 Z1051 86),(R (R Z5139 u38 38) u102 102),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2025 u111 111),Z6287,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u63 Z3024 63),Z7121,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z394,Z4044,Z394,Z394⟩,⟨Z1289,Z5452,Z1289,Z1289⟩,⟨(R (R u44 (R (R Z2264 u36 36) u42 42) 44) u48 48),Z6526,(R (R u44 (R (R Z2264 u36 36) u42 42) 44) u48 48),(R (R u44 (R (R Z2264 u36 36) u42 42) 44) u48 48)⟩,⟨Z3208,Z7393,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4804 u38 38) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5675 u38 38) u102 102),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u49 Z2547 49),Z6768,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3351,(R Z7529 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3613,(R Z7767 u116 116),(R u65 Z66 65)⟩,⟨(R u86 (R u82 Z902 82) 86),(R Z4990 u76 76),(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨Z1783,Z6067,Z1783,Z1783⟩,⟨Z2870,Z6993,Z2870,Z2870⟩⟩,⟨⟨(R Z268 u22 22),Z3799,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u86 Z1122 86),Z5192,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u100 Z2075 100),(R Z6350 u88 88),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z3073,(R Z7170 u116 116),Z3073,Z3073⟩⟩,⟨⟨(R u65 Z440 65),Z4365,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1343,Z5496,Z1343,Z1343⟩,⟨(R Z2345 u111 111),Z6567,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u63 Z3233 63),Z7435,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z676,Z4835,Z676,Z676⟩,⟨Z1495,Z5740,Z1495,Z1495⟩,⟨(R u113 Z2633 113),(R Z6799 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3397,(R Z7555 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3645,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z950,(R Z5035 u76 76),Z950,Z950⟩,⟨(R u100 Z1851 100),Z6119,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u49 Z2921 49),Z7061,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3842,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1188,(R (R Z5259 u38 38) u102 102),Z1188,Z1188⟩,⟨Z2122,(R Z6398 u88 88),Z2122,Z2122⟩,⟨Z3124,(R (R Z7317 u88 88) u116 116),Z3124,Z3124⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4620 u38 38) u102 102),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1389,(R (R (R Z5533 u38 38) u90 90) u102 102),Z1389,Z1389⟩,⟨(R u106 Z2393 106),Z6647,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3257 127),(R Z7487 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z706,(R (R Z4871 u38 38) u102 102),Z706,Z706⟩,⟨(R Z1525 u22 22),(R (R Z5815 u38 38) u102 102),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2705 49),(R Z6836 u116 116),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3456,Z7604,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3691,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z988,Z5099,Z988,Z988⟩,⟨Z1913,Z6163,Z1913,Z1913⟩,⟨(R Z2986 u42 42),(R Z7088 u88 88),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z359,Z3879,Z359,Z359⟩,⟨Z1238,(R Z5420 u90 90),Z1238,Z1238⟩,⟨(R (R u106 Z2185 106) u108 108),Z6454,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u127 Z3165 127),Z7349,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4759 u38 38) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1406,Z5605,Z1406,Z1406⟩,⟨(R u49 Z2518 49),Z6719,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R Z7508 u88 88),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4906 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5973 u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2755,Z6890,Z2755,Z2755⟩,⟨Z3521,(R Z7670 u116 116),Z3521,Z3521⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33187 ok33187)
