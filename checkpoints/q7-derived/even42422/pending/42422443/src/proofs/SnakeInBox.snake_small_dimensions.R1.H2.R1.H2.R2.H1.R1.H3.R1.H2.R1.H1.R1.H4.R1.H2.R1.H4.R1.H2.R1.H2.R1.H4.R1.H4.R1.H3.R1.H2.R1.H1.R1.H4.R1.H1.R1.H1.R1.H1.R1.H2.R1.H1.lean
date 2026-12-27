import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s35116 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539297) (lf 101159096746020) (lf 57349)) (node (lf 4362346525) (lf 94567664025616) (lf 4362346525) (lf 4362346525)) (node (lf 12175328519691862294538) (lf 98967723966510) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 132507057856721) (lf 14966931530) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 9740061023700435124228) (lf 107214597963800) (lf 115460130095146) (lf 9740061023700435124228)) (node (lf 102816082665643) (lf 1080958476085461016) (lf 102816082665643) (lf 102816082665643)) (node (lf 47834326425623) (lf 12214599734) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389615707) (lf 1062960575552520266) (lf 8389615707) (lf 8389615707))) (node (node (lf 9346855575561) (lf 981891932693938220) (lf 7674728338052042227762) (lf 9346855575561)) (node (lf 8929061901273685835922) (lf 837755298235498524) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1876131) (lf 1135039055815114848) (lf 1876131) (lf 1876131)) (node (lf 8657969249) (lf 115457848393736) (lf 8657969249) (lf 8657969249))) (node (node (lf 10330428900450345582600) (lf 138546787123235) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 68723839311931) (lf 11274977320) (lf 68723839311931) (lf 68723839311931)) (node (lf 1908905) (lf 1004418175557320724) (lf 1908905) (lf 1908905)) (node (lf 3440943) (lf 990873288056274964) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1335431) (lf 3457393) (lf 1044949469739221028) (lf 1335431)) (node (lf 1466531) (lf 1135006071808557072) (lf 1466531) (lf 1466531)) (node (lf 114912858300559) (lf 138550143057966) (lf 114912858300559) (lf 114912858300559)) (node (lf 16577880275) (lf 1004411580500721714) (lf 16577880275) (lf 16577880275))) (node (node (lf 5033517067) (lf 878296495806578716) (lf 12348522552) (lf 5033517067)) (node (lf 33538124898317) (lf 100061195714584) (lf 33538124898317) (lf 33538124898317)) (node (lf 138003542139035) (lf 138550948364346) (lf 138003542139035) (lf 138003542139035)) (node (lf 68727329366109) (lf 1099000918718709842) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 936836693155233928) (lf 1080971124630487086) (lf 936857579513495612) (lf 936836693155233928)) (node (lf 65424767508503) (lf 981870486714220572) (lf 65424767508503) (lf 65424767508503)) (node (lf 7047258149) (lf 105012487749640) (lf 7047258149) (lf 7047258149)) (node (lf 3383707) (lf 7748569334452799012872) (lf 3383707) (lf 3383707))) (node (node (lf 14698111115) (lf 113262784593998) (lf 14698111115) (lf 14698111115)) (node (lf 11806492703664705601592) (lf 1134999473396383784) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 68727060930605) (lf 108864469516324) (lf 68727060930605) (lf 68727060930605)) (node (lf 3391803) (lf 127553281785876) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483200005) (lf 3506557) (lf 108862791794726) (lf 2483200005)) (node (lf 127005875364007) (lf 927820693713305616) (lf 127005875364007) (lf 127005875364007)) (node (lf 16174948559) (lf 1474624) (lf 16174948559) (lf 16174948559)) (node (lf 16980549813) (lf 1062972119954849848) (lf 16980549813) (lf 16980549813))) (node (node (lf 9887652997286160605188) (lf 774711505823563816) (lf 15570108476) (lf 9887652997286160605188)) (node (lf 25841409253391) (lf 6443139096) (lf 25841409253391) (lf 25841409253391)) (node (lf 68725718556701) (lf 131948912230464) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153060609606975724) (lf 7674512142180183867400) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 7748434236364146507923) (lf 138550545711139) (lf 8117504248913009967172) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 783718698434543656) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7047274567) (lf 122604942032908) (lf 7047274567) (lf 7047274567)) (node (lf 3293461) (lf 945832893064970252) (lf 3293461) (lf 3293461))) (node (node (lf 121506840682645) (lf 131952334995552) (lf 121506840682645) (lf 121506840682645)) (node (lf 1459221259480481796) (lf 1135006073687605292) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1135039063399415980) (lf 1004403883113906214) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3211591) (lf 8560235087493820203028) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9597689991) (lf 89619861864464) (lf 7748515307749944885286) (lf 9597689991)) (node (lf 57727112224777) (lf 85768349646872) (lf 57727112224777) (lf 57727112224777)) (node (lf 133055068520594) (lf 12080382036) (lf 133055068520594) (lf 133055068520594)) (node (lf 2023657) (lf 1099000917779185732) (lf 2023657) (lf 2023657))) (node (node (lf 1140973575) (lf 981891932425502760) (lf 120959835799626) (lf 1140973575)) (node (lf 63225878437907) (lf 95667980976156) (lf 63225878437907) (lf 63225878437907)) (node (lf 12987084341976450695248) (lf 16107044950) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 2105567) (lf 7231871349203642138632) (lf 2105567) (lf 2105567))) (node (node (lf 1677910035) (lf 927848738104918074) (lf 8117513262709334491216) (lf 1677910035)) (node (lf 33539064422427) (lf 8855256902879259574312) (lf 33539064422427) (lf 33539064422427)) (node (lf 13282160193960349040680) (lf 1062954524816015372) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3227941) (lf 120955675049996) (lf 3227941) (lf 3227941))) (node (node (lf 1319067) (lf 8043483056850111528976) (lf 1319067) (lf 1319067)) (node (lf 1630345) (lf 11543412780) (lf 1630345) (lf 1630345)) (node (lf 16040911023) (lf 1062972119015325738) (lf 16040911023) (lf 16040911023)) (node (lf 3391829) (lf 936842186350477348) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 90119) (lf 3309923) (lf 114354578489380) (lf 90119)) (node (lf 6509830169) (lf 9297933711458680799248) (lf 6509830169) (lf 6509830169)) (node (lf 1053955576127045770) (lf 1080962878293278766) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1085498367919587536) (lf 14966997074) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 9731907719) (lf 548888) (lf 134151828045866) (lf 9731907719)) (node (lf 129205167038635) (lf 95663283355672) (lf 129205167038635) (lf 129205167038635)) (node (lf 1794139) (lf 100062001283126) (lf 1794139) (lf 1794139)) (node (lf 16980599027) (lf 1004418179583852624) (lf 16980599027) (lf 16980599027))) (node (node (lf 10035389081661512728588) (lf 1135001672419213347) (lf 1044936275599523896) (lf 10035389081661512728588)) (node (lf 134702591025301) (lf 10469507100) (lf 134702591025301) (lf 134702591025301)) (node (lf 1892515) (lf 122610311200831) (lf 1892515) (lf 1892515)) (node (lf 17249050865) (lf 134149546344456) (lf 17249050865) (lf 17249050865))) (node (node (lf 6107144219) (lf 13826023502) (lf 6107144219) (lf 6107144219)) (node (lf 35738221912093) (lf 138549740404776) (lf 35738221912093) (lf 35738221912093)) (node (lf 7181262891) (lf 1099000914557960212) (lf 7181262891) (lf 7181262891)) (node (lf 3162419) (lf 7674593213570546450452) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1597579) (lf 3178869) (lf 1044956066809085988) (lf 1597579)) (node (lf 10773348921001831055364) (lf 837748699823554576) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8781650092566125297862) (lf 837769598329110582) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16309182643) (lf 1044940128856637490) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624254603) (lf 107214464581660) (lf 114361557975096) (lf 13624254603)) (node (lf 59927477723173) (lf 102260219002904) (lf 59927477723173) (lf 59927477723173)) (node (lf 9224371956933029609626) (lf 9298239979323086733370) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658419804) (lf 1062977068226936936) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 5570207763) (lf 107214867431482) (lf 945870276460675132) (lf 5570207763)) (node (lf 93696104730989123407855638) (lf 9298239962830412316700) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7852564549) (lf 1004411577682149384) (lf 7852564549) (lf 7852564549)) (node (lf 3293449) (lf 8117513223126915891208) (lf 3293449) (lf 3293449))) (node (node (lf 33537319477261) (lf 1080977171206242382) (lf 33537319477261) (lf 33537319477261)) (node (lf 1597507) (lf 95669054717996) (lf 1597507) (lf 1597507)) (node (lf 13429788191944845590572) (lf 114362027737124) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3440961) (lf 7231952420594004721684) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10000343173) (lf 3441023) (lf 120957419880486) (lf 10000343173)) (node (lf 8486285992611741450374) (lf 9298086833846011674640) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 131955422773392) (lf 131953475846208) (lf 131955422773392) (lf 131955422773392)) (node (lf 2023543) (lf 122609640030268) (lf 2023543) (lf 2023543))) (node (node (lf 86321394720901) (lf 878301994170105896) (lf 111063828348996) (lf 86321394720901)) (node (lf 11142328850567594819598) (lf 756690503600504860) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 138553297944732) (lf 13825114190) (lf 138553297944732) (lf 138553297944732)) (node (lf 1153060609204256988) (lf 9127100424) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 10182728842672787832836) (lf 12215148598) (lf 8560235113882099269700) (lf 10182728842672787832836)) (node (lf 31339772715033) (lf 837768498012176424) (lf 31339772715033) (lf 31339772715033)) (node (lf 16040927463) (lf 860285394758287372) (lf 16040927463) (lf 16040927463)) (node (lf 3473689) (lf 93467883945996) (lf 3473689) (lf 3473689))) (node (node (lf 8117288054694580748428) (lf 756683904919994384) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1630279) (lf 819749696624312364) (lf 1630279) (lf 1630279)) (node (lf 7584211051) (lf 1062972118746890278) (lf 7584211051) (lf 7584211051)) (node (lf 3195211) (lf 9003056024455457079316) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11208351879) (lf 927848735286345744) (lf 8707773021182350671910) (lf 11208351879)) (node (lf 128104447402121) (lf 92363272028184) (lf 128104447402121) (lf 128104447402121)) (node (lf 64327672045651) (lf 12080382038) (lf 64327672045651) (lf 64327672045651)) (node (lf 2105589) (lf 945864786217418822) (lf 2105589) (lf 2105589))) (node (node (lf 5301985295) (lf 1134999473396146216) (lf 127557308317776) (lf 5301985295)) (node (lf 100617462112403) (lf 98966516006940) (lf 100617462112403) (lf 100617462112403)) (node (lf 12987084341976450596896) (lf 138553095848026) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2056415) (lf 8117315064743311228936) (lf 2056415) (lf 2056415))) (node (node (lf 3691175955) (lf 1080966176089964602) (lf 9003056057440805912656) (lf 3691175955)) (node (lf 94905178124558541550600218) (lf 837761895305265192) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16175145191) (lf 105013292859412) (lf 16175145191) (lf 16175145191)) (node (lf 3162407) (lf 6789203536828359393292) (lf 3162407) (lf 3162407))) (node (node (lf 1826977) (lf 756683906530738192) (lf 1826977) (lf 1826977)) (node (lf 14027366537) (lf 131952938975276) (lf 14027366537) (lf 14027366537)) (node (lf 62129722695761) (lf 14966734898) (lf 62129722695761) (lf 62129722695761)) (node (lf 3424599) (lf 12348489764) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309929) (lf 945863679390810148) (lf 77978150488493595035746308)) (node (lf 10805813393) (lf 783705505771405328) (lf 10805813393) (lf 10805813393)) (node (lf 44535523139655) (lf 9297996778346138517550) (lf 44535523139655) (lf 44535523139655)) (node (lf 1990771) (lf 15571083368) (lf 1990771) (lf 1990771))) (node (node (lf 11342520453) (lf 10939449368) (lf 7674728333653995716650) (lf 11342520453)) (node (lf 8633913991695816810658) (lf 12080119832) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 67626072694859) (lf 12482773050) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846315739) (lf 1098992671106433104) (lf 16846315739) (lf 16846315739))) (node (node (lf 114908697059469) (lf 107214464729134) (lf 8117459206319666413624) (lf 114908697059469)) (node (lf 1098979476296319124) (lf 1134992876326354972) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1990851) (lf 105012487553032) (lf 1990851) (lf 1990851)) (node (lf 3195139) (lf 882780298319200264) (lf 3195139) (lf 3195139))) (node (node (lf 6107389979) (lf 14631067738) (lf 6107389979) (lf 6107389979)) (node (lf 532543) (lf 8855364989270316662824) (lf 532543) (lf 532543)) (node (lf 15906726059) (lf 516132) (lf 15906726059) (lf 15906726059)) (node (lf 3309875) (lf 101165002326036) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1089541) (lf 3342709) (lf 1099008059235991588) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 79171280175120) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8781650092016033906830) (lf 100067638509622) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1675407238955417700) (lf 1099000916571226162) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 13624500363) (lf 10940022812) (lf 129754720993336) (lf 13624500363)) (node (lf 130303739125901) (lf 131948912050200) (lf 130303739125901) (lf 130303739125901)) (node (lf 68725987057755) (lf 14630469696) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067245805) (lf 5460866824533992112136) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10403094675) (lf 113262785364046) (lf 990907372917112892) (lf 10403094675)) (node (lf 101717107957911) (lf 774711499179786280) (lf 101717107957911) (lf 101717107957911)) (node (lf 16443580645) (lf 1004423672310235144) (lf 16443580645) (lf 16443580645)) (node (lf 3293453) (lf 8707908112678497615880) (lf 3293453) (lf 3293453))) (node (node (lf 51131384569869) (lf 13087014996) (lf 51131384569869) (lf 51131384569869)) (node (lf 680003) (lf 819754099771097132) (lf 680003) (lf 680003)) (node (lf 139104127639725) (lf 122610311200804) (lf 139104127639725) (lf 139104127639725)) (node (lf 3547567) (lf 7748515297854340235284) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221666949) (lf 878287698908119056) (lf 7453286337776762372134) (lf 13221666949)) (node (lf 31338833174565) (lf 1080943082922999824) (lf 31338833174565) (lf 31338833174565)) (node (lf 63228026200147) (lf 1474646) (lf 63228026200147) (lf 63228026200147)) (node (lf 2023667) (lf 1004411581708681284) (lf 2023667) (lf 2023667))) (node (node (lf 6346382602072256233604) (lf 11275624488) (lf 127556503011396) (lf 6346382602072256233604)) (node (lf 131403384971407) (lf 8043537106642709839900) (lf 131403384971407) (lf 131403384971407)) (node (lf 1826911) (lf 131955220676686) (lf 1826911) (lf 1826911)) (node (lf 1007735) (lf 891787497707962376) (lf 1007735) (lf 1007735))) (node (node (lf 99516339626117) (lf 981884785264377910) (lf 8707908145663846449220) (lf 99516339626117)) (node (lf 101717107974313) (lf 981883686088294440) (lf 101717107974313) (lf 101717107974313)) (node (lf 16040911015) (lf 1004410478438940684) (lf 16040911015) (lf 16040911015)) (node (lf 3490077) (lf 8560054939110678544396) (lf 3490077) (lf 3490077))) (node (node (lf 990879889489035404) (lf 927820693310210064) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15503843527) (lf 837764095133827116) (lf 15503843527) (lf 15503843527)) (node (lf 7449731119) (lf 860285396771553322) (lf 7449731119) (lf 7449731119)) (node (lf 3457359) (lf 891803990382395428) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13356032135) (lf 89619862126608) (lf 8560280133385698639910) (lf 13356032135)) (node (lf 127554691580040) (lf 92365419511832) (lf 127554691580040) (lf 127554691580040)) (node (lf 64327135158293) (lf 1135039059573309552) (lf 64327135158293) (lf 64327135158293)) (node (lf 2007225) (lf 1062958376529264710) (lf 2007225) (lf 2007225))) (node (node (lf 13892722831) (lf 819749701120606252) (lf 127557442535506) (lf 13892722831)) (node (lf 133602810945683) (lf 98966516269084) (lf 133602810945683) (lf 133602810945683)) (node (lf 876647) (lf 981897974504915022) (lf 876647) (lf 876647)) (node (lf 2023615) (lf 6567806576947399835656) (lf 2023615) (lf 2023615))) (node (node (lf 100065692762246) (lf 1335360) (lf 9003056064037875679324) (lf 100065692762246)) (node (lf 138001260044443) (lf 11274813480) (lf 138001260044443) (lf 138001260044443)) (node (lf 15638257833) (lf 14966489108) (lf 15638257833) (lf 15638257833)) (node (lf 3162411) (lf 7748461250260765179916) (lf 3162411) (lf 3162411))) (node (node (lf 1826971) (lf 8043537100045640073232) (lf 1826971) (lf 1826971)) (node (lf 1908945) (lf 94564443127852) (lf 1908945) (lf 1908945)) (node (lf 13577312605488510992464) (lf 1564732) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3490139) (lf 13556596772) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335429) (lf 3309933) (lf 1098986069003108388) (lf 1335429)) (node (lf 352291) (lf 98965710700560) (lf 352291) (lf 352291)) (node (lf 100949364644900102929465358) (lf 1135002771931004974) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577896691) (lf 16376389748) (lf 16577896691) (lf 16577896691))) (node (node (lf 1812045835) (lf 131954482479128) (lf 107764085456946) (lf 1812045835)) (node (lf 1417261) (lf 12080381976) (lf 1417261) (lf 1417261)) (node (lf 121510733439179) (lf 1135009369000771642) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846119099) (lf 1044950575089516626) (lf 16846119099) (lf 16846119099))) (node (node (lf 720655664502898824) (lf 107214061338670) (lf 936856480001851452) (lf 720655664502898824)) (node (lf 31339772796967) (lf 119857237147676) (lf 31339772796967) (lf 31339772796967)) (node (lf 1876069) (lf 12818907144) (lf 1876069) (lf 1876069)) (node (lf 3293443) (lf 7748515291257270468616) (lf 3293443) (lf 3293443))) (node (node (lf 14698127515) (lf 16107724912) (lf 14698127515) (lf 14698127515)) (node (lf 1564859) (lf 1134999473396285480) (lf 1564859) (lf 1564859)) (node (lf 16846250155) (lf 122607492284452) (lf 16846250155) (lf 16846250155)) (node (lf 3522871) (lf 111060607123476) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630585349) (lf 3219847) (lf 97867675353126) (lf 4630585349)) (node (lf 127005338443943) (lf 9664380944) (lf 127005338443943) (lf 127005338443943)) (node (lf 62127843434513) (lf 102266661666874) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980549875) (lf 936853738202202168) (lf 16980549875) (lf 16980549875))) (node (node (lf 24740957921293) (lf 89620667432988) (lf 13556596796) (lf 24740957921293)) (node (lf 129753983303820) (lf 14630469656) (lf 129753983303820) (lf 129753983303820)) (node (lf 68725718605853) (lf 119852807913536) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224719069) (lf 7231754255613330292744) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14161207443) (lf 12080930912) (lf 8117459212916736180292) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 8855211866882985787432) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16443547845) (lf 1099000913752653832) (lf 16443547845) (lf 16443547845)) (node (lf 3457297) (lf 9395535884) (lf 3457297) (lf 3457297))) (node (node (lf 86322065875085) (lf 138551552344150) (lf 86322065875085) (lf 86322065875085)) (node (lf 1728707) (lf 98967589912620) (lf 1728707) (lf 1728707)) (node (lf 139104127590573) (lf 134153237332004) (lf 139104127590573) (lf 139104127590573)) (node (lf 3260741) (lf 7674737328758622568468) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4764803079) (lf 98966986424336) (lf 990883183661121574) (lf 4764803079)) (node (lf 57728185999399) (lf 756690501989793816) (lf 57728185999399) (lf 57728185999399)) (node (lf 102158438020455122562727954) (lf 16912908412) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577781943) (lf 1004423676336767044) (lf 16577781943) (lf 16577781943))) (node (node (lf 774704907278172292) (lf 92369916166184) (lf 120959567364166) (lf 774704907278172292)) (node (lf 1071961176664227982) (lf 810742501396021276) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 778319) (lf 16107044948) (lf 778319) (lf 778319)) (node (lf 115457138689183988937637950) (lf 1062924286098178056) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 98966046916740) (lf 1080971125167358006) (lf 8117504250012521594950) (lf 98966046916740)) (node (lf 101717040857256) (lf 819747495453573160) (lf 101717040857256) (lf 101717040857256)) (node (lf 9076870068535266164902) (lf 1004417075508805644) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490079) (lf 107761535320076) (lf 3490079) (lf 3490079))) (node (node (lf 221207) (lf 810733704497561616) (lf 221207) (lf 221207)) (node (lf 14027382981) (lf 94564442964012) (lf 14027382981) (lf 14027382981)) (node (lf 16175194287) (lf 909832139498405930) (lf 16175194287) (lf 16175194287)) (node (lf 3342673) (lf 1044926379994693668) (lf 3342673) (lf 3342673)))) (node (node (node (lf 22541129293831) (lf 94568939094040) (lf 11408998442) (lf 22541129293831)) (node (lf 1400875) (lf 819749693805658136) (lf 1400875) (lf 1400875)) (node (lf 64327135043605) (lf 1080963973643763766) (lf 64327135043605) (lf 64327135043605)) (node (lf 1908921) (lf 1004417079669555274) (lf 1908921) (lf 1908921))) (node (node (lf 13892706439) (lf 11544059948) (lf 134155183489116) (lf 13892706439)) (node (lf 6863008549520194945170) (lf 100066027552796) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1892581) (lf 9298239990318203011150) (lf 1892581) (lf 1892581)) (node (lf 2105473) (lf 107761266884616) (lf 2105473) (lf 2105473))) (node (node (lf 10330320810210796666888) (lf 10939449408) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1126004372998013082) (lf 92365419708456) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15638241449) (lf 891817739512496148) (lf 15638241449) (lf 15638241449)) (node (lf 3375405) (lf 9932406804) (lf 3375405) (lf 3375405))) (node (node (lf 8191210140627507527822) (lf 6420241635954756255760) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663051) (lf 1080958476085887020) (lf 1663051) (lf 1663051)) (node (lf 132507192107241) (lf 14966882372) (lf 132507192107241) (lf 132507192107241)) (node (lf 3440993) (lf 15570108452) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 90117) (lf 3162467) (lf 990893079265738788) (lf 90117)) (node (lf 6509830173) (lf 7600833256674315042832) (lf 6509830173) (lf 6509830173)) (node (lf 120410416439435) (lf 12081020974) (lf 120410416439435) (lf 120410416439435)) (node (lf 141303419347153) (lf 13960208464) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 9740061028098481635332) (lf 10939269144) (lf 120957688315946) (lf 9740061028098481635332)) (node (lf 96218878664843) (lf 98967723819032) (lf 96218878664843) (lf 96218878664843)) (node (lf 12617996332616565440534) (lf 131953610063926) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8389615675) (lf 1062972121162809418) (lf 8389615675) (lf 8389615675))) (node (node (lf 44531361882121) (lf 94568939520044) (lf 8117450195821876772914) (lf 44531361882121)) (node (lf 101716973740181) (lf 837755299040804892) (lf 101716973740181) (lf 101716973740181)) (node (lf 1925351) (lf 1826879) (lf 1925351) (lf 1925351)) (node (lf 8657969217) (lf 120955406614536) (lf 8657969217) (lf 8657969217))) (node (node (lf 1269787) (lf 138549404860480) (lf 1269787) (lf 1269787)) (node (lf 33539064438813) (lf 119858042454056) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925227) (lf 1004423673115541524) (lf 1925227) (lf 1925227)) (node (lf 3457327) (lf 1098959680723779604) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597575) (lf 3482023) (lf 1098992666072973348) (lf 1597575)) (node (lf 10773096719422698307588) (lf 100065222246416) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 131405666967695) (lf 927837187193028654) (lf 131405666967695) (lf 131405666967695)) (node (lf 16577880243) (lf 945860937054306354) (lf 16577880243) (lf 16577880243))) (node (node (lf 9597722763) (lf 98966515769372) (lf 107764488110136) (lf 9597722763)) (node (lf 59927477723179) (lf 100062001020952) (lf 59927477723179) (lf 59927477723179)) (node (lf 9224371956933029675210) (lf 102261024522298) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329366077) (lf 1062972122370768988) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 936836693155217544) (lf 1135014320159031342) (lf 990900775847247932) (lf 936836693155217544)) (node (lf 30239992635415) (lf 85768350105628) (lf 30239992635415) (lf 30239992635415)) (node (lf 7852630117) (lf 882810539452432392) (lf 7852630117) (lf 7852630117)) (node (lf 3178761) (lf 8117504215927661133832) (lf 3178761) (lf 3178761))) (node (node (lf 14698373275) (lf 981897981551394894) (lf 14698373275) (lf 14698373275)) (node (lf 96718788228421268288241696) (lf 9298239969427482083368) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13429788193594314408036) (lf 122608834625572) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3350935) (lf 129752305074196) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3539325) (lf 111061815083046) (lf 4630683653)) (node (lf 127005875298439) (lf 927820693847523344) (lf 127005875298439) (lf 127005875298439)) (node (lf 14027448465) (lf 12080283712) (lf 14027448465) (lf 14027448465)) (node (lf 16443547829) (lf 1098983324787834936) (lf 16443547829) (lf 16443547829))) (node (node (lf 86321394720907) (lf 878296496611885096) (lf 15838576700) (lf 86321394720907)) (node (lf 61026049810471) (lf 138546787287064) (lf 61026049810471) (lf 61026049810471)) (node (lf 139103053766813) (lf 131948912312384) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153060609606975708) (lf 7748299118475156291592) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1220629) (lf 138550545711171) (lf 8560226106682844512324) (lf 1220629)) (node (lf 1515577) (lf 95668786282536) (lf 1515577) (lf 1515577)) (node (lf 7047274535) (lf 860280996711710732) (lf 7047274535) (lf 7047274535)) (node (lf 3326229) (lf 1098955282677268492) (lf 3326229) (lf 3326229))) (node (node (lf 121506840682637) (lf 131954482479200) (lf 121506840682637) (lf 121506840682637)) (node (lf 11953940565910645915652) (lf 819749694476828716) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1135037413930598572) (lf 1004410480183771174) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3293511) (lf 9002956945263654748180) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10134560903) (lf 10939924496) (lf 9002893904764476096550) (lf 10134560903)) (node (lf 57728185999369) (lf 774711497837576216) (lf 57728185999369) (lf 57728185999369)) (node (lf 1089990970752647314) (lf 131953475846228) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577798329) (lf 1004413780866187334) (lf 16577798329) (lf 16577798329))) (node (node (lf 3154255887) (lf 107213658783784) (lf 129755928952906) (lf 3154255887)) (node (lf 11289920813158002606098) (lf 7600842270470639566876) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 12986944728738600452128) (lf 16912449622) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2105535) (lf 7305658325498614562824) (lf 2105535) (lf 2105535))) (node (node (lf 1677910023) (lf 107214866645050) (lf 8560235120479169036368) (lf 1677910023)) (node (lf 67624059232299) (lf 9297978760649094119464) (lf 67624059232299) (lf 67624059232299)) (node (lf 1621353597059760168) (lf 1062972117002059788) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3260709) (lf 127552744914956) (lf 3260709) (lf 3260709))) (node (node (lf 1319063) (lf 6346436645261274316816) (lf 1319063) (lf 1319063)) (node (lf 15637995657) (lf 11543429164) (lf 15637995657) (lf 15637995657)) (node (lf 16040714415) (lf 1098983323848310826) (lf 16040714415) (lf 16040714415)) (node (lf 3424597) (lf 945849385739436068) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 155655) (lf 3342691) (lf 120952453562404) (lf 155655)) (node (lf 4362346513) (lf 810743600102359056) (lf 4362346513) (lf 4362346513)) (node (lf 1053962173196812426) (lf 1135006073821823022) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1153054011731837136) (lf 14765514844) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 11342520455) (lf 1597464) (lf 7231952432688632627242) (lf 11342520455)) (node (lf 102816082649227) (lf 981880382318559256) (lf 102816082649227) (lf 102816082649227)) (node (lf 51133398278219) (lf 1080963973643943990) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599019) (lf 1004423677142073424) (lf 16980599019) (lf 16980599019))) (node (node (lf 10035389081661512728584) (lf 1135001675037114412) (lf 1098979471933276216) (lf 10035389081661512728584)) (node (lf 101167217918100) (lf 85767544635420) (lf 101167217918100) (lf 101167217918100)) (node (lf 1990891) (lf 860264503768612872) (lf 1990891) (lf 1990891)) (node (lf 2105585) (lf 828737102253850632) (lf 2105585) (lf 2105585))) (node (node (lf 3959644179) (lf 688163) (lf 3959644179) (lf 3959644179)) (node (lf 68723839311917) (lf 927833887852838952) (lf 68723839311917) (lf 68723839311917)) (node (lf 16040960235) (lf 122606686879780) (lf 16040960235) (lf 16040960235)) (node (lf 3195187) (lf 7748380189865518874644) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1335443) (lf 3195253) (lf 1098999263142838308) (lf 1335443)) (node (lf 10773348923200854310916) (lf 9297996761853464100880) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8191291231262545068174) (lf 100067638247478) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9224480056519836713138) (lf 1062954527366152242) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11476787339) (lf 819744752848519196) (lf 115461069619256) (lf 11476787339)) (node (lf 59926403915789) (lf 524312) (lf 59926403915789) (lf 59926403915789)) (node (lf 9224371956382669815962) (lf 13825065024) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658288700) (lf 1099005865245966440) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5570256915) (lf 12080930880) (lf 990906273405468732) (lf 5570256915)) (node (lf 93696104730989123407757334) (lf 810742502201327656) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7852564517) (lf 909832137216704520) (lf 7852564517) (lf 7852564517)) (node (lf 3326217) (lf 9002956938666584981512) (lf 3326217) (lf 3326217))) (node (node (lf 33537050976269) (lf 1080977173353726030) (lf 33537050976269) (lf 33537050976269)) (node (lf 565315) (lf 7600842279266732589100) (lf 565315) (lf 565315)) (node (lf 13429788193594314358828) (lf 122609505796132) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3473729) (lf 7748461254658811691028) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221568645) (lf 3506559) (lf 127554489745446) (lf 13221568645)) (node (lf 8486322021408760414342) (lf 79170609250320) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1728595) (lf 138550545711168) (lf 1728595) (lf 1728595)) (node (lf 7986896983) (lf 122610311200828) (lf 7986896983) (lf 7986896983))) (node (node (lf 95117487743109) (lf 878304193193394216) (lf 114362363281476) (lf 95117487743109)) (node (lf 91277957943849737030778894) (lf 92369446043676) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 138553297944732) (lf 13825130574) (lf 138553297944732) (lf 138553297944732)) (node (lf 1056891) (lf 828737101985251336) (lf 1056891) (lf 1056891))) (node (node (lf 10182981044251920580612) (lf 13087719478) (lf 9002956971651933814852) (lf 10182981044251920580612)) (node (lf 35737953443865) (lf 98967321313320) (lf 35737953443865) (lf 35737953443865)) (node (lf 16577798375) (lf 860288693293219852) (lf 16577798375) (lf 16577798375)) (node (lf 3490073) (lf 6789167508031340363788) (lf 3490073) (lf 3490073))) (node (node (lf 990879889489084564) (lf 98965710372880) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 47834057990151) (lf 8855256905078282829868) (lf 47834057990151) (lf 47834057990151)) (node (lf 7584211047) (lf 1099000915765919782) (lf 7584211047) (lf 7584211047)) (node (lf 3293515) (lf 11140382756) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13355835527) (lf 107212048072720) (lf 8560226090190170095654) (lf 13355835527)) (node (lf 128105521160329) (lf 11274616856) (lf 128105521160329) (lf 128105521160329)) (node (lf 51132995624981) (lf 119858847809626) (lf 51132995624981) (lf 51132995624981)) (node (lf 17248985273) (lf 1004418178912763974) (lf 17248985273) (lf 17248985273))) (node (node (lf 9731956875) (lf 1135014319756378152) (lf 129756331606096) (lf 9731956875)) (node (lf 133602945179827) (lf 12080873500) (lf 133602945179827) (lf 133602945179827)) (node (lf 843877) (lf 16107044960) (lf 843877) (lf 843877)) (node (lf 2056383) (lf 8560036922513145774088) (lf 2056383) (lf 2056383))) (node (node (lf 5838921751) (lf 1080971125435793466) (lf 8560280157574954451026) (lf 5838921751)) (node (lf 102816351084699) (lf 837761896110571560) (lf 102816351084699) (lf 102816351084699)) (node (lf 16175145191) (lf 122605478903828) (lf 16175145191) (lf 16175145191)) (node (lf 3211559) (lf 828739301277106188) (lf 3211559) (lf 3211559))) (node (node (lf 1269911) (lf 92368640737296) (lf 1269911) (lf 1269911)) (node (lf 1908933) (lf 138550008840236) (lf 1908933) (lf 1908933)) (node (lf 70926084153425) (lf 12819300408) (lf 70926084153425) (lf 70926084153425)) (node (lf 3490135) (lf 491556) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1106053) (lf 3342697) (lf 990899676335603748) (lf 1106053)) (node (lf 10805805200) (lf 783705506442493968) (lf 10805805200) (lf 10805805200)) (node (lf 61028331806791) (lf 11677466670) (lf 61028331806791) (lf 61028331806791)) (node (lf 7852679251) (lf 15839256684) (lf 7852679251) (lf 7852679251))) (node (node (lf 11342585993) (lf 13086933016) (lf 8117450191423830261802) (lf 11342585993)) (node (lf 8633859947400709554314) (lf 1474584) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 104575551798932480008470554) (lf 102260219052090) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846315707) (lf 1099000918584492112) (lf 16846315707) (lf 16846315707))) (node (node (lf 88520417976457) (lf 11678277678) (lf 8117504242315940200504) (lf 88520417976457)) (node (lf 134152566751380) (lf 113260167282716) (lf 134152566751380) (lf 134152566751380)) (node (lf 1990819) (lf 122604673597448) (lf 1990819) (lf 1990819)) (node (lf 3219847) (lf 936823494652952584) (lf 3219847) (lf 3219847))) (node (node (lf 10537361555) (lf 14631329882) (lf 10537361555) (lf 10537361555)) (node (lf 516155) (lf 9298086847040151207976) (lf 516155) (lf 516155)) (node (lf 16040943819) (lf 1564708) (lf 16040943819) (lf 16040943819)) (node (lf 3424567) (lf 9932603412) (lf 3424567) (lf 3424567)))) (node (node (node (lf 872488965) (lf 3252619) (lf 93469628776486) (lf 872488965)) (node (lf 88859811120682653817520134) (lf 1134986279256588304) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1712209) (lf 1080963978207559734) (lf 1712209) (lf 1712209)) (node (lf 1675403390463279188) (lf 1004410481391730744) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 1155085) (lf 927848736091652124) (lf 134152767569976) (lf 1155085)) (node (lf 11611226252) (lf 138546787123224) (lf 11611226252) (lf 11611226252)) (node (lf 53332555816989) (lf 786496) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067245789) (lf 630578717038575624) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12013707411) (lf 13087703126) (lf 1044956066809086012) (lf 12013707411)) (node (lf 101717107859607) (lf 94569274638376) (lf 101717107859607) (lf 101717107859607)) (node (lf 15638241477) (lf 1044940126038065160) (lf 15638241477) (lf 15638241477)) (node (lf 3326221) (lf 666609713080860684) (lf 3326221) (lf 3326221))) (node (node (lf 85837127537679366701088780) (lf 119859854393430) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1614019) (lf 837768498280611884) (lf 1614019) (lf 1614019)) (node (lf 139104396091621) (lf 127556167467044) (lf 139104396091621) (lf 139104396091621)) (node (lf 3178821) (lf 8117450179329202356244) (lf 3178821) (lf 3178821)))) (node (node (node (lf 882786900221427845) (lf 878294295977984016) (lf 8117396146029278461990) (lf 882786900221427845)) (node (lf 22542605918217) (lf 1134986279256752144) (lf 22542605918217) (lf 22542605918217)) (node (lf 63228026216531) (lf 14631207002) (lf 63228026216531) (lf 63228026216531)) (node (lf 2023655) (lf 1004413780731969604) (lf 2023655) (lf 2023655))) (node (node (lf 702640716170477700) (lf 11274838056) (lf 129755526299716) (lf 702640716170477700)) (node (lf 855780147877691534) (lf 756690505747988508) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 794719) (lf 704596) (lf 794719) (lf 794719)) (node (lf 1007727) (lf 936823494652755976) (lf 1007727) (lf 1007727))) (node (node (lf 810733704834072708) (lf 100066497658934) (lf 9003056050843736145988) (lf 810733704834072708)) (node (lf 12416639157) (lf 98967321575464) (lf 12416639157) (lf 12416639157)) (node (lf 16577781959) (lf 891817738975625228) (lf 16577781959) (lf 16577781959)) (node (lf 3522845) (lf 9002776796880513089548) (lf 3522845) (lf 3522845))) (node (node (lf 270363) (lf 79170474541072) (lf 270363) (lf 270363)) (node (lf 13893165191) (lf 11543248940) (lf 13893165191) (lf 13893165191)) (node (lf 16175194347) (lf 105014769451050) (lf 16175194347) (lf 16175194347)) (node (lf 3539279) (lf 909818389160312868) (lf 3539279) (lf 3539279)))) (node (node (node (lf 7305658333200028598407) (lf 107212048171024) (lf 8707908129171172032550) (lf 7305658333200028598407)) (node (lf 1044936279962468488) (lf 1080956277062172696) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 64327672045637) (lf 102266795671606) (lf 64327672045637) (lf 64327672045637)) (node (lf 2105577) (lf 1062972120894373958) (lf 2105577) (lf 2105577))) (node (node (lf 11745222795) (lf 837764099630121004) (lf 134154512400466) (lf 11745222795)) (node (lf 102816619585683) (lf 1080962877085319196) (lf 102816619585683) (lf 102816619585683)) (node (lf 942183) (lf 113256140800078) (lf 942183) (lf 942183)) (node (lf 1958111) (lf 97865662087176) (lf 1958111) (lf 1958111))) (node (node (lf 31337759301641) (lf 548928) (lf 31337759301641) (lf 31337759301641)) (node (lf 855786745484361882) (lf 927833887450071080) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16175145189) (lf 1004400583371014164) (lf 16175145189) (lf 16175145189)) (node (lf 3244331) (lf 8560117989505461846028) (lf 3244331) (lf 3244331))) (node (node (lf 1237135) (lf 756683908678221840) (lf 1237135) (lf 1237135)) (node (lf 1712265) (lf 1135001672419541036) (lf 1712265) (lf 1712265)) (node (lf 13577380161132323242064) (lf 778300) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3318163) (lf 13959299108) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3342701) (lf 936859778536783908) (lf 1597573)) (node (lf 417827) (lf 12080775184) (lf 417827) (lf 417827)) (node (lf 100949364644900102929432590) (lf 11677630510) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846332147) (lf 860288695843356722) (lf 16846332147) (lf 16846332147))) (node (node (lf 2885787659) (lf 756694358065217564) (lf 114361155321906) (lf 2885787659)) (node (lf 33538124898341) (lf 131953475846168) (lf 33538124898341) (lf 33538124898341)) (node (lf 138003542139091) (lf 12482936890) (lf 138003542139091) (lf 138003542139091)) (node (lf 9298289549712696230074) (lf 1062964973599031378) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 7674566190327676371080) (lf 107214061355054) (lf 990899676335603772) (lf 7674566190327676371080)) (node (lf 31339772796951) (lf 10469769244) (lf 31339772796951) (lf 31339772796951)) (node (lf 7315726437) (lf 14966390792) (lf 7315726437) (lf 7315726437)) (node (lf 3318163) (lf 8117450172732132589576) (lf 3318163) (lf 3318163))) (node (node (lf 12550627475) (lf 16912769148) (lf 12550627475) (lf 12550627475)) (node (lf 1564855) (lf 1134999473396301864) (lf 1564855) (lf 1564855)) (node (lf 15772246187) (lf 14965768228) (lf 15772246187) (lf 15772246187)) (node (lf 3178809) (lf 114359142055956) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1409392645) (lf 3375485) (lf 101166210285606) (lf 1409392645)) (node (lf 100616656707719) (lf 9664462864) (lf 100616656707719) (lf 100616656707719)) (node (lf 62128917192721) (lf 102266661765178) (lf 62128917192721) (lf 62128917192721)) (node (lf 16443662517) (lf 1004417078461595704) (lf 16443662517) (lf 16443662517))) (node (node (lf 80999653353768227677749252) (lf 107212853477404) (lf 13959299132) (lf 80999653353768227677749252)) (node (lf 129753983303820) (lf 786456) (lf 129753983303820) (lf 129753983303820)) (node (lf 68725987057749) (lf 6443139136) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224653533) (lf 666607514057605128) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12013756563) (lf 13087703136) (lf 7674755369545411149892) (lf 12013756563)) (node (lf 9076653869361651925158) (lf 9297933724652820332584) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1099008067021611204) (lf 860268902083624972) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3490065) (lf 828739301008506892) (lf 3490065) (lf 3490065))) (node (node (lf 121506572230805) (lf 119859854442586) (lf 121506572230805) (lf 121506572230805)) (node (lf 1613893) (lf 981883686356729900) (lf 1613893) (lf 1613893)) (node (lf 1135039063399416036) (lf 134155384815652) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3293509) (lf 8117504222524730900500) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4764852231) (lf 107214464483344) (lf 1044926379994873894) (lf 4764852231)) (node (lf 57727112241161) (lf 98966515712024) (lf 57727112241161) (lf 57727112241161)) (node (lf 133605361344659) (lf 113261777944654) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577896681) (lf 1044942878508122180) (lf 16577896681) (lf 16577896681))) (node (node (lf 774704907479523460) (lf 107213658685480) (lf 127556637229126) (lf 774704907479523460)) (node (lf 8781505959233624260750) (lf 94568469331996) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1827035) (lf 16912449620) (lf 1827035) (lf 1827035)) (node (lf 2105595) (lf 91268592222216) (lf 2105595) (lf 2105595))) (node (node (lf 810733704834072708) (lf 102265520652346) (lf 9002947965552190685254) (lf 810733704834072708)) (node (lf 1531963) (lf 100066832859176) (lf 1531963) (lf 1531963)) (node (lf 1908841) (lf 945860934504169484) (lf 1908841) (lf 1908841)) (node (lf 3522847) (lf 108861046964236) (lf 3522847) (lf 3522847))) (node (node (lf 221199) (lf 6715317483540607893520) (lf 221199) (lf 221199)) (node (lf 1630405) (lf 1080958476085624876) (lf 1630405) (lf 1630405)) (node (lf 16040943823) (lf 990896932791222314) (lf 16040943823) (lf 16040943823)) (node (lf 3162451) (lf 1062940778772611108) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13745036271621) (lf 107213926793240) (lf 107763548586026) (lf 13745036271621)) (node (lf 32438747504683) (lf 94562295316504) (lf 32438747504683) (lf 32438747504683)) (node (lf 12544308438262509879316) (lf 1135007169977516086) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1153056760913526968) (lf 1004418179181199434) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 13892968591) (lf 107213927120940) (lf 129757942218856) (lf 13892968591)) (node (lf 8929061901273753084066) (lf 819740900531290140) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1925349) (lf 1080983764853276756) (lf 1925349) (lf 1925349)) (node (lf 8658067569) (lf 108860778528776) (lf 8658067569) (lf 8658067569))) (node (node (lf 10330428900450345598996) (lf 119857706909760) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 9224227823600260169882) (lf 1080956277062369320) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1974505) (lf 1004411578487455764) (lf 1974505) (lf 1974505)) (node (lf 3391789) (lf 882786895388770324) (lf 3391789) (lf 3391789))) (node (node (lf 1318945) (lf 810742500590714896) (lf 1318945) (lf 1318945)) (node (lf 58829979639883) (lf 1135001672419639340) (lf 58829979639883) (lf 58829979639883)) (node (lf 132507192107217) (lf 13289119814) (lf 132507192107217) (lf 132507192107217)) (node (lf 3473761) (lf 15838576676) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 155653) (lf 3195235) (lf 1044936275599491108) (lf 155653)) (node (lf 2214797329) (lf 774698307187736592) (lf 2214797329) (lf 2214797329)) (node (lf 1053962173398212802) (lf 98967724130350) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 9445818464107210014928) (lf 14966980688) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 9740061028098951421956) (lf 286744) (lf 127554758180906) (lf 9740061028098951421956)) (node (lf 129204361732267) (lf 819750793317302296) (lf 129204361732267) (lf 129204361732267)) (node (lf 12618104422856248672278) (lf 138550679928886) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8255266907) (lf 1099000918181838922) (lf 8255266907) (lf 8255266907))) (node (node (lf 10035172900632860393480) (lf 107213927219244) (lf 882806686598266936) (lf 10035172900632860393480)) (node (lf 134702591025331) (lf 8855274910680699322396) (lf 134702591025331) (lf 134702591025331)) (node (lf 1990887) (lf 122608834625599) (lf 1990887) (lf 1990887)) (node (lf 8657838145) (lf 127552476479496) (lf 8657838145) (lf 8657838145))) (node (node (lf 1946378259) (lf 138546787147840) (lf 1946378259) (lf 1946378259)) (node (lf 68723570860077) (lf 11275075624) (lf 68723570860077) (lf 68723570860077)) (node (lf 7315742795) (lf 1044940126843371540) (lf 7315742795) (lf 7315742795)) (node (lf 3506479) (lf 91269397528596) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1204363) (lf 3506545) (lf 990907372917112868) (lf 1204363)) (node (lf 10773348923201055662114) (lf 819734302656217104) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 131405532717255) (lf 1135002771931168814) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315731) (lf 1004418177570586674) (lf 16846315731) (lf 16846315731))) (node (node (lf 10403029131) (lf 98966986522652) (lf 108863999754296) (lf 10403029131)) (node (lf 59926403964941) (lf 1135007169977434136) (lf 59926403964941) (lf 59926403964941)) (node (lf 8191345281055680184474) (lf 1135009369000935482) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329235005) (lf 1098999268176199772) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1204243) (lf 107214598996022) (lf 1098987168514752572) (lf 1204243)) (node (lf 65424633258023) (lf 1134992876326518812) (lf 65424633258023) (lf 65424633258023)) (node (lf 7315693637) (lf 1004410478170505224) (lf 7315693637) (lf 7315693637)) (node (lf 3211529) (lf 8560226073697495678984) (lf 3211529) (lf 3211529))) (node (node (lf 1286173) (lf 113260637192270) (lf 1286173) (lf 1286173)) (node (lf 11806492703664705601568) (lf 6862972516317008347180) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13429734148749317144620) (lf 111063492804644) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3375425) (lf 134150351650836) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630814725) (lf 3359103) (lf 114360350015526) (lf 4630814725)) (node (lf 6715398561535624495238) (lf 8043708236831480463376) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 132505178595473) (lf 12080300096) (lf 132505178595473) (lf 132505178595473)) (node (lf 139104664461493) (lf 122609103093820) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 95117487743115) (lf 878297596123529256) (lf 16375513148) (lf 95117487743115)) (node (lf 11142112669538808283150) (lf 810740302372732956) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16913244378) (lf 138546787385408) (lf 16913244378) (lf 16913244378)) (node (lf 1153060609606910172) (lf 9002677715489687502856) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 46730922074131) (lf 138551552802940) (lf 9002947964452679057476) (lf 46730922074131)) (node (lf 35737953558569) (lf 9297942731852075089960) (lf 35737953558569) (lf 35737953558569)) (node (lf 7449927751) (lf 12818939916) (lf 7449927751) (lf 7449927751)) (node (lf 3375385) (lf 6272640659568023879692) (lf 3375385) (lf 3375385))) (node (node (lf 121506572181645) (lf 138551552344160) (lf 121506572181645) (lf 121506572181645)) (node (lf 11953940565910645915652) (lf 100067101294636) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1135039063399366828) (lf 1004413778718703654) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3342663) (lf 8560280123490093989908) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208302727) (lf 13087408144) (lf 7674737338654227218470) (lf 11208302727)) (node (lf 101716168335497) (lf 783718697226534936) (lf 101716168335497) (lf 101716168335497)) (node (lf 1089990970752647314) (lf 138550545711188) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2023609) (lf 936857586962661446) (lf 2023609) (lf 2023609))) (node (node (lf 5301739535) (lf 1080971124227833896) (lf 115462680232016) (lf 5301739535)) (node (lf 11289920815357025861650) (lf 783712102706954268) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 12987084341976450695200) (lf 14630518874) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056439) (lf 7453232278088559411208) (lf 2056439) (lf 2056439))) (node (node (lf 3691192343) (lf 102265520914490) (lf 8560280156475442823248) (lf 3691192343)) (node (lf 32439015923739) (lf 837761893963087912) (lf 32439015923739) (lf 32439015923739)) (node (lf 1621357445551800360) (lf 1098983321835044876) (lf 1621357445551800360) (lf 1621357445551800360)) (node (lf 3309861) (lf 129751768203276) (lf 3309861) (lf 3309861))) (node (node (lf 1319055) (lf 810740301567426576) (lf 1319055) (lf 1319055)) (node (lf 1712325) (lf 119858310889516) (lf 1712325) (lf 1712325)) (node (lf 8855513644349823500462) (lf 1099000916034355242) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3359063) (lf 1098971775351734308) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 286727) (lf 3178857) (lf 127550328635428) (lf 286727)) (node (lf 6509830161) (lf 6715398548333900709904) (lf 6509830161) (lf 6509830161)) (node (lf 8634058124478159274122) (lf 100067235512366) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1153054011731804368) (lf 14967079004) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 92918464454789) (lf 113262784528408) (lf 7748461266753439596586) (lf 92918464454789)) (node (lf 129205167055019) (lf 100067638165528) (lf 129205167055019) (lf 129205167055019)) (node (lf 67626206978131) (lf 1135007169977778230) (lf 67626206978131) (lf 67626206978131)) (node (lf 16980599003) (lf 1044949475577888848) (lf 16980599003) (lf 16980599003))) (node (node (lf 10035389081661512712200) (lf 1135001672419401772) (lf 7748515317645549535288) (lf 10035389081661512712200)) (node (lf 134152768102578) (lf 85768349941788) (lf 134152768102578) (lf 134152768102578)) (node (lf 1925315) (lf 1004379691844468744) (lf 1925315) (lf 1925315)) (node (lf 3162371) (lf 8117396129536604045320) (lf 3162371) (lf 3162371))) (node (node (lf 6107127827) (lf 1335380) (lf 6107127827) (lf 6107127827)) (node (lf 68723839311901) (lf 8043708250025619996712) (lf 68723839311901) (lf 68723839311901)) (node (lf 16846266603) (lf 105014769303588) (lf 16846266603) (lf 16846266603)) (node (lf 3227955) (lf 9002758786880050085908) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1597587) (lf 3277173) (lf 1062977062656868388) (lf 1597587)) (node (lf 1368103) (lf 9664200720) (lf 1368103) (lf 1368103)) (node (lf 8781650092566125297806) (lf 12215287862) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2007157) (lf 1062972119552196658) (lf 2007157) (lf 2007157))) (node (node (lf 11476885643) (lf 837759151358033948) (lf 120958627840056) (lf 11476885643)) (node (lf 59927477723149) (lf 5637668888) (lf 59927477723149) (lf 59927477723149)) (node (lf 1810525) (lf 688192) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672121417788) (lf 1099008064269221996) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5570453523) (lf 1474723) (lf 1044949469739221052) (lf 5570453523)) (node (lf 93696104730988573316399126) (lf 6715389554328785485864) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6778560549) (lf 1004413776705437704) (lf 6778560549) (lf 6778560549)) (node (lf 3178765) (lf 8560280116893024223240) (lf 3178765) (lf 3178765))) (node (node (lf 51129237020685) (lf 1135020368882270286) (lf 51129237020685) (lf 51129237020685)) (node (lf 581699) (lf 783720899605282860) (lf 581699) (lf 581699)) (node (lf 139104396091627) (lf 115461539381284) (lf 139104396091627) (lf 139104396091627)) (node (lf 3506497) (lf 9002839851673342902292) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10000375941) (lf 3539327) (lf 129753513033766) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 981863889644453904) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 50033618231379) (lf 13825900622) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986896951) (lf 127556167467068) (lf 7986896951) (lf 7986896951))) (node (node (lf 95118293082253) (lf 92369916002344) (lf 115461874925636) (lf 95118293082253)) (node (lf 96218744414351) (lf 7600815248872875294748) (lf 96218744414351) (lf 96218744414351)) (node (lf 138553297944732) (lf 119860592590926) (lf 138553297944732) (lf 138553297944732)) (node (lf 1056887) (lf 74770817515528) (lf 1056887) (lf 1056887))) (node (node (lf 10182981046450943836164) (lf 927848737836482614) (lf 8560280149878373056580) (lf 10182981046450943836164)) (node (lf 1405154423445192728) (lf 12080971816) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 15638257831) (lf 122604942229516) (lf 15638257831) (lf 15638257831)) (node (lf 3522841) (lf 7231889365801174908940) (lf 3522841) (lf 3522841))) (node (node (lf 990879889489084556) (lf 79169132363792) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12027736546106338197510) (lf 837764092986343468) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584211023) (lf 12819185706) (lf 7584211023) (lf 7584211023)) (node (lf 3359055) (lf 828753594659684388) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11208417415) (lf 107212048089104) (lf 9002947947960004640806) (lf 11208417415)) (node (lf 101166412513416) (lf 92364614205464) (lf 101166412513416) (lf 101166412513416)) (node (lf 64327135158341) (lf 131953475846240) (lf 64327135158341) (lf 64327135158341)) (node (lf 2007273) (lf 1004423676470984774) (lf 2007273) (lf 2007273))) (node (node (lf 9731956871) (lf 98967590559788) (lf 134154378182736) (lf 9731956871)) (node (lf 102816485367955) (lf 927840489754443804) (lf 102816485367955) (lf 102816485367955)) (node (lf 876645) (lf 16912449632) (lf 876645) (lf 876645)) (node (lf 2023663) (lf 8707610875103090622472) (lf 2023663) (lf 2023663))) (node (node (lf 12282159251) (lf 1135009371618508858) (lf 9003002015344788996178) (lf 12282159251)) (node (lf 138001260109995) (lf 8855274917277769089064) (lf 138001260109995) (lf 138001260109995)) (node (lf 132506789404841) (lf 1004393986301149204) (lf 132506789404841) (lf 132506789404841)) (node (lf 3227943) (lf 7231952416195958210572) (lf 3227943) (lf 3227943))) (node (node (lf 1269903) (lf 7600815242275805528080) (lf 1269903) (lf 1269903)) (node (lf 1613961) (lf 927836087681400876) (lf 1613961) (lf 1613961)) (node (lf 111225898279995991999184976) (lf 12348809272) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3359067) (lf 13153894436) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138821) (lf 3178861) (lf 1044942872669356068) (lf 1138821)) (node (lf 303139) (lf 9297942718657935556624) (lf 303139) (lf 303139)) (node (lf 44535523106831) (lf 927837185984954414) (lf 44535523106831) (lf 44535523106831)) (node (lf 7852679219) (lf 15839518828) (lf 7852679219) (lf 7852679219))) (node (node (lf 756683911430455428) (lf 10939531288) (lf 101167015591986) (lf 756683911430455428)) (node (lf 8633913990596238000266) (lf 113261777895448) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 104576584825608357357961242) (lf 102261024358458) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250203) (lf 990907379560972370) (lf 16846250203) (lf 16846250203))) (node (node (lf 114908697043081) (lf 13087653934) (lf 9002956965054864048184) (lf 114908697043081)) (node (lf 134152768102548) (lf 10469670940) (lf 134152768102548) (lf 134152768102548)) (node (lf 1597603) (lf 1004393985495842824) (lf 1597603) (lf 1597603)) (node (lf 3227907) (lf 990866690986704904) (lf 3227907) (lf 3227907))) (node (node (lf 10537361547) (lf 1335392) (lf 10537361547) (lf 10537361547)) (node (lf 516151) (lf 92365419872296) (lf 516151) (lf 516151)) (node (lf 16040943787) (lf 1826852) (lf 16040943787) (lf 16040943787)) (node (lf 3473719) (lf 107762072190996) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 765703200144965670) (lf 1409359877)) (node (lf 100617059377319) (lf 113259361976336) (lf 100617059377319) (lf 100617059377319)) (node (lf 62128917192783) (lf 102266661503034) (lf 62128917192783) (lf 62128917192783)) (node (lf 13724936101522781798484) (lf 1004411580903374904) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 15944059559947) (lf 981874339434151964) (lf 13153894460) (lf 15944059559947)) (node (lf 15839109290) (lf 13825064984) (lf 15839109290) (lf 15839109290)) (node (lf 68725718605909) (lf 16107044928) (lf 68725718605909) (lf 68725718605909)) (node (lf 139105067180253) (lf 76974940848136) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14161191059) (lf 119858847760419) (lf 1098999263142838332) (lf 14161191059)) (node (lf 135802102669479) (lf 774711500521963560) (lf 135802102669479) (lf 135802102669479)) (node (lf 16443613413) (lf 1062954524547579912) (lf 16443613413) (lf 16443613413)) (node (lf 3375377) (lf 81373255860236) (lf 3375377) (lf 3375377))) (node (node (lf 85837127663781805736280084) (lf 13087014998) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1630403) (lf 98967589748780) (lf 1630403) (lf 1630403)) (node (lf 132507057823917) (lf 129755190755364) (lf 132507057823917) (lf 132507057823917)) (node (lf 3195205) (lf 8560172037099036901396) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1105927) (lf 774708755769425936) (lf 8560118003799113007142) (lf 1105927)) (node (lf 57727112241189) (lf 1134986279256850448) (lf 57727112241189) (lf 57727112241189)) (node (lf 50033618214931) (lf 1474656) (lf 50033618214931) (lf 50033618214931)) (node (lf 2023607) (lf 936856487451033668) (lf 2023607) (lf 2023607))) (node (node (lf 774698310208405636) (lf 13087604776) (lf 134153572876356) (lf 774698310208405636)) (node (lf 1071961176664260774) (lf 8855193845887406506012) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 778331) (lf 14630469716) (lf 778331) (lf 778331)) (node (lf 974959) (lf 990866690986508296) (lf 974959) (lf 974959))) (node (node (lf 85771907383428) (lf 107214598307894) (lf 9003074065242245660740) (lf 85771907383428)) (node (lf 12416639145) (lf 1080962877890625576) (lf 12416639145) (lf 12416639145)) (node (lf 16577781927) (lf 1004411577950584844) (lf 16577781927) (lf 16577781927)) (node (lf 3359007) (lf 101164465455116) (lf 3359007) (lf 3359007))) (node (node (lf 270359) (lf 79171279847440) (lf 270359) (lf 270359)) (node (lf 15503777927) (lf 927836086473326636) (lf 15503777927) (lf 15503777927)) (node (lf 16175194343) (lf 882810541734133802) (lf 16175194343) (lf 16175194343)) (node (lf 3211601) (lf 936839987327189028) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1122313) (lf 1080953530431176720) (lf 97867943788586) (lf 1122313)) (node (lf 1044936279962468488) (lf 1134999473395925016) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 51132995510293) (lf 12214337590) (lf 51132995510293) (lf 51132995510293)) (node (lf 17248886969) (lf 1098987173548294214) (lf 17248886969) (lf 17248886969))) (node (node (lf 13892706443) (lf 878304193461829676) (lf 127558113624156) (lf 13892706443)) (node (lf 133603213631667) (lf 1135006072613863452) (lf 133603213631667) (lf 133603213631667)) (node (lf 942187) (lf 1080977167783460942) (lf 942187) (lf 942187)) (node (lf 1958079) (lf 101164197019656) (lf 1958079) (lf 1958079))) (node (node (lf 31337759285257) (lf 1597504) (lf 31337759285257) (lf 31337759285257)) (node (lf 1126004372998078634) (lf 92364614402088) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 132506789388457) (lf 122605479100436) (lf 132506789388457) (lf 132506789388457)) (node (lf 3260715) (lf 9002839847275296391180) (lf 3260715) (lf 3260715))) (node (node (lf 1564815) (lf 8855193839290336739344) (lf 1564815) (lf 1564815)) (node (lf 1908873) (lf 94564443144236) (lf 1908873) (lf 1908873)) (node (lf 13577380161132323209296) (lf 1826876) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3375457) (lf 14093533220) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 945870276460675108) (lf 1138823)) (node (lf 1368227) (lf 98965710864400) (lf 1368227) (lf 1368227)) (node (lf 114912858300615) (lf 11677728814) (lf 114912858300615) (lf 114912858300615)) (node (lf 16443662547) (lf 1004410480989077554) (lf 16443662547) (lf 16443662547))) (node (node (lf 5033271307) (lf 878294296783290396) (lf 120958225186866) (lf 5033271307)) (node (lf 24741897609229) (lf 138550545711128) (lf 24741897609229) (lf 24741897609229)) (node (lf 138003542139083) (lf 12483035194) (lf 138003542139083) (lf 138003542139083)) (node (lf 2072701) (lf 1062972121699680338) (lf 2072701) (lf 2072701))) (node (node (lf 936828446616682632) (lf 981891932828155950) (lf 1044942872669356092) (lf 936828446616682632)) (node (lf 31339772698647) (lf 131951865233436) (lf 31339772698647) (lf 31339772698647)) (node (lf 7852597349) (lf 860285394489851912) (lf 7852597349) (lf 7852597349)) (node (lf 3326211) (lf 8560172030501967134728) (lf 3326211) (lf 3326211))) (node (node (lf 14698111123) (lf 16913031292) (lf 14698111123) (lf 14698111123)) (node (lf 1564847) (lf 981877084186689576) (lf 1564847) (lf 1564847)) (node (lf 9224444023324234301610) (lf 107764957872164) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3277113) (lf 115458653700116) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2483134469) (lf 3391869) (lf 11140562982) (lf 2483134469)) (node (lf 127005875314855) (lf 131951059927056) (lf 127005875314855) (lf 127005875314855)) (node (lf 1513271052884099088) (lf 1080966177230815290) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 139104664576181) (lf 1004418177973239864) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9887652990688889487364) (lf 1134996726765027356) (lf 14093533244) (lf 9887652990688889487364)) (node (lf 15839109260) (lf 16107044888) (lf 15839109260) (lf 15839109260)) (node (lf 53332555767837) (lf 131948912214080) (lf 53332555767837) (lf 53332555767837)) (node (lf 139104664527069) (lf 81372987424776) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14161240211) (lf 131953476264048) (lf 8117477227315245695044) (lf 14161240211)) (node (lf 9076653869361651925142) (lf 810743601712971816) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1892455) (lf 1004384090159480844) (lf 1892455) (lf 1892455)) (node (lf 3522833) (lf 882782497342259212) (lf 3522833) (lf 3522833))) (node (node (lf 121506572230797) (lf 1080983770423492698) (lf 121506572230797) (lf 121506572230797)) (node (lf 1459221260487139394) (lf 98967590010924) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 9298240007368016167084) (lf 12819152934) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3342661) (lf 8560226080294565445652) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4764917767) (lf 878301992559493136) (lf 1098969576328626214) (lf 4764917767)) (node (lf 31338833158153) (lf 85766202163224) (lf 31338833158153) (lf 31338833158153)) (node (lf 133055538421954) (lf 113261778042958) (lf 133055538421954) (lf 133055538421954)) (node (lf 2023669) (lf 1062957277017636932) (lf 2023669) (lf 2023669))) (node (node (lf 1171471) (lf 107213658701864) (lf 129755660517446) (lf 1171471)) (node (lf 1466419) (lf 774704904257503260) (lf 1466419) (lf 1466419)) (node (lf 1827023) (lf 14630469718) (lf 1827023) (lf 1827023)) (node (lf 2105591) (lf 6789149491433807593480) (lf 2105591) (lf 2105591))) (node (node (lf 98966516703364) (lf 12483584058) (lf 8117513257211776352326) (lf 98966516703364)) (node (lf 33539064487979) (lf 819747496795750440) (lf 33539064487979) (lf 33539064487979)) (node (lf 1621357445551800420) (lf 1004418175020449804) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3178789) (lf 114358605185036) (lf 3178789) (lf 3178789))) (node (node (lf 188431) (lf 702640711002193936) (lf 188431) (lf 188431)) (node (lf 1712327) (lf 1135001672419377196) (lf 1712327) (lf 1712327)) (node (lf 16040943791) (lf 1044940128319766570) (lf 16040943791) (lf 16040943791)) (node (lf 3277139) (lf 11408850980) (lf 3277139) (lf 3277139)))) (node (node (node (lf 22541666230281) (lf 107214061027352) (lf 108863060230186) (lf 22541666230281)) (node (lf 90068884478223274941366282) (lf 11543085080) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12544308438262509764628) (lf 12214501430) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2056315) (lf 1004423676739420234) (lf 2056315) (lf 2056315))) (node (node (lf 7600842263877932630150) (lf 107213927137324) (lf 134155988795496) (lf 7600842263877932630150)) (node (lf 8929043885775664726162) (lf 837755296893321244) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1990885) (lf 131948912312404) (lf 1990885) (lf 1990885)) (node (lf 8658067553) (lf 111059801817096) (lf 8658067553) (lf 8658067553))) (node (node (lf 10330428896601853558792) (lf 10939531328) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35738222026797) (lf 1134999473396121640) (lf 35738222026797) (lf 35738222026797)) (node (lf 16175145129) (lf 1004413777510744084) (lf 16175145129) (lf 16175145129)) (node (lf 3457325) (lf 936830091722522644) (lf 3457325) (lf 3457325))) (node (node (lf 2214830105) (lf 6862963493724590800912) (lf 2214830105) (lf 2214830105)) (node (lf 12175256455500754599946) (lf 819754099905314862) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 132507192074449) (lf 14966898758) (lf 132507192074449) (lf 132507192074449)) (node (lf 3490145) (lf 16375513124) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 286725) (lf 3228003) (lf 107756703416356) (lf 286725)) (node (lf 4362346521) (lf 8855211853688846254096) (lf 4362346521) (lf 4362346521)) (node (lf 981897982089117834) (lf 98967724228654) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1153054011731837160) (lf 14094426194) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 92918464454791) (lf 1335320) (lf 129753781469226) (lf 92918464454791)) (node (lf 102815948431499) (lf 11677319192) (lf 102815948431499) (lf 102815948431499)) (node (lf 12618104422856248573974) (lf 100062001266742) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8255135803) (lf 945870283775557712) (lf 8255135803) (lf 8255135803))) (node (node (lf 10035389073414974177288) (lf 1080958479508570156) (lf 945857082320977976) (lf 10035389073414974177288)) (node (lf 134702322573461) (lf 9297996768450533867548) (lf 134702322573461) (lf 134702322573461)) (node (lf 1892547) (lf 122609103093823) (lf 1892547) (lf 1892547)) (node (lf 2105597) (lf 129751499767816) (lf 2105597) (lf 2105597))) (node (node (lf 3959660571) (lf 13825761358) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860061) (lf 131952670539816) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315742763) (lf 1062972117538930708) (lf 7315742763) (lf 7315742763)) (node (lf 3522863) (lf 7231871355800711905300) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1335435) (lf 3539313) (lf 1098993765584617508) (lf 1335435)) (node (lf 88255274378863047984037892) (lf 9297978747454954586128) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 113813078204559) (lf 1135002771931267118) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315699) (lf 1004423675128807474) (lf 16846315699) (lf 16846315699))) (node (node (lf 11476770955) (lf 98966516031516) (lf 111063023042616) (lf 11476770955)) (node (lf 33538124849165) (lf 12482723864) (lf 33538124849165) (lf 33538124849165)) (node (lf 9224371956933029675162) (lf 1135009369001033786) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68726792364093) (lf 1099000919389798492) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3422724115) (lf 102266662314042) (lf 936859778536783932) (lf 3422724115)) (node (lf 93696104730989123407855654) (lf 1134992876326617116) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7315693605) (lf 891817738707189768) (lf 7315693605) (lf 7315693605)) (node (lf 3260681) (lf 9002947931467330224136) (lf 3260681) (lf 3260681))) (node (node (lf 33537051025421) (lf 113262784675918) (lf 33537051025421) (lf 33537051025421)) (node (lf 11806492703664705568800) (lf 783720897457799212) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13429788193594314407980) (lf 122609103093796) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3408193) (lf 828743699323617300) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9463472261) (lf 3383707) (lf 115459861659686) (lf 9463472261)) (node (lf 8486322024707362447522) (lf 927820694518611984) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 16174948497) (lf 12080382016) (lf 16174948497) (lf 16174948497)) (node (lf 1135041812513980596) (lf 122609505796156) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 95118293049483) (lf 107214464679976) (lf 108864805060676) (lf 95118293049483)) (node (lf 11142328850567594852366) (lf 6862945485923151052828) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14832844956) (lf 1135039055815114816) (lf 14832844956) (lf 14832844956)) (node (lf 1139548161054703836) (lf 747672307484622856) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 46731190542357) (lf 100066497396790) (lf 8117513256112264724548) (lf 46731190542357)) (node (lf 35737953558553) (lf 819754099502661672) (lf 35737953558553) (lf 35737953558553)) (node (lf 6912794663) (lf 14966423564) (lf 6912794663) (lf 6912794663)) (node (lf 3424537) (lf 91268860657676) (lf 3424537) (lf 3424537))) (node (node (lf 720662262378037388) (lf 702640708586242064) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125357547602052) (lf 819749695953223724) (lf 125357547602052) (lf 125357547602052)) (node (lf 1957999) (lf 1004418176765280294) (lf 1957999) (lf 1957999)) (node (lf 3162443) (lf 9003001981259928535060) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13355786375) (lf 927831143100301328) (lf 7748542329347709157414) (lf 13355786375)) (node (lf 128105521160359) (lf 98967321116696) (lf 128105521160359) (lf 128105521160359)) (node (lf 51132995625029) (lf 119858847760470) (lf 51132995625029) (lf 51132995625029)) (node (lf 17248985321) (lf 1004417079401119814) (lf 17248985321) (lf 17248985321))) (node (node (lf 3154239495) (lf 1134999473395925027) (lf 120960238452816) (lf 3154239495)) (node (lf 102816619602099) (lf 837768497206870044) (lf 102816619602099) (lf 102816619602099)) (node (lf 106390194929471084095471648) (lf 131956025983066) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2056431) (lf 7674593206973476683784) (lf 2056431) (lf 2056431))) (node (node (lf 5838675991) (lf 107214866743354) (lf 9003002014245277368400) (lf 5838675991)) (node (lf 67623924949035) (lf 102265856147496) (lf 67623924949035) (lf 67623924949035)) (node (lf 1621357445551783976) (lf 1099000914021089292) (lf 1621357445551783976) (lf 1621357445551783976)) (node (lf 3326245) (lf 134149814779916) (lf 3326245) (lf 3326245))) (node (node (lf 1564833) (lf 6715371526736136437776) (lf 1564833) (lf 1564833)) (node (lf 15638077637) (lf 11543511084) (lf 15638077637) (lf 15638077637)) (node (lf 1974385) (lf 12819251250) (lf 1974385) (lf 1974385)) (node (lf 3408215) (lf 11945787428) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 155659) (lf 3211625) (lf 936856480001851428) (lf 155659)) (node (lf 6510092321) (lf 95667175669776) (lf 6510092321) (lf 6510092321)) (node (lf 1695823) (lf 102266258800686) (lf 1695823) (lf 1695823)) (node (lf 1153054011597586640) (lf 15570821224) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 9731907717) (lf 13086916632) (lf 9002839863767970807850) (lf 9731907717)) (node (lf 6862972516324592599178) (lf 102266661453848) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 51133398278171) (lf 9298239977124063477814) (lf 51133398278171) (lf 51133398278171)) (node (lf 16980598971) (lf 1062972121565462608) (lf 16980598971) (lf 16980598971))) (node (node (lf 79724190736521) (lf 1135014320024813612) (lf 9002893914660080746552) (lf 79724190736521)) (node (lf 1098979476296319124) (lf 1080949679992602652) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1925283) (lf 1004384089891045384) (lf 1925283) (lf 1925283)) (node (lf 3187075) (lf 8560117987306438590472) (lf 3187075) (lf 3187075))) (node (node (lf 6107127819) (lf 704547) (lf 6107127819) (lf 6107127819)) (node (lf 68723570745373) (lf 927833888658145320) (lf 68723570745373) (lf 68723570745373)) (node (lf 15906726091) (lf 122606955348004) (lf 15906726091) (lf 15906726091)) (node (lf 3277107) (lf 93468420816916) (lf 3277107) (lf 3277107)))) (node (node (node (lf 7158066364012550996100) (lf 3309941) (lf 1099005860212703268) (lf 7158066364012550996100)) (node (lf 30239724216359) (lf 79170474868752) (lf 30239724216359) (lf 30239724216359)) (node (lf 8781650092566125265038) (lf 100067638411318) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13724936101522781798484) (lf 1098983324385181746) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 13624369291) (lf 89620667170844) (lf 127555697705016) (lf 13624369291)) (node (lf 11068532865973856059404) (lf 6442975256) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 53332555817045) (lf 704576) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792886373586534460) (lf 1099008066416705644) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10134659219) (lf 1597620) (lf 1098992666072973372) (lf 10134659219)) (node (lf 101717107957927) (lf 6862963506918730334248) (lf 101717107957927) (lf 101717107957927)) (node (lf 15906709733) (lf 1004418174752014344) (lf 15906709733) (lf 15906709733)) (node (lf 3244301) (lf 9003001974662858768392) (lf 3244301) (lf 3244301))) (node (node (lf 51131384569877) (lf 13086933076) (lf 51131384569877) (lf 51131384569877)) (node (lf 614467) (lf 9297942734051098345516) (lf 614467) (lf 614467)) (node (lf 132507057873069) (lf 122609640030244) (lf 132507057873069) (lf 132507057873069)) (node (lf 3522881) (lf 990873288056471572) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221601413) (lf 13087703075) (lf 134151559610406) (lf 13221601413)) (node (lf 1384489) (lf 79171280338960) (lf 1384489) (lf 1384489)) (node (lf 63227757764691) (lf 1474644) (lf 63227757764691) (lf 63227757764691)) (node (lf 7986667575) (lf 891820491177246788) (lf 7986667575) (lf 7986667575))) (node (node (lf 95118293049477) (lf 11274616867) (lf 120959433146436) (lf 95118293049477)) (node (lf 131403384971431) (lf 756690504942682140) (lf 131403384971431) (lf 131403384971431)) (node (lf 16913244316) (lf 13825212494) (lf 16913244316) (lf 16913244316)) (node (lf 1056879) (lf 882780298319003656) (lf 1056879) (lf 1056879))) (node (node (lf 99516339626131) (lf 107214598225974) (lf 9003002007648207601732) (lf 99516339626131)) (node (lf 1405158271937216536) (lf 98967321477160) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 16040911047) (lf 882810539720867852) (lf 16040911047) (lf 16040911047)) (node (lf 3391773) (lf 7748398199865981878284) (lf 3391773) (lf 3391773))) (node (node (lf 990878240020267148) (lf 9663873040) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12027736550504384708614) (lf 102266124582956) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584210991) (lf 14966669354) (lf 7584210991) (lf 7584210991)) (node (lf 3440975) (lf 91263491948580) (lf 3440975) (lf 3440975)))) (node (node (node (lf 13355901063) (lf 981891930814890000) (lf 9002956955159259398182) (lf 13355901063)) (node (lf 127555698237606) (lf 981877083783626776) (lf 127555698237606) (lf 127555698237606)) (node (lf 46734814781461) (lf 138550545711200) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443580601) (lf 1044943978019749958) (lf 16443580601) (lf 16443580601))) (node (node (lf 11745239183) (lf 107214464712748) (lf 120960372670546) (lf 11745239183)) (node (lf 133603213615283) (lf 98966516170780) (lf 133603213615283) (lf 133603213615283)) (node (lf 942181) (lf 138554572243056) (lf 942181) (lf 942181)) (node (lf 2023647) (lf 93467615510536) (lf 2023647) (lf 2023647))) (node (node (lf 12282159239) (lf 524323) (lf 9003056058540317540434) (lf 12282159239)) (node (lf 138001260109979) (lf 9297996775047603634216) (lf 138001260109979) (lf 138001260109979)) (node (lf 1908967) (lf 12819005460) (lf 1908967) (lf 1908967)) (node (lf 3309863) (lf 7305739392490930634764) (lf 3309863) (lf 3309863))) (node (node (lf 1564827) (lf 756683907872915472) (lf 1564827) (lf 1564827)) (node (lf 15637979273) (lf 8855364991469339918380) (lf 15637979273) (lf 15637979273)) (node (lf 13577380161132323242088) (lf 14966784056) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3391835) (lf 13288128548) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204357) (lf 3244397) (lf 1062957271447273508) (lf 1204357)) (node (lf 319523) (lf 837768496401563664) (lf 319523) (lf 319523)) (node (lf 43435743043599) (lf 1080959575597252654) (lf 43435743043599) (lf 43435743043599)) (node (lf 7718199347) (lf 16376127604) (lf 7718199347) (lf 7718199347))) (node (node (lf 1138699) (lf 13087014936) (lf 11945869362) (lf 1138699)) (node (lf 8633913991695749628042) (lf 12080283672) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 104576584825608357357895706) (lf 1080966172667019322) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250171) (lf 1004423677276291154) (lf 16846250171) (lf 16846250171))) (node (node (lf 114909770817677) (lf 927848737299611694) (lf 8560280143281303289912) (lf 114909770817677)) (node (lf 1499191) (lf 10469687324) (lf 1499191) (lf 1499191)) (node (lf 8929278100447367282850) (lf 860280996443275272) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3285391) (lf 1044909887320457224) (lf 3285391) (lf 3285391))) (node (node (lf 12550643867) (lf 1597536) (lf 12550643867) (lf 12550643867)) (node (lf 516143) (lf 1080956277062533160) (lf 516143) (lf 516143)) (node (lf 16846250187) (lf 105015306240036) (lf 16846250187) (lf 16846250187)) (node (lf 3506487) (lf 108861583835156) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2483101701) (lf 3187075) (lf 7453250308979743342630) (lf 2483101701)) (node (lf 96218610196615) (lf 9664364560) (lf 96218610196615) (lf 96218610196615)) (node (lf 53331750412305) (lf 12483723322) (lf 53331750412305) (lf 53331750412305)) (node (lf 1675407238955302996) (lf 1004413779926663224) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 24740152582149) (lf 981891931620196380) (lf 13288128572) (lf 24740152582149)) (node (lf 129753983303820) (lf 688152) (lf 129753983303820) (lf 129753983303820)) (node (lf 51133398294557) (lf 16912449600) (lf 51133398294557) (lf 51133398294557)) (node (lf 141304224719085) (lf 6789032397843495747592) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12013723795) (lf 119859855130714) (lf 1099005860212703292) (lf 12013723795)) (node (lf 100617327796375) (lf 774711501327269928) (lf 100617327796375) (lf 100617327796375)) (node (lf 15906676933) (lf 1098983321566609416) (lf 15906676933) (lf 15906676933)) (node (lf 3440913) (lf 7231790286609372577804) (lf 3440913) (lf 3440913))) (node (node (lf 85837127663781805736280076) (lf 131954482479190) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1663171) (lf 12081004588) (lf 1663171) (lf 1663171)) (node (lf 139104396091565) (lf 129757338239012) (lf 139104396091565) (lf 139104396091565)) (node (lf 3227973) (lf 9002893894868871446548) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2617319431) (lf 878297594512916496) (lf 882796790993616934) (lf 2617319431)) (node (lf 31338833174537) (lf 9298239956233342550032) (lf 31338833174537) (lf 31338833174537)) (node (lf 63227757748243) (lf 16107602032) (lf 63227757748243) (lf 63227757748243)) (node (lf 16577880247) (lf 1004418178778546244) (lf 16577880247) (lf 16577880247))) (node (node (lf 774704907479523466) (lf 927848736896958504) (lf 114362497499206) (lf 774704907479523466)) (node (lf 1071961176664260750) (lf 9297915703657241051164) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 778327) (lf 786516) (lf 778327) (lf 778327)) (node (lf 909375) (lf 1044909887320260616) (lf 909375) (lf 909375))) (node (node (lf 98966516703378) (lf 1080963977066709046) (lf 7748569368537659473990) (lf 98966516703378)) (node (lf 12416622761) (lf 1135006073419169832) (lf 12416622761) (lf 12416622761)) (node (lf 15503777959) (lf 909832137485139980) (lf 15503777959) (lf 15503777959)) (node (lf 3440927) (lf 9395732492) (lf 3440927) (lf 3440927))) (node (node (lf 270351) (lf 1134986279256260624) (lf 270351) (lf 270351)) (node (lf 1035941177349128326) (lf 94563637657644) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194319) (lf 891817740988891178) (lf 16175194319) (lf 16175194319)) (node (lf 3244369) (lf 990883183660941348) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13745036271623) (lf 1135014318145765392) (lf 101166478721066) (lf 13745036271623)) (node (lf 127555698237576) (lf 98967589584920) (lf 127555698237576) (lf 127555698237576)) (node (lf 64327672045589) (lf 100061195796534) (lf 64327672045589) (lf 64327672045589)) (node (lf 2105529) (lf 1099000917913403462) (lf 2105529) (lf 2105529))) (node (node (lf 11745222791) (lf 94568939257900) (lf 129757136912476) (lf 11745222791)) (node (lf 133602945163411) (lf 819740898383806492) (lf 133602945163411) (lf 133602945163411)) (node (lf 106994141370981130044981282) (lf 1135020364117311566) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445859000902036996286) (lf 9127297032) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 84626873552489231146975240) (lf 113262784528448) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1126004372998078618) (lf 981877083783823400) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1908965) (lf 1004410478975811604) (lf 1908965) (lf 1908965)) (node (lf 3309867) (lf 7674728317161321299980) (lf 3309867) (lf 3309867))) (node (node (lf 1826959) (lf 9297915697060171284496) (lf 1826959) (lf 1826959)) (node (lf 1044949476048404616) (lf 9298140892434703007788) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 13577380161132188991568) (lf 13154902084) (lf 13577380161132188991568) (lf 13577380161132188991568)) (node (lf 3408225) (lf 14764703780) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204359) (lf 3375473) (lf 990906273405468708) (lf 1204359)) (node (lf 1400995) (lf 98965710962704) (lf 1400995) (lf 1400995)) (node (lf 131405666967755) (lf 131953073193006) (lf 131405666967755) (lf 131405666967755)) (node (lf 16443662515) (lf 891817741525762098) (lf 16443662515) (lf 16443662515))) (node (node (lf 2885902347) (lf 774708756574732316) (lf 127555295051826) (lf 2885902347)) (node (lf 59926403964965) (lf 12214255640) (lf 59926403964965) (lf 59926403964965)) (node (lf 121510733373595) (lf 131953878499386) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727732019261) (lf 1098993770618060882) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 936836693155233932) (lf 107214061436974) (lf 1098986069003108412) (lf 936836693155233932)) (node (lf 65424767508519) (lf 138548935098396) (lf 65424767508519) (lf 65424767508519)) (node (lf 7047258181) (lf 860288693024784392) (lf 7047258181) (lf 7047258181)) (node (lf 3449251) (lf 9002893888271801679880) (lf 3449251) (lf 3449251))) (node (node (lf 12550627467) (lf 113262784577614) (lf 12550627467) (lf 12550627467)) (node (lf 11806208975238779568160) (lf 1080956277062631464) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1941613) (lf 122608700391460) (lf 1941613) (lf 1941613)) (node (lf 3359035) (lf 120956211920916) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630618117) (lf 3416479) (lf 107763280150566) (lf 4630618117)) (node (lf 100617059360903) (lf 138548129792016) (lf 100617059360903) (lf 100617059360903)) (node (lf 1513271053890756624) (lf 1135009372759359546) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16980549861) (lf 1004423675531460664) (lf 16980549861) (lf 16980549861))) (node (node (lf 9887652997285959254020) (lf 1135014318951071772) (lf 14764703804) (lf 9887652997285959254020)) (node (lf 1433647) (lf 16912449560) (lf 1433647) (lf 1433647)) (node (lf 68725987057693) (lf 138546787287104) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872513900345131228) (lf 7231790284410349322248) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14161436819) (lf 131954483036272) (lf 7748569367438147846212) (lf 14161436819)) (node (lf 9076653869361651826838) (lf 6715398561528040243240) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7986815079) (lf 105012755988492) (lf 7986815079) (lf 7986815079)) (node (lf 3277077) (lf 936825693676011532) (lf 3277077) (lf 3277077))) (node (node (lf 88521223348365) (lf 1135026965952036954) (lf 88521223348365) (lf 88521223348365)) (node (lf 1459212463387459588) (lf 1080962878159061036) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1080994218402152620) (lf 14966636582) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3162439) (lf 8117513229723985657876) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4765048839) (lf 878304191582781456) (lf 7674728331454972461094) (lf 4765048839)) (node (lf 57728185999397) (lf 10469212184) (lf 57728185999397) (lf 57728185999397)) (node (lf 119860928987282) (lf 12080300116) (lf 119860928987282) (lf 119860928987282)) (node (lf 16577896633) (lf 1098986074036666436) (lf 16577896633) (lf 16577896633))) (node (node (lf 1140973579) (lf 981877088682983464) (lf 114362765934666) (lf 1140973579)) (node (lf 63225610002451) (lf 810743600907665436) (lf 63225610002451) (lf 63225610002451)) (node (lf 70925010313297) (lf 786518) (lf 70925010313297) (lf 70925010313297)) (node (lf 2105583) (lf 747672308961034248) (lf 2105583) (lf 2105583))) (node (node (lf 1237015) (lf 927843788759089210) (lf 9003002008747719229510) (lf 1237015)) (node (lf 33539064487963) (lf 819747497601056808) (lf 33539064487963) (lf 33539064487963)) (node (lf 13282160193960349040680) (lf 1044940126306500620) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3195173) (lf 115458116829196) (lf 3195173) (lf 3195173))) (node (node (lf 86441664369572614215221262) (lf 85771570872336) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1908935) (lf 113261241024556) (lf 1908935) (lf 1908935)) (node (lf 16040911055) (lf 1062954526829281322) (lf 16040911055) (lf 16040911055)) (node (lf 3375445) (lf 882798990016725028) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9739988966106397196292) (lf 100066497314840) (lf 114360618450986) (lf 9739988966106397196292)) (node (lf 90068884532266470469812234) (lf 94564442800152) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 65426781003847) (lf 12214517814) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389615731) (lf 1044946177043005514) (lf 8389615731) (lf 8389615731))) (node (node (lf 1187857) (lf 981879287706239020) (lf 134156257230956) (lf 1187857)) (node (lf 8929061900174174208146) (lf 102265050841116) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1876163) (lf 138546787385428) (lf 1876163) (lf 1876163)) (node (lf 8658067521) (lf 114358336749576) (lf 8658067521) (lf 8658067521))) (node (node (lf 10330428900450345598984) (lf 131952334995520) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 35738222026781) (lf 113260972589096) (lf 35738222026781) (lf 35738222026781)) (node (lf 16175145129) (lf 1004417076045676564) (lf 16175145129) (lf 16175145129)) (node (lf 3359023) (lf 945837291111481364) (lf 3359023) (lf 3359023))) (node (node (lf 2214830097) (lf 774698305040252944) (lf 2214830097) (lf 2214830097)) (node (lf 12175328513094792527882) (lf 837768498414829614) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 141303419347177) (lf 13557555274) (lf 141303419347177) (lf 141303419347177)) (node (lf 3514795) (lf 936846584397053988) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p35116 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdd20d9d21903653e067c090111ef611ac80944e989a613a294dc5d50ba6145a94cc4d3040612f4272529784022da45ca837f252145b603280490129453e7e3914f08de45b2837c3ab0086052c41d83c288c318a423050638e1216dc3604f8d9f1a41bc2379062a52b3624750846f1cc14a4e86a8fa508de43ca230c13f08c14a46269870509ca482c8c7528f876e166c28b528d8a0e008c125437787320dda945c13508c54a2600d802301294a1e93d927ea50b01240aa9283803e0252940c301005e0a2c0cf8378a4ff0194125527d89b6117293dc5550aa21bda93cc28106e90b8e10d82e2a4ef0ab479c5275877204d423052738d1e0dda7c0d2731efe119c7c0527388ea11bc81252018e124802938c3b908c149be2a080590ac6020c936c8110e531fcc394497791ae22341a58976a4d7222c934c34b12e9499e38392212482145c2c586c08f8308742a682468eff1f043bf526581c60b221bcc39906f1498e1cc868f06f149860cb81cca4bf166c0588294a4bb0844066811e85b30e7416c525b8a3e158a92cc5e10bba145a1dfc3ab077d495e10c809b04fd1dc61528770a4ab147c1e15253a3421cb2797cef502063d5238dc3af0b121c6c78d4f29807e0f1278dc219014209fa1e2c52507891dc629285870756086404d803f04fe1dc41e247bb8fe61eea3a0c7f30e8120ee3de87438f461d0a403cf291e5e11b478d47738a06141434d476d89f613f434d47398aae20ea326c52f0a9a48820b4c43b041a1c0426985cf072e038c1ad87f50ff6211c41187550efe211439c882124a20b24084810b0be617d413c854300ae026c01985870a3609fc3bb87730fe620cc38c88070eda004427b823302d219340ef86d9030619f41bc52518b9e0e5c07182c6a49f03bc08f43a58dfa0e44107838b0749493637f83a2a497134c380843b09cd1b2606680c70d9201a40175249875614941e052478136476a922c5230d4616a2921d1a10eb9490691087070ded48fe1da84dd07ad09f6050827c8f1320dc3c4412397ce1684676411d8246079408e523d81e2046a8aad23d0a56149c8aa523da02e148c80c47cf9fda094c81f47218a2e18e42dd471f89a61f943f487210e3e1fd43e784e703ae106a232c13f08c90ca61ca8328a47700e41e0807f0e4b1c943da52078722481a91cc039078148de1da806b01f60f5a91ac32f107548ce017919705ee0cf2918c0a9080d48be0cc8195080d48b621d8435146948ae3d29229908e1dfa913c1e703ea046a912c4d309ce06cc911c7f70e9f20fc3a752218d161a2428b521f81de048206dcff3208a094c77f40d781ae005406d4249843a092290ec0a9081120ee10e883aa437165c2048405004e1a4428b521983b6042290bc68d09861b1290ac5cf0be910b626e80fb0859484e054840aa423130c363520f81de0472906c4d3041e481c273920b8f5a1ff63ff87fca4130e541a29207841e0e9a902c04d234600ba901c3990d2e48062e986f6a3ff136c1cc86990ded47f6314813f05f9074630c86530a2d073e0e781e103a147ee23c8127029947e61a5834918e947de2908228a3eb151c02f83cea3e7094c8f8c22723df02048f6c75f0e4b20e4392460b8bb2182a8f5c2a9045547a60d284cca3cf06948f2c4890d3a13328f1c68f0ded478640b8760a3bf098411351dd8d4216a28edc033020602f28ecc70f0f65475e10a803d055608aa8eac5850b49474e10a829b045547462c382a50b49473e06881b9037e07e28e6c3c10b52472e3db88179066205a3b8d1cb0ee11c5e38b882d0c691f1e3e391cb906e1eca8e4c529008611e41e251c78a2213f41e351c58bfe17e437b51c38c4e1a6417f51c188e204a40a651bf8a5608aa8dec20303be13943aa88470fe946ee0a691b98ec61cfe40e873ea36f196c33386f6a36b175c30551b383ca078c16c86ed067d46c62ec82d882bb1a34253415782ba005c0ab51ad8cc219cc37b45ab876e46b22d3c54d04ce0ccc036824a89db16ac27685a68c1f468c0a946098c121b7c30751af8b0a16a28d6c59b016210228d5c4f10ac1468e098812f03f11da68d18768885b178c21651a9873a0b5a8bcc4dd0bc610c2364c1b9037e031c0fc812f22f11b1e36386db0d9145e610e80d3005e06e40df9178a30f08841839186a34f137421651a58ede1f0e3f987c28f83211c40f47bf906e1f1a387c70f0f7d001e00380050f81468e41b880c8f970ecc3e551a1906e1dc23e4c78b0f911f7638b87dc901f15041e647138e26203a3e0c35d0c2a0b923c7c7170f1d1e2e38987c08ed71dac41c878a8e370ffc38d8776a33f16a42d286fb0be91f2e29c83c685a70e74169471b8e361f2a8cec8370ed11e6e3b488370f351e363c688330ee5466e2a18562a3331fec2e2c8230e7117062e284fb0b81465e0b7816d005d46563468199094d464e071810aa323182c297860c907701c4125479f8f3e211c41d518f87220e928c6c087011a00ba8c5cf490556421a8c4cf391ff60a947ee51878266187c17e518583c607ac0e65183832a0664205518183ca07b40e64227842a089a8bfc6e30db6065c1bb517da18617a4860517b80d245e603681f8a2ef013c1e34f33809a056a758d1771d6200cc01b8f329d6345dc75d803d1d6145de01a803b00823aca8bac2a305523f728b9c20f0745) (ReplayFast.packedGroup 6 0x149c15591d723c347842d446cfa60a17ca2fbc1a30d3212a22f8c5f70d9e17c298fc20126314c76989931b8f5a1ff427453198e06463a98bc73b0f594c5607791a8a6271c148c753118ffa1e12987c0ef25f54c36382918f2617482c1e7530981520362983c68d0951209e3d78826a60b4bfc27453038e961eb2980c44d09294bfe3fe8824a5fb1f3439a52fb8bb246a297cc5e323514bde2e882c8a5eb02cc2cf82b6a53b042c94e85f48fbb1f743dc52f38d5a4bc641687f6a5df492c976d19902154bae12d8ff8a437059c90d52e98f5a1ff495652e78f761d62972c71d0fe94b26030806303f14afe38c87589017077c405529f821217cc94ec73d104d4a1e2eb842ea503007404a52798a524b1293bc0e5021549967f685291ff9495637e84bf09c949362368f94a48f111c304523b904217ca91cc5d905a948ce09f862905fd4896009801f02b5486e3a3817e82d30e640b4520d84424a02364c04d0d91473e02691cea4130e6c91947218a6a1c828dec4d3237947361d591cc85af087416b5201843a4a1a8fdc203244947de1d5923aa3e700dc8f951dd843a4afa8e9c52323b946fe1c8920ca3670e64964519389b64a7a8b9c4d52539213601c925490971a2c900471b81421c6a424c2a924ed211e1cb9264908b0e7493c464d843a193241fc39124990f161d583c4907b0eac91c427d8b1209f241cc2a5248d20de0f391b2901f0eb44074835808246fa419c52b23a5208e10a91f68fff1c1490447f3876e486a3f8c04323f5088e10a8222874f0e441d342c7872e0b1a13fc21904fd139e1059192879f134c273432b875a0f3a119c3950655085e10b82328463085c11842c9872e0b22162c39705890ffe1d783fe865b0e541964327872a0c9a165c397059508a610a8228844b0854112422b842a08aa172c21b05c91ec61c8917287470e441d143a187220e821cfc391073d0f061d583c0877b0eac1de43cd875a0f32249c4d50925125e26a84968833136420c47578f621d5a3d7c7b10f5d1e663d887988f0f1ec43c3474d8f621d3239ec7b10e79077e3ff81de8ea31ffc3a847a38ffe1fc239dc7ff0e751d2e3ff874a80231e8c00847678f461d9a399c7a30e651cae3d1872a8e331fcc38c47318fe61cc2410c82310411f4641187d08f07208c3c1477d90461df23f1c8350fc51fa641a87e8905b20fc41e47ef907e1fba3f0c83f0fc11e8641f87a08ef720fc3bd4805908e201238ec8470e391fb642387ec8fcb211c3f247cd908e1f3240ec81d10591e7640e879c8faf20cc3eb472f90661cba3eac8390fa9200e41b88028e1b20dc38647db906e1f6a36cc84d0db1202e42586d89013212436c4805908a1b6227bc80509ed200e40184f68eb7202c27b4759901213da0efc75903bd1d5e3ad81de8eab1d5c0ef471d8eaa077a008c71d00211c6638c80108e2b1c5400847118e220042386c70d002147ae10a852323d54aee02883c686d30e4c1b4449589aa1252242c4d70909120e26b8482890f135c243441b89b2106a1fec3af07f910061d7840088b30ec422c44e589a61392270c4d309c1138e26984e2a56f0ecc95d52b589b64ada956c20f255948661cc921882bb136c0ae527f843a49fa8bbc3b322ed4a3e10f928ea4e70e64939528b87724a2a91ac5572469492e106924aa40f1c149034f1b8b123c6a917c3b7245d48c61db923088cb18a42325213876e484a8e4c3ab2391475e29391d6a38708848e1521d876e48728fac3ad23e9471e02791c6a3630e748d851958986465216ac39d05a90b6e1ce82da88631374218428f843e0a3a149c21f05250a4610f82908947136c25143c787660f1a206c3b70819101e1db8406880b0edc202442b89ba10aa214c4dd085110be26e842e86770e6c19d433f87360cfa1a0c39b068111761dc845c86f70e641bd437587320dd21b9c39906e5092e10e824a848f0874123424d843a093214ac21f05290be611082f885fb088417e445f8772117a122c21d04890ce61cd8338867b0e6c19e430184420c0217dc22105f50bfe11082fe852f087c14b43d7876a0f5a204c3b70811102e1db840a88c70ee423144ab89b612aa253c4db094d129626d84a48953136c2545183876e460a946c3b5256949f61dc927ca4bf087c92f45158a2a4a328fec22123f9169e10e85a6a5c701443e552e19ffa11e47f652df87ca047296ec5d90c194b6e090806904914b660bd92d78ff21d1e41a874685af0914125855105ad4b567fe86a11fed4b4e16980f701de0252968c4bb25214b3e0a6883b07851fae3ff87ea8f2720d43c952cd80d207e2965c5d90c0d4b261408372a58f065c0e352c58c664b0e1e1882f8f7620ba7c6c12720dd3e1e7c38f8ca5831d0441752bf80d24ac412452bd8aaa153433d52bb8a6e0f1a95cc5ad0b66145a95bc1a102b94ad6038855707ad4ace110868f0d120c02958c0f701e600ba1e1c3ab07854abe283802304914ab6269870509c94a967cf90bf03563d82911c705097a051c94c922325494aa694d8604a0c30dfc9544f8b8d1a130c3614461877211827c3cf871f1611e48304f8788e211b47c352ab87124aa625e9290a54f0e7407791b0a54b08041bf818703694a8e2389146a54311e42389148a53f068407581f88ea71ec43a95291841e4a4294ec1910d0e113424a52198d1e)) (q (ReplayFast.packedGroup 6 0x375e2a083ad1d0134fe1cc839d052e39bc69f8da11ce2375c2f480370b0e0a7c411947f8ec2205c2d24e818e1e200c40785890b0e103c2048e809a6734dc69a8d271a66344468b8d1d0b0e0eb42a08215053e1854401875d0449342e68583ed1a3139962c483fe9c47005c1e34d0b80ea36f4a3d83990dea07d41cd839d078e004c00a80170062014402783eb07ca0914126842f244e093c281850508120a5c1808d0b0dea1b8c3068e23147628f49168e029c47040c7014d5f8a0a0c026abc5211aa74dfc4114d498a5608a269fc3e51cc934ee9388e229a17357c69d8d531a92355c6858d3f1a860eb410d812700b20284411947d8e321d92a3dc39b073a51e62ab8071049951de2819475803a0932a39c58f242551c600e80d2a8df0274a36c7650e6202fa20ec41d0b5551ae9d3822aa8d31264909546787320e742c892b7002a0a5a3cbc53922ed1d2e3cb874b02f551963b1881d0c61518e1cc839b28c304fc3148300a8bf163c2dd545d8446513c05e40038006001413f878d05c9516e1cc839d289151661cc839d26cd515e0a592c10c6530fe1bf8c3ea8ab206c05f5453813602fa8e6c525239951461ae858724ad513e3978760a89b14dca1d544b95d22b9c1c08af4a893029c14754478a82016419551b98082052c8dc8228a88b150492d5443826a0562a20c539287550fe115943d8c6620743b1543b80960f1aa1cc6150c654a2e30e928aa86f50dc1a28349152150de5338347169550d61ac867aa8670e6c1ce943180ca0912943c445250d0e4e1c9868310094cde381820b266d50be02283bd26aa089aa16c21f043a0b52a15c70b271d188e3138622a8531a0c356519f805e4ac48cf5427a3520b6414282390a2d50962c885baa71303a49c454238dba1bb430353db841a03949ed84e8a84300dc12e852b283f020c8f68228a83b068c34c84a6a7af1bf49eb541b81d603b40175317a62e0e9a9d4c20d086e4ea2119c64f02d608ca0dbc4bf036d506625f8b98a82f09747fc54159ff6097c87d54139dea42bc1308fe8a823465c01782e906794816053821f2409503e05380d8a81b0fc413b540b9ec60aac7fc4123824633aaa04c20902fd2f1e0b28167178d501e0c981c6a80b12ec58f5403827a04e40fc5401957e12fc52f4195839a49840ca829498ff05940b38c7ea6b308249ac53ff8026007406c53fd8732065c0fc53af81f2175c9d753fb832e0de29fcc7010b421a0425886aca7ef178c07d842ea7eb20bc3175313853a364a3d0cfeb1eae0a7483c432982d60ca2343c17103f1064613d837d0d0e064498983690f421e9a9f9c0a70ef94fc69e283c08efb164414947798b9e0df413d82af0ef21df491487ab058e075c98c53ef841e4c4a9f6c19724e54fae10592510e0648a43d283a6a72307fc21d8701097a4e429f4d19902114a7e380820d253d4f9e07b823f05b14f96106935302154b96269816725ca13a29f1c057042d4f462f193d0a7c30b4c0f98340a7bf0f7421853dd8d021ab29edc4190fa31f443fd53d982660be291dc4bb24754f5e27292f10d554f5695882d8a7a70ee41db84a4a7a303ec16c53cf84f64942194c64f06514f36216925f25f11d563aa817e8fa71d5c3e952fd833a07e2979d2fd0215210e42181b68eab1d1c3aa523b8b4210ec37e924b25e61fec369923aa797147c1e040d1809a03428cfc2832351206611a82d505a61bb40f9833e8a7f1cb439888031032172c8cf853f10094f2614092f981f64be29e3c27f00ae1c643bb53c58ac64f0e38987b4a783073c8c081cd02360124044939ca77f02c414953bda69a0e9a9ddc04f256d4e1e1cc9386a77301249dbd2c901294ed697884e4a76707b409053b18e8e1ea41d353958406051c9ca9298a61b083c98653af87a610ba792c27906f13b9e7928ed304aa3b9a9d6c7ef0fed4eae8c781b70ea21eb29d4c0e502114e9e9aa83c2a53f1734072929ea74b43ac1548ff2a74701d41fb53a18dce4cd29cfc23f05e600ba9cec193032a00ba9cdc19b03f14e660b2817e8e6f05fc39b810aa72f065c9315395a5ae06029c0c5cf01c61fd43fd92290b8a2084928938102114e4e36e86e50d89206e399881aa7234854925538f8afe181a9c6c68f0d894e2e13d9078a713174420c53878d260ddc311c6230ded4e162e882c6a70708a49be925aa7030a942f9537f8ac64df6389875ea6f700fc05f53798b320a5a9bbc69706f14dd607185cf253d4dce1c686ff231d4dc62bf92caa6df038c084536d897e1bf41e7536b85021b6c36f837903da4cd290ac7fb104217143fa922901c6173c90a884704b6042a9b4c6e706f14d9e2c88290a6cb083c38284e8a6c71bfc9b0d18f26bf1ab49aec82d0f4d4d6e11a833f03e646c29acc4e925ae05fa979c70125e6492a999c70326654d5e11682708bbb0b4c16c85dd05291cde3a38736a6ab1d9c3de5353a33213a29a8d2290e694d3e04680cb02394d36981817ea697465c19f53498d3212aa9a3c5d9268b15fc30653438b6a145a9a0c0cb018a00ba99fc64f02d6121a99ec43b26194cee0719336a67301340695337a31e4c5c0845335850246a2999d31f104e17ca421c75310854cc6049811ca65f15fc304532d81e20482995c06504914ca62a68248a64f059c0bf5325833212a2991c1ed02354c863408496a60b) (q (ReplayFast.packedGroup 6 0x11b46c64d1187360e649ec83031cba142c3088133230e518c16e804d1a3e39a47378d110c6a39346e986a51b42376a726ce7107ea3932738c045274e20ca688c04505be34446c6c2511b1939be1cc839d1bc539a60268e691d3e119c6d08ea49cd3013423684731b423a5268fc39b07324f64181918728c6347c70b846d1c0d347e0228d8d05be09441298d1e9cab0b7c12a8e551bed396e15582269c9f161c8e94e438916100270dc54100b215840408439079936f602c8dbc9bbf15042f485609baf020493685609b7b10441e6400386ba000a6d9c5410ac11f263e483fe9b3b1ddc39894529b2f18749384d118736390c8c38e1a9a170e641ce8d2a85bf36f41cd839d1a160b7c3e082691bee365c02280391a21365e6c9852d07360e743e0824f04d208a43b287bb107a34626bcc03907861c940404d5f8a5234de0228d8c9a570af41598d278b220a5a691c2631a431ed4389925a9a2f140c2e146f187320e6c1ce829128ee0a3a2afc7291bad0b7e68582df09ef13dc290851f1b3913de72d852d1b650b7e7078dbd1a16364c6bc82df0dc61bc427b867b0a6a190468b8e4f1a2e0e6c1ce8045045236b43af87130abe01d4690853d04ee091a2afd47b07360e746ef8d270abe01942f3824d1a3b140c2dd4d17849e097c13094331a3d13de6de8d0b1a2e0e6c1ce84f706ae091c29e8d1d1a4209843388d369a4301149c14d1d873a36f41cd8357048e13e427b8d0b1cbe348c32082611c9d345e371839b0de20e74316867b09ee0d5c123853d1a2e365c6914d17808a4e0c02283ab042a0e641cd839d049e098412282472866357c6ef801d0a06347414b86151a2e34843ae870f100616246954d2187320e7414b8d1710663482727cdbd28f6342c727854126fe0e6c1ce8229044a00dc14c8d230b8601946e84e5d87320e6c70fc133060136d62c7921c9b4307140aa4d799af2364a5a3d437168d35e6a3d86e307361bc41ce8da11b6a39bc7278e750756011433d84f71a4e098411487650ebe1eec389884d24b611b423c853d1cd235e41268135002605626dacdb51c3e383a714c4791f19387e1cd8dd51b5a093c1ac4dad808a36b26ebc0590105375637186f10cf536d637186f11cb636d469184f70cf536e6020817504ba507a6d0cdf71b7237546d08e0e9bab0114a3d8e6f04c236126dcce0f1bee3694127825f286619c468f4db58a82365e13080371aa535a630e92749a6b004c00f815889ef0994a1942df9bee0b7c6b48d971c1e13dc6da80451b4234d4a19824f1b5b08a43af87132889368602282611ba913de7078d930c2a0e641cd839d1b4a093c1308245048e50cc27b801d0a06161c14b8d169ad30b7c6b48db31c520114a318d5f1d32093c6d64d69a8f635a46d08e1f1ce20114a318d5f1cd2093c23682290eca1eec1e24d699bce518c6af824f1ad236d474d80451b5b11b46c6d3a7045135a66af824f28c615041d5839907360e746d28dad0c2611b46dc824d0a061414180802502660a5c6b48d8d008608642c392e7078536e61d5839907360e7402a801d003e01941808d110a16213414b87b31b1a08646eb4d5f87320e6c1ce8245048e007c6af4da5808a36166d2822885bf0e641cd839d05be36146f38e5d003e019418085050c3e091c72f8d371b72093c746c0391b5208a272ece5d1bed39fe02c8175010539761cd839d048a093c6c98e55808a36944114e2f85f60be42828e2b803e09326c2c3990736396c6d98eab1d5238a402294630c3e0bec1838e991b0a393423782a928d50b7e16f8e0e9bc7029c14b459d856a0352170c09b01790b7e16f8d931bee384c2ce8dff008a0b841278d2b0e1e37763d983c085c334fc02282e11a2e0a7c3ad42e1808a0e6c1ce8065049a140c170875b9b4a089a27bc59d008a0eac6ef821b09ee1d6c3c587671a56093c4114d2ba8f60e6c1ce8245048e50cc02a801d0a06349c6958409081e203a2cec3f90b3a37726efd47b07360e7429e8541049a0194693459d8dd60e6437a839b073a0a6417085030b3a093400e828e9bbb01146ecc22b1b4b1d94699c7bb07810b861cc839d05320a7c1488dcc85bf51ec1cc839b073a34cc1278261048a091c6ce8da11b6a015400e85030a7a00e414b8d8d05be3694204840f101e1c3c3d9883c85bf161c1d5821b07320e6c05083c10f66200c38682e105be31ca699cd331b2f51ec6fd4d339a66365c6ce4dd58a824fc26e8c503049936a63b287bb107934ce2a0805928f61bd40fa80371b2e39744118d330eba1d943af8dd50e1e1ca43898d3f101e02042b0843101fe179c21c84491ca9365e41e8541278934fe1cc839d1a77166c05882969a67150414f937f044d342e6de947b07320e6c1ce8d0b09f2146427d84fd0a6614e429b8247049a093c02a801d003e019414b83011a6634ec73a8eab1c5e36e47568de3075a150410d80370b0e0a7c113875d1006185c9388e9e9a770e641cd8301073a0a5c69f8e1f1b2e38a46e88e2b075a150410a80370b0e0a7c113875d1006184c69d4d3f87320e7414b86f503ea34fc6d48db31d5237741f280370b0e10bc746822908121d7473f87bf082202841ff4da9875a185410d8399073a0a5c2a08da90e1e200c6eb880f1bbe103c2c284091bb136a63ae880d0ac23a046da83e50bd236a2740c0371045) (ReplayFast.packedGroup 6 0x39dc08d8d39091b10440818a428903072470687d3297a11fe2408e85294639ec2348d07016607dc0f484d109b613741f28e7907b60fb47318d2d0236040c52089d3149e2934525841502ce1a14247847f09bd1206a518e7b1d0a184c708851d08d20ec466586e90dc20f944c587590f861ca424085370d7e3a0c3508cda890339e468380b303ee07a426884db28760f6c696811b1cc600cc0818a4b00b2474c240847f082a01fc5278a4d091e123426f47d39c1a072470894a31bf20eac28f803f0fa6263c73d8e8508ce184c1e187b31996200c10a8da6999713742a185411b8a4a34731498f9c22147ca518e09007e119c72187c707851f4e4c794a31c1110663e98418964310cc1fb498f8392263c7428e0d1bf2384427a803f0a3e119c1e187b9103a18bc3528e44931f38340e48df9007e384428f846707861ecc3df84f1013a122c1fe898f1b762c8469c83e107e639dc2088e9296431ed4389851f04c2158a4f0c43701ca4f924c7ce0d1bf2119c27a803f1c22147c962453f89ba150c2a08dc3251a3942248c4dd1b964a3473b43fb82660bfa0e4ce1103924b8c59089e11cb200fc708851f29423a5c04e83af09b613742488cd319aa33244c583c308a611541fd87b30e1a200c02a83cb1cd91246724803f1c22147ca508e97013a1bcc3708ccb1d463334248844d08a2337c4c7853f0c0e338229fc5851a120ebc26884dd0bce17a43808e8b09c211243fa87fb01fe208429f93d8999b161428f84010f7e3772665d4a11d2e3924a43862d0166167c6658cdd199a36c266ec1e903e212442268cdf19c61bf435488410ffa4a640e68b16999b392405984db19ba33a422781e903e2136c0e68e4b16320e1c72e8c53060e389a665d4a11d2e07dc0f484db09ba16dc665844d19ca3334a6c8ce6999707dc0f484dd19be332c67094d9886a3a2c1f981190891521e26d8be5089a2f8a724cdb1054e392a4f0cb21013a528437494d90a3e00fca4389e107821ef439994d7017e36bc1538e48a9af136c25b94d693c302cc4f0548788ce521aa6cd4a101661ba40f481f109b6395c245948719ca12f40e68b189ca74bfc2f94b21a94202cc73d8e7d1ca6119c4f0c1e903e2136c66a8cd70966073458a41c9a94202cc0fb81e903e2136c6c18d7d0392360424594d91642119c6bb94411a1e0f946bf811b02062782a6ccd7d1b0652846c0848b0dd2521c26d94d7897a3392a6ac521007a08aaa69c48b1ac139b629e923f1cd9534630f8133299f0c1c17f4e9b8a5a3a6aa66c4db09ba48c226fc2090eae137aa4fc4db0d7a132a960c79703d207c426d92e3293d137e20984df0db1017e02f85470799470630992c12381532e02792b72991290e26d84dd1486113452254c98dd21b8426d86c10989531e27e8e229a2f13e468b54c58206104452254c3816607a40f884db028606b40e4848b08d62c82a5cc6bd2971530629b92baa97f07a40f884db293d52f637494869c9f0a9472754bb89b613742038405004a142c23154b989b61312a5bc4db09ba52d6058859b081952ce30f82fe93a3040c20889d0a963136c26e8407080a005427d83c6a95f10d455e54ad89b6526aa55c05102b14b069608634a9531ba437086c2a70b03a49c254a78e5e0f3aa52c7010876492c397d2ff0be91c563978714a6bb4d7435554a389b652726aec46d1ab9528630e927ca93f071c263549d826a117a738c615024e0f0c3d987bd0f721e243a18e70a9370ee4232549989b61374a4bc58f08091abe37e86aea92b1a640d18378a6c31bfc3409360a927087413751e38e12478aa48d3c30ac1523ea019270a6470784991548d80be08c2721c09d1c8551de1539476a9170fac13b5487889612b4a435489854e08aaa43c4a3290b122c66a54838b2216faa40c2a71ded51de0d591bb0455518e2c78408a87b0a4c2818248a86f166c205541f8a36377c9f1d37d044d030608180c0a7b3027405e53ab898a06642675383898a133c973c1990955496e2c285e90b493e3604e8f8ca3d31a748f451d38a8201641e64f8d8b0a0ffa6dec5411b793ae62c382a524ad3ab6197824a9d57150c9f14ea98a82158a752c32f05f93a7e32286c09d3701141154e99807a00dc75c4e95850e067c1b94e5d825a0b9472e822a89df01041ae812704fe1dd48d0878f0eba0b94277822a82b701340ad8e75804a03623eec7dd078539c640e82e50fe20e1c31a4e6f87e609b2734c02501a9397e295861504520b8c72ec7890eb939569b98dd98e3a1e926d0c20127553586096861708b1350e6a18df09a9f14d43234d439b2636846a780450a5a376414c829b0552350ca2c8d609b43364c6d08df69c9b163c2e14da1808a14b46d08ddb8eca1eec6e9c52d008a0f026d0c22b05320a6ca2d8dcc9b1b161c2d44d6587022ed26add2c30c6931ce57c8c7506fe31ca27bc4f71b2534460ba906e89ef344427b852d0a5619b472f4d4b803a035268fc017004a034a688cd111ade347c6fb94631a9611bc7034d4b85be01146c64d1f9bee34446b78d451a3e0e641cd8e171bd6187c18282fa9a3f0114a318d4b0456347c7034d4b8532516c6e6829b1be1347e30984712879344672a8df707360e649ec830305be011468888310ece08a41288dea9a2301141cd839927b20c0c8c3946305be34446ad8d651a96)))) (q (q (ReplayFast.packedGroup 6 0x36da006c671001a37bc12f8d94865733d467e843714a10036006832a8437021410d432b8a3e02149e283bc84374f141e1400d891e10342338d71001a136c0228db1038a13243208156801b119c28f83ad010a136c232848d0e1e113c401800d042a086c1958d99089a0c1c49a444f8a3e136c22784510c2e319c1838dad1b31123626d875d045205246d844658a3e160c2c287711b5a369a13ec215106a490c13e440d88ca528424680410a42103423786711c7a097c6c2440d88ca12340208521081a19c4719825f092111962068df9091a0104290840d0286123c26d8479252a372c1dc846508be49f47188125003e1414308868505c60c5c125824f1b591a166998790891b10342468d9f08f236ea246c48d294236ba246c40d08de367a206c40d09fa49f429c86850a6e5322206d43b091e136c2069177091a388c22f448d891a34bc23892c11a7112360a18eb1296207dc0f487c31a82369c6d783e5023612346d547c384c21484248c0851aa51036206868507ca12442358daf1a5e3a24130803700b21f0c04181750ce238f23e1c7230e1e474c20894b11cf5124634283e5010a136c6d88e971a623a2c290826100b21244391872b0e1e204c8e9832b0ac2113421a8ce4892319c424846858d0a3a9c2388e968d0b11dc2358ea0881b136c26e94a108be49f4012850b081a0f943e184771b7634e474286851d251f0e6d88d311d1639f4342c26108223a0429fd1d30f861d92248ce3f1a6200d473f448f89ba37f49468dbe869f184c28f804308de4b12042c541010a14fc1ed8dfc8637098411440858a82150c18d808508f211bc24894a10d0902162a08543010a0d3c3388490869f0c6c02184eb09e64b1218dc5410a86021427584f31ae2123ca518671008a1a14248846d258905260e284c6810b150c2a08d6d09d60524a56831b1496098c6ba834f02ea1a14682853f07ca0f6c73383db0a861504525803509d6123c3cb82291aaa1d94081872901093416094846f1a211a1626e8dc7251a39aa22accdd0d890d3e22a8d7086370524a56854107c239ac22a8685069e0c6c2a18d6d09d60fb429f93a7063613ac247879d84be08a21a7c5410a8611bc238853f2882124218dc04307da14fa0a4c4550d0a0524020848e8293123c22a86850a8615046b684eb0a7a137412f82290eca1ca40a4928d07c234540ba8d288293150c2a08d6d04be13ac114875f0e261d8c3ce87650f761ca43a0875d0f12115434284f309a23414710812705ca0b8c18d8d7b149605d40a481870ace0d3c0428db90e060dfc10080e11bb2463a6bdc4eb07da0f0429f4d29a47e01540414a4b89ba34a49468d1488ab150c2a08d6d0ab6050c247825f1aea292c22a8d7b008a00dc29f83db07da34a26bdc54109d608a43b2875f0f761c4c2b385e91af614fc1ed83e51ccd35ee27583c09aeb156c6b9c6e10dde19ea6b6c4dd1c6a4a346e04d618606342609981589a0f01340ac4ce7a33a1c8a671c50b09fa170a247c4dd091d33765258d94999b029c1494a4b9ae2292c9718df8949735c40e48e111a8e292c12f94b91c1a136ca3986712946136c71e8e371997119ca424a4b8a4236924c5d2e31ae1213619782fa8ee3136c26e80a9081916a60e284db098d0f2e0fb81e902410ec69188e0083930724a4c8d7107960ec40e48e11296e363c4268db10b5252c46cf45a98b0e0a9404d851b075600fc4c58dbb294636bc2338f290ee21ecc3de87b706b61f6c399881729a202fc2d48d9909723582426d4b71b1e52c46cf803f0a360f042c382a5013600fc4264a47a7860f024c5c3ab08e6393c8e58f288e2300cc93743cb9b6e0ec60e48e111316292c1e58d8708aa0ec4a5d8e9c88ab13742a185410e210ec622a94b7148e148410a84db09ba0ec42c1840488ab52dc523875d29a90ec61d891a11006495c30b861306b638b4a688eae88a7015c8f943cb9496161c04d81c9296e262c523803d1c22148410a80b3056e136c26e94bb080e1014704801d0a0648fc6fe85410762136c26e8be517be2f8c22a83cb08a64afa525c1c9296e373a523c2ab053a37824c5d499039307246b88d95148e00f470885211c02385415591d70b0a02744c54a47807a384429094c11bf20f043de87671bea291615394d482a704cc0a94a4387e604624c7c41100bd213626d87bd0f6e1ccc4264815882220543df8f8c9317136c3b287610e62213640b80bf23d216a23e9c049250605623c5c54300ae096c11847598a42477a388ce73251a372226fc5910529123e2a185411b164a346d14481876211b4426447f841e1c1497483a6839338440e4847f1b0635f42408d891b0635dc239851d007e0f0c3d987bf013a137c20084f508e6147401f83c30f72207424744df88e6147401f83c30f72207426d848b1b020ee423284df1ae51a1626e85430a8235b49468d7a89bf1854247c62f0d4a35d2240ce110902360424583e51afe02cc0fb81e909b613741ed83ed1af6343c08d94c489030ecc04e83af09b611946b9927d08be086c28284fd024a007ca1d923f07ca343c6bd8d7f0066104402c87110f16474a23fc1c9016607dc0f484db09ba38343e994a308fe0f941ed83ed023612047448e6b1a5e10440818a41148e12bc5224481839238343e9847f07ca12042348e93016607dc0f483db07da) (ReplayFast.packedGroup 6 0x506c0fc5491812609daa47c03723de1d62a46c62d08f5521e2c585be99eb177c67a548585de0dda96bc4bd028e138c96b8178a8ef1bd437991a302a951ae02681548ed71dac1725451846a0d5413a54278dce1b7c36054178dbe1bb41ab863b0cf54fce11083b90c52145a41bc235106d241648189050a2d4fa60de80d8a5b30bac19e52998412051c96c9298a7cb087c10e8e8ca7bb004c12653db81fa07e29ecc4bb17d54e9e0558292a26f49c42555125841205949d34769a24a44dc88f905d03b21da4a2253c58026007410880d8a76b4ed4a1452dba6564b6a9e1c4c326491c5638a80bea78318249d7c3f304ed4e9e96c84e2a0cb05ac24245dda0ca17729cfcaf3028e318a9b9cad9028e2ee2501c43b086a280a9b7c6fd097613929b6c44d09094d661088d28a67b12fc1c68eaaa67708d4985c35104dd4c261739272a5fb49cc974c1eb06814b9625484a3033a49c23a5c74b04651ec6382930b0f614b1638084e8a57f1c04270529fa51a0fda94ac5411aad4a1e02283c2a4df01647518db2a4b7468c0b845ed8e0217b427452578e0a4d6291fc13b03f148c60d1819b08c53a7e022822890871b9c36f86c48eb701143ad41d98a8e52320eac18910864f720c0c6e70dbe3a7a0bec18103aa05f20dac1d90369482623c898a93eb4a3491b82d293db27d44f689f3886a27ca5b0c06d049529ce5398b7b068e2d82900c0a901a947ce66c85a119b547a62d08cb6a3c701c412451bf80da46fa8efc5a11711419607990649917059c0b28c8a9d4f2e7c7538b7a9a733ed469c8fc8a38301940318340a37f0ccc12551bb8f2608ca8d7c0591af1467e1a383491661465601a8ecea0cb029c1694fc5a5b213a2794c20f1d4d3ac60f981189d574ab490587b09d4f1c1498d87b09d4749b40404ea18bc6112274cd40308c53a5e20f85aa8e4b00e43924bef886e2fba392c0810e4a20f2747c19706ed3a3607782d28bdb1fec41085ec9d170b3c2f24b2f96622cec1c08b2e9d0b03bc741c21102413a0605380d482b707140ad4e7f97d62f3c1c08bd29cfb07840f681189cf704dc17e4e7986f24fec0cf80d89acb2f046b28bb299cf00e402b878b19ce020273bc04701a939ce10881c69cdb107c90e4e6b808611e430a92789cc752441e04e5189f613e47284e5d8b0a473272dc0ef1cb3084408c4e51859e092400e82929c9f02b41494e4b89fa13e41978ead003e0c02364c21d0d91392623891c09c8f185c72e4e45a942523a721d42d233d390692c94269c7f08249724e3d84424e7a71bc511241138d628e8632818300cc0604da98a4a36a2719c43727b536b628f8dac9c63502c87d4e2788724a7a0dbc203036d388e105933a9ab350cc90045498a923562697c13b1a5d33761068cdc931714b44c5431b8a420c6a710c03d1cb5385602082289beb0e648f14ddf8a36377a6f2c525235d378628d925a9bbb0a8ca284dd984164dba6e7c20d267908ee0b7823a9b970e2498f4759806e1d626e4c7972995371e12d8eaa9b8b011474c4dc384024dca6e0c20326d920d610a88348f631c143d84dbf85624fca6dcc0f1250d36c622093ae9b37136c8ca498383c207b408f496d8a82150c83248bd9306366c4b6837f1179366e1c0838d1159260e4ad8983070e22ba6c4c51f1079361e027930888cb11c42324d8596fe10dc5c24d838932102a6c0c5dd051d35f625792ac9af708449e04d75809205623cec51f008a1e722a5c5490a961bda6b6c28129291f4605380a32351106e1e787d10835358e0cc84a69abb1bb4373862b253535662c5852f0a2d355603581f8847708ec19f4d5384c6505a6a6c21101da07e269cc47308f23f12699c35306ae091a10dc127043534c616f82531a3134be0f881ef1a5b188c17f4d2989ba03c40fc4d15840e05ea449c21d076a155c91048919122224c28b4d1195d2310c0a38a909a1b0dfc5784d058b3602c4261840a99eb176c28b4cdd81c610ec9f4924a98cf1c148df4a5181ca10e42e6841a949702bc24f840a93170114a354935814e0a52408c4db25f91dc610181b48d0b35746a8449190021ebc903448da98e117a232c0412381114674294b71bc9113e15880d4843701048dd8228801b00346fc821b091e1bcc37084dd0ab6113c02c898b081a00d41f284510b3e146c30284651bbe17a44088cf519fa1ca421b808088cb0f94702445193160f942278035081a14e4a20821b294211447448dab1d1e04a429093bb1ab251dc7234451881a123c0fb81e922ee046c228841129623802228c08509ba474c6798a410e1e040c21d880d1a8214842b0444f93165284a208d2f0a720f1c0278d0d258252c469894c31a590eb65c58b95086a2e5a10dc00d089e097c1318d9f2882344a006c55b0a3e003410d844f075a097c6cd8d41039200ec0d5840d02524b3a1d6c21b001a123c28f855b075a07242328d411d1a11421d6c51f081a010c09483c30f7a1d0c3b382291b360eb46a044658ab6072466e8d411a9a358c02282a907e6507c6ac44518a3e156c6868d13039200ec114840d274d0eb60d5814c801b003410dd4a11c110036247855b001a086c66e86711b6e390412f83ac8437003470a840d04361144a5c8db088a3136ca3994851b4d086e10d825f089f19c46f7421b8086147c206821a875b147c2ad8cdd1b5a)) (q (ReplayFast.packedGroup 6 0x11b476255e7abce11e42378f2aabcf3c7c2388f18abbb11bc8135297959e4a5c5ba55bd84a656f2ae7c5e91e0d18d630a8634ab87570c0c055cb809a5502ae1c64509fe146407f86f50dce1bcc36f85370a5e577415f80ef2b86045cae780c901861b0cae581c5037a0b3c18981f92ad201540378ce799ce57969758f052bbe3b22975d5e525d63f2aaf2c26104a6412a673cce71e0a3b2477c8dad1df5339e8f78fcb1ff2339c7f655cf8a6e14bcaee95c3022e573aaf1cf0504be3b228d7cfef235e3fb2ae7c4ff27fe14bc27d85e3243a03bcac9864509fa13e437a86e70de61b7cae7824b1d1a24d436195d906d6481418955c38bc60fdcae1821127fe54fa7ccd5e12525332e7cc8f9f1f2a332c7ce55e188e211e486655dd8a5e14dca9080f1088604849d983f704221094aee4e75802e39d2aefc26104aa3b6aaeec6e70c8a13f436f95d90d85576e23f8b70abb3571489b84c6a0b7184c31a4edfa0b63c5c76682551dbd416e82d900d04b63f3a82dc25304c2416aaebc7c707fd57568088f7b08e24062ae9cf071d920a7c777519f94fa467c5e255d1a1d60a7c83f55cf86a6563a5b6cb6d06fe2b52ae6d08521820a6c7fc55cb8dce1b7c32286c30a0213fc27e86f50de64e5c06480c3038a06f418981f9026e465c18055c98a42114aae3c02b0442055418955018d7a131cae284ab02aa5402ae2c6bd098e12ac09a813f0625570ea6d93b30dea048469480ef2a4157063809298ab7f1b9c36f86c1030218f494d506b96f22b4c1bf8b6aa0431c04a534fd58bb6484ca9c4ee79dce408412d82611fa94086810825320d556f602b91eeab7714848f755b9859e54528f7c03723de08a2ab4c2212ad156de021847924f156d602c80572081478615591e0ab67184c318545d81360a74a2e55b180823afaad7c52522a956b601c8d8926aa0c6a64acc95161956ae32086c0ab4f3fcc1558f5ca10f421cad355a98c8a14eaac4d07b053e3fb28bacfef053e41f2843d175210e0a6c7fd5525ab125492ad3d07921860a7c7f555a5819a0af2a65d4cb088654eaad1c7f524524e1264acc9507062f62ad0c4b319a954c60e3814f29715496a989524ab3f0dfc1c48bce9f7f0e0c6484fb38032009c06c4895840e225265ecfbf08da3eca587cab1197a2c3aacec703074d1d6e296875aab37049c72f52ff8e0617ca926d24d1f3917c695f92ff0be1564e2c09592a6374c6c9035599826e0c4aacbc315061a56560998154ab271b7c37683572b191b3e38086ceab23394c271531d807a355a5e8c20f16071c1498e4add97a22c0c1be8adc8bdf1c0c2f7558f8dbe1bb4ac6c6410cf52f461c4837f17a1537690c94dd24e5562e0f181f302355626a98820704022982593cb2707020e345814b27994e0dfc593558781660acaac2c2810569560e37386ed005e55b431e82f1062604d4315558185024feaabfc21f056555f61978276aaf718f4189479581ca038c61147838f061e52abcc0a7056955de13b833304e155d61e983f6aae7162c2dd5571841e13a2ab7d3bb07ed0b2e13c82caaadb162cab5c5b90a2d1aa641686a8aad3554401752cd8dea1bcca9992cd0499559e68f8f32aacb1b9c376950b85ce542c1bb5563887632d2ab0ca21071a2762aafc1712a3155761e98072a8e3004ca38555b829e071aaacd37d044915d62ba85b50c11555ea3b8312a76b12fc9da55558a6a16eaaa9c63d05d60c32aa8c6f50de604dc91f554f867a09941a0554d8a12143c2f2553b876a54eaaa5cb0d192a0e1c6625549896632c2aa2d545163e551e1c08afeaa8b4cf41bf8ca0aa871b9c25584a908c21af41899541826a0552a9fc54f07ad54f61978270aa770edca65953981e210aaa8ed51d189154de0768072aa6b1b9c1bb952ca3e300dc8f8553380da5442a98c20f0406082452e552f84765042a96c595052d54ae10880cd02313ac60f18eb0aa5303b40b78072aa4313e4a904cbd828e32f264bccc7161e0e1c64b4e37847638daa93c2210a2e0bdc9a054db83c6536aa92caaf03fa2c32a91ccb5196610d4655552189f61792a8fc5250e495476579837f1879532e28394caaa231bd437386f30dbe5442a8dc5930811546637a86f32a2f029405181f89b0b36144f553e9814a4fa2a8ac5950525544e05681f8aa2349ec126550f888e4cba9d9c1e12765543617392732a1707ac19e55098b264872a83c04d023953562e98291052602b4a6a5505809a0364a81c02502a954069f98312a9ff07b41bd54fd82ca31daa5dc14709821bf4a5d54d983c65362a7dc15f068153e62588c52a9ef12cc0c491bca9eb165414853bf8b2a4efa3f5c7eb0f5953ce0318170a9e32b140a38b4e9d1f0bbc74753e1843e087411093e0a9df01d40bc474b845e1d2aa76c22f046553ae2bf8276a9d3083421b84e8a9cf525426354e587ea0472a71c5050a1617920dac1fd036a0e8a41fc147040e0e34260883f036b1ea43d687470ea206d2a70c6e70dbe1b0a5d9cad906fe2ecaa6fc33d067605bc1244e4f86ea393c1bb54dd833e0a4aa6dc1f3024153660f9811ea9ab174c373837706f20884177829300524a6aa65c50d0bc953262a783f6a98f065c1738376a98b024c13a54c3843a088419d54bd8b2a3332a5dc1fd09ca1fe43fb87470e9e06d60da817aa9731bd437981bb02a2) (q (ReplayFast.packedGroup 6 0xd4c0dd8686836b190401883f30bba53644c1808f0dce1b7c729953b036a55fc3b485b90d86131c32282b32a860eb469d82ef19e919162ee81b52afe00c41f9898329b2394ca9d87690dce1b7c36184c70b720f8404786ed0c8a03c42158cf5093218aa322c6e70dbe0eb436146378a52010c23c92c30c6d17b67cc924d25250eb664582b2836b394c1a9882f00620fcc2ee898307c20fd41f6859f068601d4ac9869d0dce1b7c2e386c3095a17b418184611ce60d3c1d680f108564efc1bc92971f3206d21a7cc95221a0d3a1d6d525159a3ba41d688271d4e0e243808a69272a2dd21d6d0c51f2642d423c83ac8bdb1b9c36f86c32b2654eca6c89830dea49cc18985ed0422053c694954d297117b60a186e70dbe1b0c2569525036a305c2f68ad4836b1914aed8ad5173e29c40da8b789da33d8c12a8f469ca720bc01883f30bba260c047959301de047c10885e325a61b9c36f8c8b0d850d3e60b834f21fa3e847fc8f6321e206ac2324c8b8b56550c2634c17982e4302417c0312b26322a1d6c3ad105d33066608fa508e63e52660c47708ea435260bcfeb04aa40f22eec031011219041a985dd02e204bcacc45dd8c82564c018810f022604540448c8b008e1bd437981f92a3217741588c1725a654ecab445dd8062044ca8c86f5021e1bcc0fc86412b2604540448c8b008e1774a9d9569182d0d3e12a8fed1ffa3de41a78ff4992b412c8278f85207e0d3c82345dd8062044c37a810f0de607e4023959325a617741b58c1699171b9c37986df06a6356260bc313037251da0c0c5fb023900c601881810f17111c08e464595a611fc56440318c8a00c43c54b6d8e02394c95f4b0f81de0462418c37f193920ae76a8fd704c2094c838478b83020af23a5c551048d17be2f7959c8bdb11fc2f68c1718f22ac45878cc119161d2a2f6c701155632bc63a8cad161205ac94c403183020474322858b00620fc42f64769842254c40e647278e0256422f6c11d0566110c74595e4806300c47ef444b8e4e5672018c679006106d638181b4806319140c08031057908c664a8b86806319142c581810dce1b7c08e8e7d1d6255fc15984430b563a2c32086c307ba0f9401894cb29c65764108953080631b9c36f86450d8612b40c0811d08660acc73e85b90b16167c14c95930d3a03fc2e382bf0bc203bc14081192a5607ec26395d92a0212ac308803100a6112c0a18769046217b476b875b1e3917b628e8631106220ac3b387131046158c2a08ed084631e2c118906b0bda2db45bd47698ed241ac27187f90fc611ec5ba8acf06fe2da23c5c51d0c6220a4418882b233a1d9c389878b10463aa47e84e8b8aa23a2a7e6cfcd1de93f96290805923dd3f8e5358b71068e2d6a7efd05707e2563a7d6d189053e462a798d0fb1e5b3c1c1308ffa8c8b1914776c6e70dbe56aa76ccb7118ce2e1264acb85086a2dfa56ecadd20e640b41298f3095bb2b7476c82551dd92b761308fac95ab2b7464a482796f62b541c48b388bdf209c2f74ea796f22b4c1c48b369ccb1c9c98c482f9e5a3a9a393c82725fd1c960508e64846320bc02b80810e461c9c8ce881d046213ac3928631223d3d167ef82a11e79339e153829b1e89191607f905708860fc41ee83e5290e1464a9082bf2b1e0d4c3228ce69d973f947ef846d1fc5394695a946299cf339c88a80012b6a3b2477d8ecb2529191632284f90302564c37a86e70de646fc728824b1cfa004c00f8d4d06f2055472583129e5711cc2338f2a9e5b3cb43678ad29e5b1b3c9998b789dd32cc423f8b369dab3ba476a82551e59415e0c0811c959b29645698ad5159a082421a86ce95a312bc568482fa0ba20bc82b505588e6262a814c537290d3f5e814825b1fad40be66c8cd7086a33226edc529205d060637381811bb63f6e32090629f5b3f6c12d902c9f57015c7c34fa99f523eb42368faa9bb706042238ddb200b15ec3044edb84ba3b6a6edc181088e4ecca6d8ddb2776111c2fc85d71fb354fc1fb4ddb8dea1bcc6a693fe8a2b04a4237906e84fb376c74d41818c82060437386df0d820ac413e8e8d019a032cacb80cb019a571c37386df0d820ac436184c7292a4eeca6580c50cf20d4c28a85050bbe546c8878fd90222045caab4fd9860204ecae24515a996162c2f29583088655d213ec6e70dbe1b049dd81810dce1b7c36082b1019a0314065959301fe09f4016851502aa0d4c18a427da21a154410e86e70dbe1b0414c956d2b06184402a801f02aa0c541898d330cf2118415f85e32a3609f47648fed1ef23ff401c8f9924f109f613e91ef006e098487e90d11f42578493c4f0f862a0cbc189427d9e123bbc77e827d1d7901fe01b807f23da08aa775c7970d813b7629590fe9d974bacaef8f049d8f3f6476e8ed71d8e09647654edd9dba097c1288eea9dbb3b747874fd99f9a098c12b825d1fb13f3682a8fcd04b6401282ac26104a641520c0c641030157ae292851f2059454629085270a5a4542af4c551049106060c09426abcf0954ae1c0451aad06060c09486905f14a4318882f10793b7612a8edcab7b150ca64c2551aad499601c9278a22b3c147fc95bd2095443e2c594e30bca55342a494c8a21b4994295852d21a93b1630992788303570c2dc81809d873b0c23c846f22293b0e887847122193afeaf38ebf1d86) (ReplayFast.packedGroup 6 0x42541ae90a083af08440e5410d809254c2083c10703ae0432b09c39502ca1d5ab08cabb295f52bc55a560f83d60dda3f0c4e508fa1f843fb52f38dfe062425c8da0a0d703948354a51841603949798a50892f0f3c9d68496a90b1a4ca42560d8e961f04306560b89f214143235513851e02aca89560984a2094c77a4edb9db640eab03c5cf0e5f1c048c5843b0e5d5816380918b08764e02b01c49b08b93ea67618fa89117140c28582ff29bd221e4458887005d05f60be93b1840e4ec2a8cc12d2a3158063768c8b067d57fe236898aabfb163c20555fb8ae215e428b525ba4b607e2afcc50f0a02170aafbd5f717d60e045e755f787160df4650544fa9364a2c1864ddb8a3e376a05dc03d0456513c05d55f58822575aaf9c50f0a0216eaaf8c50d09fe16ea3bfc21f0efd48fe1cd816d247e57be32a833cabdb0ba419c55eba536181aaf0c22f18e951fe293947f1c41577e1c38c90abbb468c6ba49d5840e082c4ea4d2f86de34baaecd2bf0d8106be1a2822f207506b60d68f35035e3d5a171cb1519b612fc66b42178a860c6412c8563101a46743c4821700160b8aaebd5d71ba5572e29b945eab8f1484130875926fa3aa2ae2d18b241656723f7c4af1afa4eb48b946cd896a45ca365d3ed032e49840e5804d1a11125636686cb089a121424a87e78fde1f9a2f0c39d0bc21bdaad7c211019a0732ad5d29b0c19567e82b925cab230684ac8554b808e552aaccc1a30d320ddaac9c57b0c1956460ce802ea6bf084491e43a3a6be0e8a8c4d1890a2d4d260d193488d2b1a4434a8516ab0703c421740af815e102aa81c0152a0555d638486c0aadb013c05480d2aad7140c2df555f838a0362aadc70b0c09555e00f8154a48b0aa4922555189ae134c66f554d838a0342aa5c0a9005d550e05180a9234d1f66040872b0fb154ee12f8e14aa6304d401754478e1e511a13fc7670eb1062e8d0809f04fe062c38655198c2e0b8a691c5431a45540625f838d1b9d53d638083ce8f63083c3d854d5a9ea34ec8d354cb8c7218fc67a54b98736195437b53438b5e4d0aa53c5d91fad50de0589436a8fb15cc2b485169cd3005c734517ba2f60932921d243045551de2ec91b10f3f1e7c16a543f8c460bea9e1c52b287d4efe00e80f3049646c2310c6250c421bda808c469202140962369024a6ab518c2d5933781e646a23cfc0f305290da63cf83688faf1f5c3db53338c36186437b531b8d1e0dea98bc20b26070e2c8c752b1829e0544958460b8e16182a97bc20b06fa463a975c37702821a64349845ca5b303a497b52c38ca6194428b524f8696493a95fc5b12ad54ae62c092b586ae09da94ec70b2572194431c867aa4cf082c93352978416039438185cd08724a72949c20b00fa499e98b810aa49f01f4926d4092606481a8f7d3032b39478e2b791e2a3171c048c551e38aee48828c5c20d087613a28c4c027081545be0598d4288b7116c255482f905e3ba6774825f04b23f2a2a9c5530ded447e233847322dd4456a16802f2562019416c4d39904e4a8469c477f843a0b6a2f9c5cf0be61dfc164510fa62e0422878d0cb21ce11d47cd507398862ee41be8c38904f209c8a950719982433c87c84791f3d41be23a90cca0d710e499b482fa15e20bc7f4505da19e43bc2378f9ea0af07940f680cd1ce6556c0a8941aa0971b9c36d8606a08f378c15a502da2fa42ea7efc20f26353f6e2b98569244100360068e109faf15f47e8c70b0c193f2610a825300ae51f41114fad8e02080ca534ac787022b1a7ccd3ab1ce6133a0d6c1ad03623e4a7c1c5370b751a1e1da868696cb2b245be838716c92ca61c08b28964f2c9caa54f7f859e322a7a9c7010dfa331a5cecb9d174212e45694ad1897a2b427a8c29d2109119629584648323083c0c84e8b8b2a3a2a7a7c52d2bd53d360e295ca9e8b167cad74f438cae4b6218dc037063538862938e209d1f1a4c7474f418d1a4f0a78ec55723c539b62c98e6c8833136420c4eed86962f4a774d04b04a23fe246cc6bd062920be12a903a8ed305949a646878a9e145a1a7d0b121463d547f48525069e4d548eb434f8782374c01f8f3a836b168c8e583bc806300c40da83f52b1d06d60da86e71fb60d3c0da844700620eb61fa8608869f190401883e107da06d42ec85b329aa564c04785f9088e322c2eb85d50ba60d0c37386df0dda1b0c1d68983069e130c7398303029e117c31586e70dbe1b0c25686871dd21da446c882f1fba0a8479c48d98dea1bcc37688db11b2499a774c9051daf11fc5e94687a18242d47f58c171b5a42da1a7c6e706f21b7c36184ad07da322c34e9501098e518c24c802502aa17b41a79296875b0d4c36f86e70d8600c404780890dea1bcc08781131dae0eb40de95510d0d3b5e04780890226036473a955e9dab46247d6918b053a3d92765cbdf17ce10d45f44ea79d4e2b2a64fccb5193e0dfc58e4ea796ce0dfc5b844058b261012729cbd32b3e2b6a0dac1b51dd93696a4d831299cf14bc2df4c9582fe4c0c1cf4c8b80ca57a23b4c76919163b2c1508f4108da3d0a645c2a705363d3c2368f5295ab14b46d24acd995a0e2458a482f854e0a6c67382551ea11da63b48f44904f45bc2378fc88ed30a6c1538f4c8c8b493caf445dd8bba57747c145dd88da11e47bf43ad8dea1bcc18991a328ee))))) (q (q (q (ReplayFast.packedGroup 6 0x213c1d485c5127638cc90584371e36139c3bb807700f61c62472c20707221c743fa8497a9d224ea241c41712ea0d2c1a1848307720edc9a483b509aa081c1c88497122224cc4988167135a24540c181ed0e3a10ac3fa88e4922b26b448a81f32dc608b44bb49ad8e0a24ea4bbc9770f0a1ff4472969f127e26268c5893a91cb10cc4724977876a0edc16485c70b9e10a4220893e922b0ed41db84310b8e1b9c48a87851e4a0b1a48ad68d127e1c0c1db83b5085610cc3fe88e5aae224ea24bc3b5076e5a140f9898905ce3e34116968503d6057c1da82070766245c24b843306e609e416287812d960c343a381430cda4e8c0bc485b8722062472a44978caa54344d686ff122e0b9c7c6822d2d0a07ac24b89a68e3f113425a82e71f1a08b4b4281eb06e609e416287812d960c343f181432919125e27487f5245224541624483ad26120a20bc97506960d1c1a1885b2d26105c072894d0907235c49882352c1d105e4ba8347129625d41a382070696216cb4983430caa5b0c173950d1f1a08d44bb88eb10a61bfcb1b83b905ce3e3411a88dd076e4d2447086552a1a23ac47285cd0d0207740ed88e311b612c421a8497089a105c38f8482ad8725d41a3834b10b60d0c46382352d131604137485b8686252c42d80dd076a0edc07180e51222262448b524b8afa111c9254989aaca10c248ac27906e5216e4a58343122a195406e83b5076e215c42d80e910d25a24a85491592960d0c48a80e9125e19544c496c30dce542ab71c655067d5b8637e84e4ad6f4abc46582e72d6d5b7e25d847ea2bb11b48ae56d7a23611b489852f18dca1b0a1b4d42925e24ab20e9c1d306d126aeb6b89ab122d5b7649f85cd12611b36b6c87e70d99290e521811eadb7081cace56d9889a4192925c3b3076a492ab6bc5cd0ba22482b6ac3b7077212ac9d584a2ada700c49d64fc584123f12b61c3b5076e5b0ab68c211019a2c3ab67d0771fd20a7c8585605841a5812b66d0771fd20a747aa5317897e4a42905c6fd262e482ca7456cb85ce0c2a4d9ce731cfa0fcc4c144d589ae13544d9488d911a059c4d056bf81ca038cb5f56c9805a008c014801b110d1aa635487f6932712c44c956198b9a5862b63c7050dfe2712b62cfe90eb6428a3c6c6170f195b0e0788430ad831c0c2fa56bf934e5a4c48f56bd8a42391ab5dd349098d5ae6153898a9357173c4d554d383e21bda3eec0450a5a1f74a6956b786863e3274fc52d1d3d0c661a182dd045a0c644648f8d8caa0cea3c6c12d06ba0b943c68f1a8f8f1044b2987c71f195ad69fa83bc987f065c1b94c3d987e30f20b4c16908764852b59c0312629583e173833b06721b94b0756b18a823482a23d4470f655abe2968226a4d749ac46a56ad8dca1b02b55c20d0e0a5aac27487fb0b8a5aac10683b5076615fc1fb807509ce5a7cb56966524ee245ab56d27713595aae21984372d3e2622b4dc3b5076e5a6ab54c20d02115a7e1da83b72d155a6e2219538917f5a6cb4f88bea497024c1fb4335866a092a8ccd19924955a9e0b389b4ad4b12f4257885127a621ba56ecadd10561a9c76f56a3841a1b3ab4fd69f13895a8621b843b13555a7e25989bead3b1734367569bad3612e425f89baad3722ec25888b6ad330b9c1865697841a042cb4ac5c50ff6462ab49c5e3076a0edc07d8430ad2307ac0f181caad1f111c2bd83f6ad1b0ed41db85d708615a2e2eb8428a7a706649e956898dce10c24d7c167135d5a1e1c09290a2f303ec8bc568585ce57bab41c4f90a0a15a4af556818326053c0e5567f8c4a1172b3ec1670e8e1fa468a846b090559beb378b84acf71ce49e84c3f871a512a61ecc3f28952e762608b1a95a32b445ce47b1987a312463883810f6159e635d86b50ded59de29a96608faf1f5c21e56758412083c5585673841a27a2b38c62108c559be565933d171159b63848d16a8530e04a14566b89361a6ab34c58b0b1a1bdab33c4bb17114f6ea8b93da9a3b13e468e542f8a5a50bab32c5d92c8d598e29a861d0c8d4e6e166939b09bd598692c85170b2246a29cfd39f1535325e9ce821103f2047c061919697df162c2c893149653190c29d4b05992e2ca4582838d19512ca61bf8b28940f281c5f78bf8a2a34f44a8d915097232e4421b8b9eacbf053c18951518b560b52619cc3315360d1c62450178c3a118a7a7d1511e9e405c28d9014acbb18e431f8516acb74f442d5565985260a3cb2bc59906ed59561848156aca700fc1e056518caa0d02b27c70b2b5558f62c8963cac9b03c40758408ac9700fcb24c51f0a86398ab23c7090c1959163e880d8ac87031ca815579aaf20af2b20c6dd0dda1832b1fc5b7056958f626f829101560b6269bc52d1a6d58ee2eb953ea75b03bc16c449582ae3e7a249c44d092a124c9d684e0ac7316441588934ac6f111c385857b25b958d638492ca909321247fd82a71ec934866908d889b3b367475c56338886560ab18c597093a102ab17d43725f2101ab16c7db08b1157e2af8764ac5712642315629a26a11e488d5627897a319ab12c3470895075625c81d4a9ab0a3c07a94d4ac4713ec2858646ac430d1c9cc4ddd9bba46843ae91d6ac3f188c180561d82ae41c2b0dc4fd0b75586621c8e64ac2f14d42df54578c2604a4a2b54898a565222b0ad3ed06ee1a4c3235531a0ee) (ReplayFast.packedGroup 6 0x4c9c44044ff831a144427f850d0a0e1a0444894ed10f91a060c693988beb15ec1d983b525120fdc219802910e511360c689a725b21e043c9823313690ede1cf895911aa006c0c689b71132270c0b594090e8e1ea41db402d81fe4a2401643b78ffe25d2016c01b005a0edc01688d5136e270c44c816b249e25d21dbc18d07660ed42bd83f708660c64b5f89b5112e05ac1028736863300a44ba402d80360e7c0c683b3076a25644a78955110215ec0b3820d28120fdc3a484330882171493b894c8053063423d401b80ea235400d83191331006e01680230052006c443807d10c90e7e1cf868100ea19c41aa8353076e0c642fa844d111d17d600d802d02b217d2340c39f0ce20e7c00d835312ea063401681590bea223c4d7924d136117d61d983b90bd911ee3828fde889b236c03e886a876f0e7c1a9893e873f26641cf818d076e4a242bd941311a90ede1cf89752c6e15ec22392af2dc607ac957870b031a0edc1dc860d105e1b9c46d88e3095611fc25788e0873f25d4226847b24960e7c439818d08fe174625684e7ad4a21aa1cfc65526b615f40c683b3076a082c1cf89970e0a481c3d687fd164213a21cfc20b031a01d41f9969f09aa225cb5f891f134e5a9c0bf87450e921d1c91485c50f524e1408282a1073d1356b4f820b031a1c14b5584e708fe12ec4cf447b92ea063444c89b7040e059c2e8847a889b113444c89b702ce25d4103818d09aa174603a817f0e8e270c3d4920689ab113423dd2b9127d11364ba818d0766113423d90a30afa093c1f986091fae16dc37396d5098a267426a8993132d13560c683b52222400c6d6911688f706341d990a30afa093c0c683b51dea42bcb5890a4889b15f447e827710f6059c103818d00ea05fc3a387a9031a144427f850d0a0e481c48241918c9e5b620c7c655082d0636b648975068614440c6802d09aa0bfc22695ef03e606440c78207127624a423d8319127d11ee1da83b708f610cc21a9539126111ee23d8b0311de0dfca9588a889ab49ac0c892b886330ecc1da968e8323063c0c6834312ea0d2c04981911196238c463865507ea105c18c88da88f70df4581444d92ea0d1c49244178e0e56320c8c347069623220c7c18f032225d41a3834b11924ae44924191831e06341a18975069625d41dc81912572232c46e88db11c6488c3f7889d11c2366c18cc41711d50646288802d05fe231caf785812aed063e4ba8029031a143423d8297251206441f983f50686144401683b5076e135432a8319045a063cb4f842b085207cc36f95ef0cf60bfc32095f105690c66288802d0631063e0c7885f10ae21b4439886b10d2418496c87ef10a21e1443793d30ffa12b4956418f87e64a2403a8997040e1c14273899f089a245c4d596a1031d139e072843725da53a226ad2890046141c24bc24d04dd11ee944824f07e60fd403a818d06860eccb498975294e0d1c23d895512b2253442e8437252e2944241cff31b5a432a23dc511005a08d418cd30b05fe3e320c8c18d068600a4286829506324a240c8897510320d1c4a5419192ea0c64944858124d20634014850d052a144427f8507077211ec0c888f511fa241447d87ef20c2240445093d31b3612b4b43890e83234a241f98191123209ec4b14191840e120c42f896703223fcc14d8b028907081c1be827b10ae247c0c88b0288f70ecc1da907d20f63f746d6908483230ed41db83b9087610dc22696a1124225ac2158429032207b437384ab13791136b4f96ab12c2105e1c092d086330d0c18c83918b0209da18cd269031a00a428682950772232c42988c311ba236c47183192d2625d446b92ab0fde482c44e88e11b3623aa18cc8cb0a2200b41d983b9255e231413d9033210241ec18c846d08de41d484494cf1f1d0b2eb048eda831f139c9a88846831b25d41a3894b125e063432a841712ea0d2c103839107720edc9a48343076a5a14173950d02be07ac0f98f8d031e08d416596c72aca10c4434844d1346269ca7b88b285970d0c4ba82070696105c0c6818f05ce3e3411a968503d61954a8683b9076e4d2416589bf10de26ec22688bf116e0ea61c6929085970b9c7c68235045a5a140f586552a1a0ea443b885710e612c42e892ad0fea48a4165837287531954a8682e71f1a08d4b4281eb02be0ee41db934909aa081c1d489c5089a216c45d444d87720edc9a480290a1a0dcc14984c52b5d0ea632a950d2d8e081c1d484e5096226721d4c2e72d0a057c10387f90e8e5b2c186866d028653bc13b418f86860b9cb4281eb0caa54341dc83b726920d6cb5b88e111d61a0447184b12366230c186838b0c5a4f5a0c6c655082e25d41a582070686120c0c6818f2d0a0b9ca8681eb1f1a08d447588e3241646cc461418f881e1954463935b127e5b743818439031e20942fa855b28a201d408585c50eed063e3fe8988831b120c32a841712ea0d0c0c682e72a1a3e34116818f123626e496c86ff0f0a1ff4a7489b4831f0b9c7c6822d0caa54341dc83b726925b1c0c794e90ff21fd43f1922925b2247449184b12d960c340a1862d1232113423d418f8caa54341dc83b7269226ec48f89c50e3e26c20c6c911135a0ee41db934909aa24cc0b3893711ca06240c6818f11520ea49c287850ffa125a1d4c35b04f24e5c1d487778ff6125a1d4c9450ba2)) (q (ReplayFast.packedGroup 6 0x50a40e99362835f00dc7e44007800e06bc0db835711d906de4b881af12161bfc00382a3072e088410e94930ab621e41038f8d0afa23c448383470b9e567485085ef207637b484a87a50d3e0c9440241af800e06dca49857f035d0e861f090b6836f0d5c49641838442425a013c57f04e1001e003802711ee242c46088f312061bfc1c084d3041e4fbc3d687a505460e5c110821d043e40f483c9097045e0b0c160836511e20e4c0ef81058c9253ea013c007004e25c44cd838112b9009e4b8899b03060a8c10e86ff036e1eb439d88d12afe02cc45880cd004e21c4071820b020a40f41298fea804f0a8c0158021004e0064107886301c6041403e888683ab0d2c1a2887e836f463c9f788948307001c0d288bd1336060c0c3895b262e25920c1c007034a22f44cd81d503061eb44208dc312fa1d4c10f895b12fa1a0c37e81b725ea13520c1c751000e069445e899b03aa087c0c1897d2b0e06da0c1c75103aa088410f8dc30f4e20b40c18965097e06dc3b880b302860aec2cf86af0c5a0c4c4934183830612fc4ca41d5844223dc47989030dfe370c3418187097e1eb43d38751105a1dc435581430c5a0c4c47641af843e21ba0c1cdc30f4e20b437f8187043e50a497a8da0800f266c110821f06e6065c3bf835b054608740c181d5074208bc35688af114a1c6c27381af1f9640cc81c8f1b0b120284277877523423e143c7875d0612001c82744e780360a8c273822f0a261404287821d0a121e8c8c484e706b6144c110802b043a087c8348fd3206e414429385870006118c83347a3a8e6410a38dc221043e0dcc0cb86ad0566227a003c00710651ab61518221043e0dcc0cb818303aa1dfc1d0822f09ce0e344bd84b909ce087426590488007185c0018e468743251c1c688aa83ab23341c6889a83070a8c1d08183045e075446043a18442087c1b9819706ea19f43bf84e7128e23c44a888ab040212e41d04183843a3f3c110821f206a0dcc0cb83750cfa139c1ad86ad03060756110821f06e6065c27388cd11be226c37f820103a90e8697992f526c5060e1ad84e70442087c1b98197043a40d40c182a310ce22bc45a86ff068a0e843d687a50f4648a496c88750e364c8243ac4b11171219e10e821f04420dcc0cb84e710ce132c82c486789ce12e44c846ad91ee230447f889f068a12e410092f30d5a4d8401e852b24863ae23bfc221043a087c1ba83730dca4ba21cac59f073d0dee37e84e88547244c10e821f1d1a0a8c489888d11521122151c91306f60a8c9f28867072a10dc45488748547244c15193e510c50a8e151889d119a0a8c3bf835712551dfe2c0949285470dec1068b0305461366110821f05a7426c1ae907e8547244c1bd82a30442087410f942d24720b4c37394ff12d10e56446821d043e48e44d442a3841a2c0c446821f0efe257c15188f32afe0ad4059859f1c4d0a8e10f83951c4e0a8c1548fe0872b087c15082a71fc10dee489888d134a22a44e085cd09b2088410e821f27ca50b4169887110ce1bb437380dd03da4f841bd895312ca25f41ca8221043a087c381820b213641fc822836506470d9c1918325101522a610e821f24712276489821d043e48e444e48a18c920d0244ec913111a4f9444e88a110ce21d421b89a891430874489821f049e006496980da913b244c9f2888d043a26944e0887110ce036c7f9904500ea095494b897c90cf244c446889d10ce21c244ec913111a10ec21c89a490cf10d44334899841e10d43934897912e227c1bf88f2912f0df41c488ac8eff088410f837306ea07b4373877e9123082cb0c488f86964a4a446c0fb0bc61dfa3f3c7e722e51b3632786cc9103083c732486b843e1e820eac21f056a0acc2cf80b303a91d4e3a9886a90fb1a0c9b1487b819a55fa43bc21f2c7d21ce10e903c90df57cc15a486d840a01f40bb486b840612fc40096e089cf068c273444d849e1132434c70524cd21960a38aea90bf4acc189485d8036567a42dc5e32a35215e2a6826924fd214e1bb837310a31664666484f80361c2c2bd92a8904b197433486f68fdf07143f1c0a92671180e2fd860326651e062a1852104aa158a3bbc52d0a3e3fe23a4cc61087628723a2c43b14011cde32985588e3f07940f681ca8d03110434046ad8dfe4d741d046818bae17d638586790c19174600d86930d2e51f2288c039239914360d692a48a0f0e1c62544e78442087c34c837a89ab12fc35643b98956129434684ce876b31941c68aee87672e545678b75267a2e6218cc52f0b75063611b9536805316041ab9490803725d418c84d500ea5b244cb8209003606341d983b5077200a490384e7086610d43d4969b07ee1d1c4cf888d0cda3b0c68a431989aa01d44cb83b3076a19e418c83f689ab25d4b6489970412006c0c68029240e571421a87a92436135227fc20723de3452273c01b031a11fcae285d0878714a41e144d593425a6c436444d84963b9a1dbc20d073f10ec9ba431988660c62016c70b2595006e00d8581049e00b41ab818d07660ed485790a3214a36b47f4402d927e006c49d8975249616040c683b3076a00a423f8433095a0fdc03a84d509cd008e99a81ed2365006e01688d500360e7c1db89750046141c12583b50bea36e495384ff12aa247c117844c89ff063410792070f521d1c3c984ff129e) (q (ReplayFast.packedGroup 6 0x12c458c491b896612fc67448ff91fe31621d8c4db09ba0ec20f8c4ad03d207c40e584db1236249649284bd2b41249658c84af1629248e28584fd0b7d248629b85be923f004c6a5491d8c26185472b94ad1c39246e58d94d719ad194632986510dda225ca15476b88c6187434486c2890f193c1948919090e185c3b581d89233193c832491787023aaa48ac0152501244e02393b692234b6c9e28248921f190c31d851692173f5c2be941710c1241e0ba9456920b14b4022846d1ab50f1629484730d424fd41e24903a92a0c02480c1a30d3252541bb88ef23fa4d2247fd4f918a923f62eb844126891cb6396945291f74dfc3ac48f982ca1dd247bc5d708823f5a47ac70b2b2523ce0378d5491e315dc2b7851691df02c42cd829291db0df45e848eba8e6102c2cb86c4892312446be48e581f200ba471c0c91ce523869ff811891bf10ec10692ee91bb10e44f9444f814e113a000c0010016052a22cc12908b1159e34686c08acb48749a445538dda1b7c33d44eb8ace13ac2b2454f8a9e154a46dd1a503b11f9e3f381908037006cb2748d78036598246ac01b192d233600d96769197006cb2e48c980364afa463c01b2d05231600d93d4821b006c08648c3803657ea45fc01b2a9522f600d95d88d2b006c34a48bb803657aa45cc01b2b2122de00d95aa916b006c88a48b380364e72457c01b20ad22b600d91e29157006c94e48a980364b0a452c01b2561228600d934a913f006ca65489d80363f6a44dc01b28f9225e00d9342912b006cab4488d803656fa443c01b2a5d220e00d952690ff006c67a487b8036357243cc01b1af5152600d854890ef006c72148758036506a439c01b1c8121c600d941090df006c902486b80364962434c01b1c79219e00d934090c7006c8ee486180364a6a42cc01b24191b2600d86c88c9b006c326485580364902390c01b0e41074600d81d09083006c91048058036465a3eec01b231900be00d802e8a2f006c28b44058b5658bc20293368f8f059c92b47a3a10a0954819478f8e1646d23bfc221043a0d4c7c64775840e32523b8c7d508791d4e373860c8ea307bca6943698dfe0da238dc221043a59421b3c20306cd0636043818c8dab119c3ee46af8b9e5b02356c5250f8d1aae1c692f28d3f083cae24683814e54d2192c5130649192602296ae8a1f0d4cb4245018c4a580a277cd311b25139e01e948889b314b46ed44d78a4254ea26ac20f13a9134e105959c88b705b4af6419d833a116a1cfc7051ea50d9e37e93b486cb07f496b435f807a5172193cfd52b050c9632b8e3686470984a4742cb8c3a3912162c29b09dd0b0e1308fe485831544966425781f25572100d2f913e9074e1658fcb1fd2095c7644105aba23fca010c3f51ddd001e151821f0042074c9c58105000e087cb1f88f8820b0b04082820110f623e2160c21f020a080443d85010a1e0b12082c21f064a0ad42cf82b310c60414106820b12f9060e85e84672169041610e8021207a087c83c81831be602cc08282c10e021c0c4be42c192fe1c144e0410585460b040e9836705860d94010839706460c9c4bf8957020a2702193c2a3073e2652192c02103060c940e982a3072e088410e821f10aa241c47b80e30b9e082c381931920f240f46f987a506ca0d9c38e8323100a057c45088f0864b074c01082a3043e4e2a162c5bf210d008601080070442087c90c895d06fa25c2010c8f9004221ec10041d581e2469a010c32503a600844b8837d09ce230426988ec804307544bc84d7058a093c15184d501c6074c1cb80210032220c04a820500fa059c3aa8221043e0d841af8ef0858b220c1a18221043a0d247c6894683ab088410e82c506863e340ea42c583a60df426a82a301c60c9410e8995240e1ea43d687a50f261cec91482c5064e319c6ec8869095a02cc03a84d92bca08048c2800704420874300957f27260d0447844d989b2074a193c1d306fa135400383250e1210cc21b88f9130e16dc8da42c581c608bc162884706ba1b5419344d583a6001c192821f10c20df4b1f8854872b3d2414d8f38864b0c94110821f000e486449384d5064a0a8c10f837d12722164476893d0d060e521dbc701076d1356495832589a60c944688021043a006404a95e489a7001c110864106ae0c321cac20f2afe0ad40598394864b088400386410cf20c32100c9711162088410f8007243208041bf895c840319244a481d310e60c9426a82010d3e060c15182c10586134c0038397043e0d94191963f0d051a7e1078203115d1a0e382870112fd080632484d5064a088410f800724320a8c1cb821d12ca22e44a981870306139c4be89c104021c0c2e79551207a0b041914649932a192419281d306ca060a324c3250546087432482c1207919262698221043a0a8c1cb8971041e4fbc3d681df02be5942273c877000d13561928221043e001c90c82a3043a1354479889f1206061c10184e7030640f41b382c305821924478810511ed192615182c10586134c1cb83230e0a23da273c221043e001c90c889711ed041626982a3072e088410e870527de1eb43d281df020a201226ac3250442087c0039219054609ec45684d50712256a26acfb310d50c960e98971064a0dfc4584325843e41e20e9c221043e001c90c895c800f001c14c821f2bf2421a0dbc6830dfe) (ReplayFast.packedGroup 6 0x98469b495d8a3a466a41dc36b00b91fc623c87f110760f0a4adc02502b12566024860e92a7254c4ac8fc308e63ec24acc46708d23eda4a9ccbd1f8d253e48d847e929702b402e49499ffa251e87e82611e11221e1a88886928b10242038597094d24f608b8450925f0b3ca96491d80ba22cc307491383460de41bb85ab27e64d22479cb8d09622e4a000c00111e5241600093b691ab0004489454f8002153a301c0010c052096000882490df0004a1f460f8002183a42ac0012735212e00093da8fb30004b3447c3800259c23aac0012cf11d0e00088d48e4b000492d46f7800246b2379c0012a251bbe000961e8bc300042f046e180025772364c001247d1a160008d2c8c670004a8b462180021882311c0012665152e000917a8a2b0004a5c44f38002353226ec0010a95136e0008df489a30004311448f80024ff2228c00110dd1036000940287ff00049dc43e380024e1a1dfc00125910ef600091ce87770004425435d800249ea134c0011ab107e600086c883e3000442a41e9800246da0e4c001238905260009202810b00048d1407980021bda02ec00103f1016e6a995e2801f00043108e98801b104402c87d908790006000800d03d20722006c00109ba0eec007805b1a7a528c3428d6703d2384400680852bce350202dc00103e2383426d81491ae1003e6a381e91c22003c26e8515001a01141dd892e801f000426e800f0a4a14a46b581f11c1a07140f88e0d1b6e527c6dd400fa99a01e426e82691b4e0ef43d987b90e1e1efc40e800f091e00342088dbb00ba18ca007c4dd00f20ef43d9870f299a369c007898f00b509a600783e3299a011c000807909ba1bcc1ae885704d20c5c6d18da71ad625741de84110f661e243df95190e4a36646c78133014e22d21aec00f07c6362c6d194cd00f213746d383bd04b347644c7405d89ea13cc1ff8009079900060f4825909ba010c70893cb0f6e205c00094b72932533402e825509ba147c03c8d8f1a820d746db405d80025334a4c83f900f213740218e1127961edc40b851f001a01747578d6708a20d762f491d080bb384420684dd008638449e587b9103a38d43098001293201e426e80431c224f2c3da87130a3e02142ae95b70bd218544a5405b87c2368a000ce010002384412c894709ba00341ae400180f213740218e1127961ef43a187b30f7e1c3c042825904be0954247840d08220f34004800b00ba016c00083fd077e07f40c4800f00ea1344681875484b3365456a84dc80f3137400783f304b23a24a5094a3295a3a4c03c8d7e84b3003c1fa8e1107c20fcc73384dd0dc23a4c338800d1c7609646d68daa8dc3003c1f984dd08da184c93c80451b5516a601f92788a2b137412a8d3684d30194134932889bb37e41f6800e817706ac15380ba879710ec5c743b1838a59520f4c3f5001f003c68d4079927a56da007c1e9001e0d0c03c83eb1ae501e60f4800f00f209741a183b107961b8437784dd0cf616042bd83f104623a4a1e5c00f00f2097474f8763103a14b426d81f11c1a131434e81e906861b8437784dd03ee19ec2c0857b07e218c4118861124fa3a221d8c4db03e23834262869d03d2003c03c825d006e398448e852b28ca08a20fbc613120907a600781e9129e050c1e5866d128a07246a841e983e23834960800f00f2097456a8079001e35dc336817512a5046e5568ac307022aa203ccd13001e07c470681f703d2137403c817507620f6c6e494b107ca368c6a0811b1b4e27446d543b19b3e0ec4708866d06bb36ec4a495b680f3344c6b5895d00f2384433683eb1b76367c4a4846d24c901e62ad814303920f2c6a0400f86ba14546cf83eb001e350403c81c88a2b003c1ae8d411a2637bc33c8671039236ec4a4847924c90d7668d80371bde19e43e14079828607c4a5f8e0c801f346c6f7800f00f2384404281f11c1a37241e5835d1ae2256c6cf81f11c1a136c26286710d3a18dc6dd43cb83e216a470643b19b3e147c28a8daf294252b46dd89591b3101e61f88e04801f0ec421981f11c1a372437986e109ba003c30683f7251a57941388230801f07c47068dc91bf2346c1ef8dfd1bde0f2c4b08d951ba61ef43b38e9b05321d0c3d9870f15aa01e403e803903e2383420883cd09e2575c00780972a9a35c40a5867108f238624b0c3df12c210446fe496189ba28d21e5c4330795257e3af87131b6525766d794a31ad5255e01b8d56925f136c70c89570c2a184c49749539c2200344a9831a8f871f0c708495b84c2355a4acc5291c51255e6fc92791c312556155875a92a747b401b805704a6020a4a8c0250529253e0f892c11c190d761ae80430072343a1aecd77006a3492001c35d000523ee29088fa877f010c0a6883b077d253601e93c28c6b14ac31a49498c2618544a48dae9297136c716949b1d392526a568d98925f24bc6f4494784aa36524a2ce11001a348c6c4493f8082532249ec6110c26185493e8e24927712ec2578bf692731fec2e296a8926f10e46794933840e2aea498cc81068e2aea497d49b1c1124b6aa48b088dd32e242588b82896b10cc08f41f183e2136c22ac92b19ca33b425a8cd683e312b40f8892d02861ba4370866d08a924b625694a8925724ac25d84af19d124ae66d84b119a924a60b38fc4924f246c6768ce509722c6a48dc91b163e)))) (q (q (ReplayFast.packedGroup 6 0xfd47644021801a15ac7578e33088e008414fd30f1f91008600680211c66029c1f78e33009e027e223856b05323abc04f80d8804336e42d582a91fa60fd42f380ff004242dc85c8f8f2169027e742891080433bf477d8fcf1df100361f5829f004200347e985e701fe3f7476d8fcb1b22161c292803917ee20f402b87b30f6a1edc8fb87d5102e10fc2d186fd04120f7c3878edb07560864aa889930a8e105420991f51006059c325867f1016202404f87e90e1a115c242429f801a0fd4ae94021801a03fc7e3800d053e0082006c00d1fa60fd476483df05324a9c47785e701fe09667f68fef1f1e3fc2006cfd304b20f7c953829911de179c07f80370ee2326412990c7001a43223b8d03f20823e3c82142599fa60fd41ef92a7053223bc2f380ff0ee23be477e8efb008a096492447719dc23b8c77280450ee249227e9c447160d1f262c487c8836b149423986a103691f2605084110f92263a7e7c4110fae374a7e4c29912213f1e14f90331db6326602b82532a3d2c1e7f990bb055243aa57ec59905210e1664c8b0715fa0e145884fc3800e00ba7dbc39b0a2e196426894de9f63315423f8c409f1f10445fb4f858b3201e27bbc3530efe3d227a9d0a11fd20aa48584f498e16231ca1186070cf6174c4874f45ab464d92792cba117a22df2778c36d1aa13b766a28e130556364a76dd58921a53a767f590c11dee098474e4ec39fd643041308ef6960f0df41c58b069d730a64afb8c91070a32da64cc389071e0e0c64c4eaf8532024c722857d04ee09c41aa822d05be111c9d994db1fae529c27995109d3f51e422394a69d3b3fac8608ef7216e148401b926e9d33024ca7549ad9fd640f48608f93127f150c49f485590aa26b24b8c38f12e13a4e6e6829b1b25188e31184d106251e867f9829b20fd0e563d08395054e0a847ee4e558532516472a4e89a1423d541538fe8909321247f58f570556430a733c4f3136d39962c495f49cc73fa456a90a29cc31c24018860c9caf1c242d988b69cab37349898d449c8f147c28d90d29c8b024c3c54e4399ae319c6564e418a4e3b72716c1131c5938f6268889a9c7714bc2e145a783e6169c16c4e37852a51dc2a693be9c5338a41364e35815a0a52719c44729c938b608780850fb938ae294852d1e8a40c2714c54d0a95389e3ec85be9c4b1a4c34b88c29b330e6403c81498292366270ec7d90b7938663ec869a8c8f1c2430346038a6a180c3234e15922a1df2708c63301b1355600e8d549c1b18849384e099d4a0cbc7154e05a7763f62700c1e703ea04623a9c6db0ea537f64b182449bf30d742a54df59c560bf26f6c6f103ca37b26f9c117022201726f7d2e508b937b69d385030a9537a632c80789bb70d4c487867a9baf0e7416a91a900d2369a6e4c0690495312e0648c4a9b7719541a9841693cf1c1c28a49c993ce27226dbc5d9057e0a8c1ce870b115201e24f3c34713cd36be79f8d371eed36ae1a38b629b4f0d741254da380f20d7432c824a9b4311d44a94a2592a611e48a749d3945e274c1a38a249b3f16346ccc6930a2d365625f8aea9b1f10dc6554d8ba79a4a324e6c209139935fe46585529afb1a5c28b4d7b8c4235de20692709ae74fdca5a4d718c42050232cc6590cae145a6b5c6951acf22e42544d5d8b2e01e26adc08d01b135663478d508cd7197c33580789aaf164428b4d55804a05c26a9c0ad09bd3546332867700f1353600388411929351e0f381f50241350605580fc9a7b1b8c37a86069a63170c34485169a5b1c2c4878d25915219ea514ca29070a28ca691c5591081346e3ec87550b85344e73e8e729a1f3254372841690a7029c429828e9a07001c384889d0d8133d62a9942a866b155419a488d800e1c24446860699d327442de4cd584020fda65ec3b9098d325e11682df00ba20142a54c958c82320638386c09897092c459880500b92fde29287d710792e3e0f281ca971b1b9436d867a9633070c0de805c9553136c8ff84c49387270c5f7892090d303bc1ce80c9032e4fb4247886912c6265a068c0a71552034242bc74918c521562ec87d1008e22d41ce80072c7221540cd8805026e215c1bb86db0c192c0e176802e95df16fcb3285c29553029c1de81bf00da1142528c17100b928d629a89b10b851dc63da84110ee126c62d987090c061ac44d849f5a6fa13aa4f9c5370b8526f62a089bc93ab4fdc11849d1915207c24e2c4310891270e02780d49383013c74049bf84e22e1a4dec51f1cc526ee19794789373015c2a18dd6935b011c0328ccd014e140c4d6828e936f0d7412649b58c6603524d8c35d0a2d26be29a85c2935b001c017824d03360bcc42949ab826600ba4d4c6a10d4e43124d3ca1d1396051c4ec49a58e0e268e42086be9343569c875499f9fe63d7415390ba933b22a44cdc03103e126660f381f5023d128e34a84a2932f04dc0b84223a8da088a4cac6eb0951264e8ba90dc93233fdc841829f21ed26262958e14930f507469d497f85561614a3f497d89a20bf24bdc695095125e61cc85d100f125de91985f7293525d6297945e89e713cc9ff49718712312a4b5c70b26e1068601281a1238612aa4b4d4952935259e03e820506964d34269419f8516067c9b491a891af14dc46b49658a5a4a1a4b1c06d00d201722edc1ed245e460c2ed842e92c3) (ReplayFast.packedGroup 6 0x33406593bb003e57942678155132612a46d241818af603a492385b500ea0224047818103c208444a780070035253e382894f1d565214aa2494fa8020b8c9ca940483031c2c003860d01d216d40c085d70dea1d4c42e88b7129e26c68c9819c83031bd40f981711aaa00ac35540e98af6060473380e8918f15f45ec9493118e26c413748c7a9261c2469e88c697b31c243068bd90c11231ea1188c719ea0eec46549b1845a0b7c38485b30b5a26c46924e678e12111c923860d17b3175400388aa81d315ec22380e9043a060430488c199c636421aec22d05be0874385960d0c121d4cb208d9106ba19ec30f94de81d30604074800d088e15ec460818101d20034a628b2a91831c2c30689b9292623020c0c4470301244638588c6830306045ec82670ea60994a6d93b3023a08b416f870b2c6e0d54733418197b21c2c2bd96370c1a18242ea8c8b12220602730c70b06a60d5cb1b960c97932f045e48bb497b319e45ec4b3188f62cc25ecce6104e22f6274ec38706cd39860498bd89c6f3e3c5de4e199ffe407480d8fe10f1a40222b0c56117eb4df43244bd9801a03a45994bd59b320c025e3c96304912f0e0038eda94f3030c064802e8b47168c7f54385870a2fc22d1c98b2169126e0cc8e1881d31c2c12784470af658dc30685d501d2047448895e481d315ec923849b088e1c2c30685d5001a3984074865507361f642d1824f0ea658dc6458ee90d8612b43c1ced71779168e00388ca8937111c385857b0c1a175c923849b023a4eec94f95e48937003407484472c6e15ec385860d049e322c4178ee906a62f1c5da422f89361312074c4470af61c2c306824f0b4620bc95385d7001a171c3c1824f14f62e9c5e18bd906b22f54104822f01d200c45eb82c917ba4c449b7460b873a1bda2d1c70b043a583498785d90c162fbc96e91910b4638da3c1c4470e16003453c857b2c6e18342eb878294f30d2c1a28a78979b0e1c5e64bf39e3a0fda5e4c38d15b12f1e5e38bfb17e64f6423f4bc7977a5b7c5dc4bad8d1e55d25d4c34b08f505ee5e3817a94b33a74687478394b22eb45fa8bc917da08bc3c1823294b3481c3d2922917522f7c52c8bc49f8f053c0a8802e9e2f059c9de4e1983de1d440cb8e189e173c2c7e3900d04ba3c5a7e3c25f04c63b32785d109200209847854fab97ce2f445e94f8f976a2f0499e8ad8965b294402e8725026e0c42531cb3114c60d1c5964eaf893a13123c1c78325b13a764558653082d26e62e985d5121e154a42ac22d048e203616f835c8fab2ef423d8bb4871f37f439b4385a7b22f82006c57b05321f5422394db071e00341c28d47276613cc384860d0bae38123eac57b070a00342d68709071e045430680070ea6175473088ab11960d0c36187cf895a3ec21c2c57b07091f2683c90bb207a42dc3e490b8870b0e3c00683852c6e36fa1c2c385088e4ecc3a98eaf0bce03fc98795cd06f23ae47f58ef71d3a148401b8f1d053e40f21c2c385071e0454089800d053236fc42a92a6870b02241c78115261e1f3c3ea8e9301120e3c08a96410ea6043c0898047000e00341c280c31db622cc017872507c210340e58db91b6a4b9c2624385853239e41c247d5ab9a4c3c044838f022a1f3c7f58521071e045485d800d0bce40f460b85430ac2203438783e11b7242dc6da898f21710e3e3c5838f0af6111c4c18395000e003475782992cca395c3a993670faa0dda1d0c2ef05ea0d621c7c447074258dc0068299072a16449d3811f04220e3a1d0c3f5088e00341d085b30e120e542c880071d5e0a6496e88b726ce53743eac2f50c3e26e221ec41121710e8600683950b220a642e185190a6e42d47ab85e701fe111c85d96530f6a1f5421e840f0b5642e420883a09dd722e4252499583de2652772d00b1e2a09848994ee3a8322b3a57acae907162bd2770c8b30e490e0e1c18ae895ff0df41c48afe9db7030c0648c888dd31ba45c2436f86de04ec1804ae786fa0e245734e338d3244da644c39b100a00bc02e813b06810676017946303390e3e1c7838907162c7a1c7ccb7071e2c22057c8b9015d31ee012946295474124873908321c21f2486c48f996fa0d2463d477191f22a8c3b88c88922f2da45ca8b75122e2e626c8c70b2c82006c29a867a99cb29c45bc834716bd2d765ba834716b9264e1d989931f563afa64cccd708fe32b25fbc08502a929461df8a5094df32b45e88cd694b308bc96c49b98e163984b20943493270ecc75f8f812b7634e2492c4bd09762b5a483c92519ca335c25b8b1a912b2e1441ecacb101312f45c047d780b6504a3e7c00d1d5e0a64af489112cda18323bac4d92d691dc60b387748e1b176464546d5a146429c856909521561b547f446ab912a00bc206887a8cff3d5485790a3105e592c81d464bacde2dc22d1c8a912f112163e78ef888af3d647f6829d20f50036223800d0c1110fe00388cb0d81105652c8a7514d21aac537441380023f621f7c7090c0a1b9c77542598a4200dc12c429f84b626e212cc26124dd027e01a890680431f5c924400d87be003486e8db907d600347fd844721d6179c07f90d31ba61ed43ea843d0822438c01085ab261d008614c88ef210d00361ef800d0ad63abc7198447053e00841f78e33009e0034053809e804336e42d5844700423fcc2f380ff04b2)) (q (ReplayFast.packedGroup 6 0x1adc71350038e1a1702800cfef131e3fc27ffc77310193f9697c8f1c9fc3432c84d90ed0fe23e6a7efd03f04aa3fb27edc7f11fcd3f5618984610bd93f4e1ca8ada9f9f434413e8ff89f9313e4ab54f99a8660194a1880ef05ad3e3e12085169f13428c13e8fe89f031704aaa859105653c56285961a9daf005c9414eab9e3a08062ab82009d3f18547f3470d87e61c3274cccad19ae334c3e38ab69cef31440b38a929bdb3fb484c96bd21991bc622b90c721a240fc7ac854104aa4c7222bc45704f9034637880d091af001c46b49798e1625e249ec1111279255e1308956813f11c404f48cd800e233210cc20704312ece5738bb2918b0b346f647f180861fc2439d42d1189189e003887284a309446f5419f84064952079c0f3033d0dbe313836e9ccb126427d840b004a13f42314e618122022c7e14e458b6616b40038516901b08b44064493895e124a71ec1972c2908662e79624831708640c54db983364baa44cc5cd113106de1c081b69b3b0a946ce4db1855651fa43cc00710f121c6a6188709b573e448518fe9241242ca3d1c42d1e391c3600d800d122a39dc386445788ae2b54768829d0f451c36006891507ea1c2c30685d700361764a8a870d06862a8e1ca83ac8f9328b46c78cb28e1b0fd400387c90e1a20bc4dc8b4c8f930fd47e843ad97ce28045e98bdf086e11ea00dc00d122a0eb42db85af0036011c15880d3012a36c4033806508121c2c2bd860d0ea61bd49fd88d5264a1f24551892b19da32cc1c08c9c9a730c0c7c38f811a7224fc4a948d5838606f446a4d4b8b6a001c44b88610ab10d7660995e116e1006e00683ad0b6a16bc2bd87531b6e0d74003870b0c1a006c48a85d72a360d0c2db8d4b18aa3ec44c98fb1095a4c944954d4b8ce2003448a8d2b1d1e0e8494283128cff417c83695b71f110d9e62c8c3718aa0d9c575435d87da0fd4b2083ad0b6a001c6a58b6f00360d7430f8f8d105e179c5b88a6b16b60d1c33f4d4b87ea1d4c1d685b50b5e36da697cfe91eaa428c85290a920ee429c04d8e649a1b03f402e4a9f9fda434c1558f589363011c6a58094888f335c6648437146d06867aa90a92146429485886ad214d03a68fc8a9e801b003432a81a11a1a15ec4d884472c6e03a408e94db06823c74ab740e98e1615ec223860d001a19540d08d0d01d247040478d2f0e1a0314089810f1b43001c6444d2f801a195438581a11a1a1834a6c870d068126c62bd924691372a641a58b52887b42dc21e90ba91070cf4a6188048343111c0d09004888b11ac6d0914a83431114006839b01d216bc44d870b03420ac498780c50442032c40285b50cb2343419f8d2506ba187c08b8111112e1b241218866888b00341cd80e90b5e226c38581a1018a088406588050b6a19641a984451105226e38582210bf238f2441c0e903420334006832f068634342da82210b5e16dc00d8505110602242ffd5e50c9511162fd8df31a5e01e20d0c1a11b7211146d541a181d216d400682210b5e19640d085ff16de187c223801a8bff03a42da82210b5e19641cd85f90bfe180426894d9112e153419f41a181d216d400682210b5e19641cd81a11136189c0e441a1801a0d4c19792a706620d0c07485b5044216dc1cd84471306006c08e87530c520bd430f82f70112023c1598d2b287635d47cc89b10b5606844838a2519ae39846564dab87c20472686c00d06aa3a624a7d27509552286a6188a0801b253c2bf894f001a5242057c0af00b933d609d805c96bb2d74536494f8af6253a54fcaab068a2a7a128c2df04a2364a550c34b068a2a82651c00710e92dbe385867a96cb03ac14b48af915e54aa41fcb272a8a33d22b3c83f0acd2ace2d582b291f323e45594ad79b5629d24a7c70b001a111cb1b960d0c1a253c569c82f16992b1e6728770929f001c4dc443f988e343461d400d801a10fc074483f96ca0e341bf8b6e8acf2b5c5638ac8801b03a42b380cd001a0d0c3c5cabb0d5632ca2b3ce450acd0e8e6238a9918de30ec103838107451dc65d08a71172a2de441f8ad28d5733b458d883f19ad0e8e37f83a28acf19e438584470c1a175408e807501d2491c1f69637130619c4006834306b2001c4a78897099e521459386ab0ace32ca355d5031a55159e3b89071158112a667f8ca3070232ea0c0c6c7010f159c263400d830203a400685b72a1d00360c0950f01d21e2c15885b5019a001c0c0857d06ae19c404382711d3e36e46da84470afa09c474f800d27661d4c1bc84cf0952246c5ec8507a89630f42838c34810f03a406580c5010e0454089810f1fae1bd43554e6786da0c4a5eccbd91e29398661e8eaa9363001c10881cd13621312251c621094534f64c98eaa8f1734f43c54e05897632da6d2c209155534f6049818181d2060421fc43f000e22743379062887f03a42db87090c0e412c2e985d5087d02b6056829699eb32445848387196d28968a78a252546254a0c0c44703012f66899900b2b8e448a4c9c2e3097612f458f43cf8dfa1aa41e7418183021c2c1a180e90af658dc92387532c1a264c08e93b32bca0334158837914d22df45ba8ac916ca52ea4c9c00700ea06041a1894f196e2aac5848cad0dfa4e524a7c0e910ba0d620c0c3590e160d0c07480ff0af6398492387530c1a16bc2eb8671030204749d98e05243a) (q (ReplayFast.packedGroup 6 0xd04322875510f102ee1fe80ff0ca6428c7f48f55214e3e443bb809d01764282329c3fd07c254e405e869d053a1c34338898f0823194c6608fb0817b0ff4a6c829d017a0d0c2088d75026657bc0744411817a0a7438683e1082102f61fe80ff053a02f41ac876b0092536438d829d0cca266438680891aea055c0998743068203bc7ef476b87fa03fc05e86710ed6267c7f1476b87fa266414e80ff017a19dc33883e12a7253641ac86650e1a400c32990710bda140423083411f020aca329cc5b18c210d463143fd853a1c3476b83e10fa60ff434e87071d32194c35e86390d624b943b58ccb0a1a073c52f88651629194e1a1898f0aa62e3433d84290a2a194c1e5927f1dd13a6674c867121463fa4744827c9d330a743e9869d131e33ce3868e6a931f432c87686371f350ff6386829d07c21f4c1fe84118b820a64208855dac465552208c3430aa63f8c2148b5c87fb0a743e983e11dae3a6485190a9215e3d5485390a51a5e02f45b58777078202742a084110f661ed438787bf0e26263c1fe855d2076122421d8f7f08be10a445a8cf29d330a743e98ed70e1a01d433b867106b23a7c74c4fe3a1963fcc87692091f353a662dd84fd24e217b44878e98817b428c7f48f55214e2dac04e8dd30f7a1ccc74480bc9fbf34749954fcf93ce0d627c7d42505653e060328f7f1ea314546d34f37800e07c2776cf7d204656dc807486d8e8e21b2520c43b14813b464e78abd08762aea74fc39b0caa1f62735cc57143610ec62a4b5b96b623ba733c5b91a49398e41e8ac6964b01145924e318d32354270ac7071a4937b638386c29bd30e6c6f44aa586960d145524ccf9152105a63bd15116011fce3f98078982f59ec9fb4bf98b6219645e54bdba27e11a48a24bcb80621d5256bcad711f12e461428f8e930729f47768b328ed34be492f9178869f1954438429d87c20fcc1f683f50ed20a741a7479da19643b423690e4869f0d3c4c18f4f17221e745b58f59007a3fb25b5c04520711e765b583c10f7a1ed43b387130f3a15742a08fee96cf2d9c5b8838117112e464c18b0b0bd23fec869941515a924fe85890a9215e24fc8504b6b9fda431c12f929496d3560c5aed6112a460d2c1184b5ba7ee16aa59cc5991cce0a52592c03d00823cda540ca3b199e10e46754a63832e02b249fc5e916091da614e82bd0ed11ffe87d8fa31ff624fc826476987da0fd41f9835306860a7438680751092260c5858a630bd22f2c5fc8b3917b62a04b3a87690ffd1d165f4874517cd2c2e4d09042960350dcacc8d3a95df1bb4373862b10fd2ab68628f9308f242d2550d1d900bd29ae1498ed494c73fec13e90d293db23bc76a49839c623f3a48ac38116d50cd619a8b751e522e5242ec4330b5119a65ae8aa118ee0d2455645a996862dc45c38a6b04322d6a19acb6916ea0e045cc429d866a0a721afc65d0cd21f64aaa429d8b520f841f983f506be154cac183ed053a0a64386904310ba20bc118485d8b52023c1f9835f053a087442e9596842f147c30b8216916b428c7c8846f215516a62d483358c821c3419a85912aa916a64c1861107ea0d7c2a98ed7122a0fb414e82990b5227b40249285116a3a3c69549ed862218a42f649839dae0fcc1f683f5053a0d7c14c870d24e2260a074c0e91fc5260e8219035121e20bc8b685ec929b45e4224490f99ae28dc21d8cd88bd740bc74c435f8e1a243c1af4457a16a43147c98e6b212d0d7e1fa8457011e0d4c1a1829d07da0fcc1f086650cee44344cc89830fb20d7c10f885d129a55040a183032a060a6480290431f9e1c3403a85eb28620a5c1ad959924e637b4afe864b20922e422f5c28127ee327cb0895230bd605f24a6c3431faa32640d68b1486bf03fc7cc835e921f19047c0445787e60fd422b485f8566164418c45a990be3ce47fe85a91fd9217e13e8f59129a435222bc353053a0a64386890f0d3a190438383ed10be410c22b903490bf3b5c8b6885f04d1243e3868d1d121d24de5808b2507022c2a487ced7000e0d4c14e82990e1a49fc19a8591121e0fb48029043068616ec81a84fd1da2115c938827d1ffa3fd4352846d1931237619586f1087624da378ca2f08fe293a318c1e7038d0cd6159829d87e60fd438690030c8236ec383829d2b1e2e3413483ed07c220bc7318a63133e40d4ac18230853b400c6dd8335053a266401886311ab258f2318d0031b760cd414e80ff07da0d7a14ed0030c8236ec19a869d0e1a0a7470a93d107da115c1e5899f2085115e8868ed1182e27b479c8ffd2ca618dc3dc8f79103a0c0c74f8630853b400c3208dbb066a1a741f683e1221a0a743788f391fba3fb401f96530c6e1ef47bc8733250a0e540d29452866b1c1ca198065066a49fca1887d909f22bba1afc8dd08ae3d647f6907b1fbe0d7a22bc77708ae3ce47ee803f2ca61ef4399839505c13b467ef90d097230f043d9870f13da40047e549ed9da209f214ecffd21123d9c86a829d04f923767b18ff91ea23f3a1e5c9ed172227b446e83caa0a321fc217504f90d60b62824c27d2071410e7f9827d219541067b18ff9054e430281cc03f1e7140de7f58ad521693b461538ed0a06b2e1c4f5843b170940ce58e8b13086a2c6a818cbef262a00c42dd501ba7ce21da6f6cf591fda00f46f650059fd609f485a4e278a6a) (ReplayFast.packedGroup 6 0x85c19541b7993a06dc676491d97ae319c5f849058e1e017a46ac27d10f340742369022907b14bc2b78ce88fff10d4b4e47d38b9e1734571476b948a07c23a1cc4115d60e3462c4217886a29020cdccf310b104f650d8c41152631549278b4c8227126c0e3410d85d655ea04ac6b70d6237a2047c5e32a7d0226a1b842c80cf316c857401b87ea006a031c8b9095501861a196e30cd1006e1f6801b00c204f4569401b80c2023c00d810f0226022409e8359073619540318bc312b1018e03083590caa006c047810f0226022409e804700c603146d0406380c20d6432a839b0686006c047810f0226022408a800d027a011c1f08671000e1d0c64480a5014e02a4319842b0662018c34e931b131e2edc4d68ae72a45018e2e090871c6d0186047801b021e044c0238061019a018c0cd801b011e018406280470112018c1a780cd0532043c0898115027a02cc1f08d43105e019c32082cb099e2b1c41e90ad20ba19a2033c00d0aa636ac5b48fe280c7006c0478061018a0a6408781130112018c184800710ce04340428e071bee385caff8d9280c7006c0478061011219c408781130166350c003806310cd0186047801b021e044c0238061012a019c0cdc1552b2a55040428e0705be37dc7078de7042e37aa033c09500c2006c04483e1011e043c0898115001a011c3b586430c7602cc6a180d91f66019c05280a7015241440cd476b811e02cc6a1810f022604540068047000e154c188958319e600bc45f80a5014e066c528409586a6018400d808f0226011c0598d4300cf03646aa8e1080c3023c023801b0112030c033810f02260454006813d0166350c030882f069e0f8404a86430c7619042e087ff11a22e1c82891df0462467c854409586222cb411088b280cf053c7e14061811e006c089810f018602240598d430ce20184031ccf3062501860238fc2803726c41f9801b011e011c04a806100ce3b5c0318155120a1bd421785eb8342380a031c13d011e011c04a80630bd65b8c4d883f307da51c400d8ed70ed6365c3e980e911691f4e334890f21511dae0478047012a018403385531baa10bc46a81a120e219a485445eb93620fcc1f6813d0bd6023c023809528e219940478047012a018c1ac834108c20e6c338801b0532235422288571fc517ae4d883f307da023c0238095027a51c400d8299011e19c40598d43062623542308d391899115e9fd830085c311d47fb426996ea1dac23d8b94827b023c0238065012a043c089821d027a0a6443383ed07c209a436487d284d3023c0238065012a044c0879433043a219c6798085019a045403a867104d20c4c1ac426986861034042800d066620442638327088a17aa09ec08f008e019404a810f02260454006943300ea0fb41f0813d04d250c493f93f710f214146bb80e9116a17aa134c13d011e011c0328095021e044c08a800d286608743a186c9005e02940538633066e195413487070cf60b8484389831f1109a62e0908706e6260c49f419b9b760c5426785c1059612944838d2e827b023c0238065012a043c08994330ce219dc09e835928623e641348879014e2ce209ec21d06a60cbc199891d0c660174017819b027a17b4839845699f3295c680843719f121e60878113073a114443c4d2fa1ce26447654d2780864b3a67ac02f19e704dc67a4cd1801a1702645ce270b81316e2f490b0920b011c0dc81bf120931364878fe296bb3e4c85a90c50fe2425a4d8c9b1011d289669b8ff292a702140ac491d843a0ccc48e4445944a254c23b844495431ac4406872087fb2d241fe8b52950334ac1b582b28b7b14d43ec86b10b792916120873693db2d2c23d8b5293433e542338f9c9333360c285962a90f33e6474647f3976a29dc1a58b2a8f3b0e345e8470d95260d2c620408f87e6023a208c59308150b8629a85c1290e1ac47a8408f87da023a043c087099d02ee383867a811f0fd404790cb011e3d748748ff31ba61ef43b38a452175023e1f683f5082202ec04782e129b20f849fb95832c0203a2170c4110176023c1f0840f27ee560c645879c817702ec3868b5c8177104407f808f0176428c3bb8b6b07821ef439985ab1eaa41dcb6682e08fa703a47c4479da1463fa4852903b1542374a2c9c5931ab91e064f28b5508762d4a0d0c1a11501126624c90708ed72e545cb843b13dd191614c89ec8b2f546c3f9408f87da023a14ecc6108fe310a047c0bb053a0d641cd85970822536438d808f01121dac338839b0b2e536438d83430c89165e2c985971aa11dae0ab964d0e8519161cd964d0e861914329d071189d191625684c71932126624c85ec88230a7467943fd96ae3a7456241a1a45a28f421b8cd082fb313462b843518a9047e2308cbc817b1e0429093e281770fd405e834301761c341f683e101d2047c5ae90e91eba432c86b8e47007e0f043da8713288a097c7f9411f885610a49fb81f32c0102f605d829d0e1a0fb41f081a10ce202f414e870d00ea050c3e98d752a7204d42f5879d2a4658440be87050e0633aa05ec0bd1cd654e420840bd93423f8a05dc3ed07fa2664a6c80bd01760d0c08f8553171a279c074411f868614d431c86b1000e2094074886b2c0102ee05e83fd01760f84a6c8999053a02246ba8157004a04cc10893ed023e03bc3228d271a5d1916108866506b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x50bc80f5065aa4a4192833ccb518262b9c6595065aa3a10fc23d86cf0b9e3002830cb8516da2e1a82fc6dd25e13ebe8988faf08de446a728ce51292d31ee22e927118f64b92774c80d1191292e5258ee887870f0c29493f49dcf07040dd805c91bb09a446e8ee69d5f19941ee84490bc645e46a887551d5d256e00a895a9f0f3e1c4138ebf2b92177282cc80d0bc9415e35a86252cd5386621d9124964b3ffc70c942f16492fe61cd85b917f14126aed8a70a0773474a2f8be49d2314aca32822a9d0f37dc748846d1d0d3016464887f0ab12e7e50e8c43180a318c1058b9ea0733c5493a4d2388f62c22618c0070b7221043614219988e30c46038a99043231b2661c0070b72348a63cccb3095e32c2558ccc31562449463c502b900a0d02691c6c30dce348a813cded204b1a34b3f501b89b214ac29091529fff40244c59118870f0e1c7efc2e320013f0e7ff82489ea33f0c7a88fdea027098478c5011900e3f0c1308fc09d5b007c75650038c4249d2800cee5201650bc88d4fc5a23e3f123c6d1032126451c3c6913c89832b2c2608b889fbf404480c4fc5a29211a48a94fc3a05640948094fc1a2e24534236916a9e575b5c89a4f1fa01609f488d4f199e563c642348f1e98a7314c2578c549dc73b8c5ca4fbf99b632b41c08c9a964732ec591838d19fd3ed65478a9d07022a42520ca41188d24565d0891516f13e76a4a949b1f393ece62a84bd15d53e761ba83730c4a48c27c2d6291f5d2e7e2e7844a96bf45848b3846d228129c65af8a71173e2de40b284fe9f0306642524cfd9f02335a643c47b1959259e65d8cfd190e293c560816512cd085e1cf811b1f0a10cc9fb82169f33004caab4f859f8a11eca7e4f8199b232b434f8a3697b72e5423d8b7491ab12a446a8bda9eff0c0c4b484449eef526ca4a92329eaf1e045aa8b5313ca2cf42e796a29ea311cc23390269ddb153c4644b25a122440489d878d227d02be1ce8449015e45e24b4c96928c102be2c78421015d19fe776867f164a09f4ade91429e5f2dc45c28b4316fe4d94792d31125b120c66598831163523ce0df89b49097070c0de884a8b4b23cc2d24e6d96922b141bf8b4a9aff35fc5a54e49969623b45a94d7f97a22d4a413c82725423f042368fb492a3001c4dc8fd08ddf16641b689510ddd33360038f4897cb1a542554be397a611ec5f34bc5978a2f8c5e787e717c9332e5c296671701316e01a8e4895ff2bfc7df8b0898a3007426f4b9d834656641768e328d9b28ec05c8b1a87c7264c5ce8cec85130f8c14486cc8d83210436049919eae42ec0818ef69297380c000491b897a11fa44dc0ab12951b361f18c5a8acb24ac66b45618a3a027a258cc2d186e314462986cd18b110562bd870b000e3c947c686550cf6187c25884151b220f746a544158af63c9425882991f1a1c2c32a867b0c3e5b8c0f9839b03c60b2c13a800d0bce18243038f770ba6175c6bf82ff0fae0af42b080b31706559c73685651136133c48d8415199605d478144b19f1a1c2c32a867b0c3e5b8c0f991b103c609d400384b11d3e14d44308517012a345a258c70b0caa19ec30f839b059600343038f770ba6175c6bf82ff0fae39dc5958849199a1594b6784c5113612c44c84f258af609d407490af21463bd481d8fcd15193ba6210805c9aff001c2e985d51afd39de73b8b2a990b32dc6428347157d24c64988cb29daf32dc23d8cec8d531bf435496e0966f56642624b3196622cda4bccacb017227aa342c70b000e25e434249c9939227a274ed0c521861a8485f4db39dfe3fcc874896121951dde56a8f388ac3428c81d90af1fd21ddc2a1856098ef02c463b427f84fe36ca74cc1c52671236e46d805e96ef558450c4a29a8b63e1449a49f193fe11ec50248f3a3960f02258c8f3096228a479244b1896227c49058b769cef39dc5ab4a29886e27da1beca2907160df273fcbe717be10dc500483b932e20ea1beca3306fa28aa5c5ceb91cfd2cd659a8b9916ea2e544f7920b171539de1c58b4a9c6f2dd423f8b9490132b3c5ba8b951012319a70fcb81170a2dc4b138aca84ff09fc4094b83819e031c45044b3970a2dc45658b830966319a708c2130c66034a6d0cf8d0689360e58a8cad06fe326a6aec5d920350a261448516968f0c3470f831495af053c0fc4345868a2d1a552ca01166601f453e48f991f22a9456b4d2f962a02e451b4cf98a82255a5e3c80d178d33de0e280d699d333cc17e4cbf9d6e3dcc1308f3a994b10bc07c932899433fcc77f825d2151327679790a899274c345e94c898cb20cfa16dc5e301f60b6a62dd3770a2d313669b8ec898573c1c76482ab1d692fc64b18a7897af47a465a4bc399e60c025b4c08528d52cb66c58f1c8f471e8c9464a8d8a86348244dc89b16f10d165968a91068a2a32596c34b069230aa445d329003e222a573c5cf0d9d2b8e07793a695a704ec1bc42ff99e60bfa528d1df170d292643f8428948330ec1c08c6e876b0ed462149598caa21ac3b54937994232dc1bf8b1e870f256449b8cbf070e324a4d8d2b30d850a2e003828b005e20146dc49ad9b0a2dc423d8b84931f566422f413d9cee04f2355c6ab1575256649b838d06fe32922eec5dd2ba924fe3ec83188953450413e901e886b33e4195c32b14aa10e467b432b886a10ec52442178952) (ReplayFast.packedGroup 6 0x10b40d0839d043e263c18988a50cca1d5444a84a8931f0c0c7f145df815e2ac4338844908660f7459285c722f202bc2cf94e1095a2a042ef95e520c1177e2ef86ed20ee0924197801d003e263ca964a81815e10cc22483dd164a177c2e386ed22f20ac42cf834304e20d54a88801d003e54b44c78a81058207ec675498f8b72087c4c79090964b45e405782b1086207d40558d591a552ac669f8e97120750dc355c68d1aa117ce1a1831302860d4c5588a708abb3b9c7cc4257829e054443b419b98ae286c620869f18a9063611682df043e0b3411b828319e90436a1b8cb8815f0acc0868257019a02bc13895e50686192a057c10d0566095c06680cb015e15744818d1d07ba044408b8d33045a0b7c78a8d1d06864c5446686e706263c3c0cd806d031a133c7bf83b387660b8c788455d821a0acc12b80cd019602bc14c834306120c0c26795410aba4ecc1fb837309964be41c388d52a4620fc69e86aa8abb0acc12b80cd019608b416f8111022e2fda12bc2990be6157412b95e504e240d460042578aba0acc2f995e504e20434057829907ba1124207853f0ce2001c189825715ae2e0212bc2e706620ba42b382571643031c067802e8abb0acc2f995e504e204340578b2107ee0c0c184804d000e0d0c78a903524ea15740638c3f2cbe06fc0dc8335005e3a1c0004b21abca09c42cf84331d1a252e1a985a88be7043405785f312070fdc2ab8cd5099517ce68e844925f234ca1eac7b10ab9043633882b3015e17cc13895e51206252c59083f701fe0a64189810d12d23e1c5c0410d800e043417488c907aa219a590c0b31a8600c4066800705320f742218111022e2c8418992192af61af43588c7b112a3a9c3ac4b2199e6219ca948b20929702bc48180310566033406585f32bca09c414c8309060655044a583dd1a8e4ecc880815d28e60754118889516be2c924a5c0cd019655041818309006216e400386650e6e4242481c2b30be6579413880af000e02cc14c903516ea031c067890307ee252c6a18fe30d621adc31e8eec929706fc0a781b9129600ba481d5e504e20d0c1ee8449180a240c134867115ad30162dc800706120c0c0e294e120be1cdc8139090980319c47f14b758be609c4af290350686387a56bc31312d217b2481c5b10b72001c0868659180917ce2dc80af0566001c11682df15ae17cc018903109960fdc088811712060c4c7878cf316434acc6a84903819a08b416f8b688be70acc00380af15ae17cc06380cf0f620c4c48183f70aae01c446482f1005d240e9cb800715ae112497c890295af1ac435b863d1dd1240e3d883131e1e51846cd947306ae41da3d8c22d05be2b5a2f9c0af0566001c14c94711a3e15742f983f70aae132c46492f90c7a33c22f9c44925f219c41898f0f049a544428283011206498ca3981ed1971157668f946a8997422478e40af8566001c26580cf015e09c410095e5018e0d643388665100a3ddc1a0420186b2199476640af8566132c06680cf018e069414c8b211a3a157405785f307ee08044dd8e6b1fc117ce2cf8d1d1e2a15741a1843307ba112420792f91c1208b40038c3f173e14fc25681c3037a290464b839f08f61ec406e85f3180102be11682df019a033c063800703f206fc098812f003e33f411682df07ba02bc5ba854a96430acc2658b211bf20fdc10091111e3937e6066843308924be4338822d05be033479981c3037a1ad435d8bc706aa37e2799c59f06862e7e8388b9e96430acc26580cd045a0b7c0fc81351b362c8267ec3f704023c74a3c90951a192c861a18cfd18a63ec2265c2b3164215747d78507292a132c7ce804d1e66054c09883729f5f0a64590855d02ae133c8008fde9c5f3cccab3812f026237ca590d103164209c433895e502ae38bc7bbcf770bda2e02717d2191cd92c8688182b31f5e2c8419786711c5e525434784c71bd92c867d7859f06864864590911107ee10cc8324b21a0ca3c745904fafa5f2080422480c501963ebc98a5115888a313a746d2f91d1a1122888c35528f144263389044a0033ecc7c24faf8b72001c4358faf046e19c43444faf8b72001c43583590ce208fc34447599f5e400229fcfeb21823bdc85b853f0eb1440e14c8feb21823bdc85a82610eb544063328bca956311ec5b68ab0988b11b485e4929952224a46224c87a0e2321a85cc42b085203e4af4420184020fda4bdd275293a14144bd50a7a8f20fda84ac271045a0b7c1fb83d114993ca63ad90c69a1b258c1998d0c96233ca425e84bb1621046e03e811a8d131a24a70819d098d3e761da85071f3a1112849c1cf0a1a41c41da8b5ca08b43147c9863721692a3686590e91dfe2a34822509191922104315508986a251e2840ce95205541f68608ef7216a2a3481e4cfb9fe61d6c8654cf1889206847f14cb9a7be11225cbcf11200d2e561268b7586aa0922567c1ed03ca071a526c27106aa152a448ccf1149a32e44488cfa93df2e645ca8b9713de2dd4a808acea01b3fcc87482611dfd401e7fb875b219d3c467fb90f504c23c0a766c95b02b22014099834091f723ec80690071a423b3247dc75b223a23ec7885079a25a3c4c80495c7224141de78e82450e9601a42185067aac628b2675d06708f6112c6755059a0b201e2472c0f511c90d9e2838366a0eb173c5a05069a282)) (q (ReplayFast.packedGroup 6 0x55cc2dd8d1d1e2a2c942c887d906020b7c6e68d191bfe35bc6c98de7075e02840d748bd8cee19e4568835306ae001c057831305664acc1f288bd2bca0f6c81a90e91fe63bfc4b6895699d70a041594cd58e7245e483b4cc3aa3a1c9c21f4c87885a3c7485c4c6387ca02ba62fc0352b3530fe1f68270936f3df480e8471204522f611682df136e203445e82cf0c4514fe29f90f492f752740cc897a84af3c740388256980b0b341224c01a046456c7938bf5ab8e45a25cfcf21203a455cae39162938b08dc43b453f9e063fdcae390d887b30f644e2443d887a14fa5cbd4c1015d2e3e135801a96eb001c78a945f1492068226cd01b09b2406428e901496db446c69b900a895712ac89b813515012c961cc8d9f1aa12c460248d75288604cc3154ad186ae006a558c8e5085d2a067358fe2943b11bc7fa498f9f36439423790ca92cf0e6417c48b991722f92143c28705da39824aed2531e35256630a94650449066e39b8f36815f0d0c057801b06ae024c0cd494d8dc2071a45fc8e5117e10aa4a5c2df1bee383c6c98e1717ea2572049c0930035251e5688ee2835f049c0d741f7a1da432c0fb90e48f8f0bd48404749988628746308c6318be1d245a78a9700fa1f1a2edc42f0bb62e3a057c679015d24e632c82f525f924beb2d8d3a9253152c13846d38da61c9a492caf113b210ec579476d924a3b8a344cfb3189d1a1e73e854a8bff24e427045f382a23b82265c39b06b102b60e692610159095e15882cf04ad12a67a8875b0773433486a8469219d086697c943722f1047e82e846b20dd03e601c80431d7502be05782b101f239f470085910772047c10c95af1cb216ec26280ab01e254847188d2a843302bc158811f099e0ee410c85910686555468e85ff0492091c7cc832f1e1e424a08fc3b9043202bc15880f9023a10cc73e8e010b3e0d0c08f95af042212b435a86bb178e57946a885c70cfe2e1208fc3b9043202bc15880f9023a10cc7588e7d1c02167c22183dd0b5612a41ac81570cee19c433284cb0682047c66144cb8d3a0d0c7458d510d1e419488444a9815e03e4158811d088616ac10c84331cfa38041a19101260e241c78884b2877302bc14080f92da20864158811d086639f4700859105320d0c22183dd0b56132c26785bb2aaa19dc35595e5059e12a46a888fb07721db2265c0af056203e408e83dd08860a0cb6882191d62380410f85b90ce21994265835902ae25643b58053059e54dc34444cb81f202bc158811d088616ac1ee82812da2086473e8e0105324404983890717b23c44753421986aa0d5c10c80af04e20ac407c811d1cfa38042c884431a3a55547458677095229341268211003e48942678e0d222912a614c96d10502133c0ab850720020e1a10cc5b9015e09c415880f9023a10cc73e8e010b22087c2cf834308863a2c254835706aa22a433887552b5e08640ab8c8689530ac42dc82711c02164410f823913a108062c8821f0b72274207cc0af04f20a6425480f9040217cc494843304f2167c1a184cb2bca252c3434929886619c42cf834304e20d5c1aa95110026007400f8f15125e05647529599098a2e7a33fc47b16da2dea265c6e72bd21d2c00e832f125e56641bb84c5032e241c5cb4201815e03e416795e504e2178c1e582d105021bd4254821f05320d0c26583f71fb20cd4009801f00de19c478a92710cfe08042f6467f86a60c04189867f11a9132e75080f9899603e405782790be70fdc1a185f3107f444413845f39e3a57945a18b8713d64fac5b844cb81f202bc26583430b5617cc60b8353033517ce1a183570335132e07c842d07ee12a468e928d246e0b6210bd28d04e103e605780f91a7e50dc10b8e311a75085e05780f9083a12a42c895551a3a02c4a2f8d3f05620a6414091510996392c8df8449081e10cc1a182171d5e17ca10bc4490842103c21983430626050c33f8353207214fc41f8b81042e259a41fcf51107e3c444818473128d20fe8248a7108f63812265c0af01f202c48a88235046e0a0420e8449081e12a42c895551e2a34fc21982b105320d0c75784cb05f617ce29f90931482050c1cf847b1251132e14c834304ae20fc29f425784ae073a07cc4a9015e132c2f980f92bca0ac41a18cb903ca02ac695894d099e13149639039269125368c0864a81f3132c2f984a901f1240e7f690d104c23be207ccd1d089232e407c824891f7118480183128d570cd42b3877116222f62343cb55169627949f58b3c8cff3b9c26744cb84e212a42f98355099517ce1ee894c8bbf09f486a44cb9a3a112465c80f9049912a605785910562087c2dc85df07ee12a426586870c2217cc33f84250b5519fe1fb83430d56087c14c82cf085a06843388fd90026080433f45f384e20b3c88844cb815e132c69f89028997177c1fb8343099617cc355cf1d2bca2dc45c2903508f517ce057821f0bbe12a426585b90b220ac414c839d085a0a0494f95e505b219944e887550a7a460473688fa89970fdc2dc827128f6224c6a844a98bbe0fdc05784a91a7e50dc2d584250d5512a62ef83f70b7202bc2c882b1043e0a642cf84a90b8e1a1c308863d29c212b426582712bca40d433f83030be5132e16784ca8953177c1fb829906ae12a426595e5206a410a254c0af0bbe0d5c1fb8299085a4a34af2867105b2) (q (ReplayFast.packedGroup 6 0x8c04b801b021a0fdc00d87d70532018425489ee80c3006c3eb80610f6240d4546406180361f5c14c82b3230a095c7c484a900c10436245830d08c204cc1f880070162008c04b801b0fae154c5c683dd07ca0a6429f810d13de398c3b681830caa542c593410d800e05446b1810d28e606c67028448821b0acc8c0810c812f0a64003824f0b024ae42a9889104de2b645cb830d0116024409984612b2a26ac0fc8ab1012e068446a81b0891712ac2458023000e02c4289801b053219cc9dd83db07d6073c4928689187519ce7f1907110ad144e00d83e507e21f5c8388b4e8957122c00380b111220a645cb8a808933198433983df0a5e24fc5ba8e02891704f4a6088910b02154c5c68023000e02c44ad81570b3e3c5493a8d632bfa358c003827715b2022c0488429116626ac0d0848b06ee290447f8b5f18710da640383b91a42172a011c0070162008a187cc3918c104e61668d40816316d42d7857b11522dba011c299098a4eac01180b10272001c297903b1a3a1a5478a85490b0244dc1f8866107be1bdc2308017004a220c5ba8e39061e0d1209cc299004602c426793ab098a347478a8b8d226e4b9c00b801f08c204e495b830f2bde12ac2cf844907ba0fcc8bc824d132a57947ab40b1898a572c4ba83151cd63f8c1f988910fae12645a74023899e4eac2628d1d1e2a001c01180b10a5e144a058cb8d24ea4b9a011c4cf038253040e293ab1e2a167c003858f12ea375415985ab01620da442f801b0fae0fdc81a842707a6017401185f302a20d3a42fc2b3016216ac42f8ad9026610769fb8b0086d3133c0e282b3016216ac2a98dd503820a640038433083a0fcc4488a4b08421f5c0978023061a05444d5880500da21cc1b48ef5214a3fa4ae390ae86d329cc67289c9041a2b9c59f8a65068e2d02011c12f0fae154c6ea84c5093a133c0ac801302e2145437c802307f64dac7ab4023838a0acc580802306d12a465c68a1f1bd92a3e50c8e110dd121f61e8905089c30fdc78e841486d312b40a18ee702be21f41b484e10ff21d1c54792911e162d2a547c20d01062a3c548807d02f12a3e9278a8e81072d245ab83811695002e394800b0105319629095590ac530ee8ac8f23203e571c8b24a199ea2201c7e095c7227245748af4369943228841b48a16943f16c435d8e6690fb287c54c820518de311c61d8a4110f930e66328c3906d2310a63cc77f18f113ce279891e80070a6c001434f86a60d3a6edc007209d30160348c049b5f163482b4d578dfe4c0a488ce551db923160f688c48a13142448842d18b2a0b424d5c2211355312e10f8d56890f05ac24344138dea104a4a7c211189505a638081688a271a544a7419d8a2606726c8c2111db528d610e8a3490d3030c4344c979b22182263cc6551bb5311610e8c9692271a6448948eb815223aa0d1c1a31c65296672b86089493001c52c480398f232b22e5cfc521e917262e485cb10050bc6524842b05e22392153c2a71fd925ee4bd84fd24e92fb66cf93fa8fe3433c7cf87f121392c0e8628c452169281e853827094070c4c0298b0290f30f4c5584775940e280c502843917d918561fb87392bc9088e30a87751c6241020d8cdaf1ffe41a40d8822310f1392e7ba910b0542423a43cd00f10f2408a718c26129023ad2111c03d04452f067f98ad521951dd630a8ad5054f42d41538f588c2b3fac7f68ffd1fee3f9c35284730c2a1dd256cc3e11c3d2b4e7a88ad5077112fe5e08ad9097e2ef217dc2fd15a60bea492c1cf0a1a24924d3cc9d134e2ddc7d34e1f87be09da0fbc1f71fe52bfe57f8e529c233d4480890131f8929fe2c894dd26cd086610c95990ed129ee53d847b14fd382673480d7272e0c0216dc6ef00f1022604482da8f431e8485d4e0591ca32e26fcc8270bba098475f4c3581ae2ec25d9c13f0bd904ee17e82fb0276498a1c1cbb3186a0e0c5da4d75acb623ba168c2d1274d314e6298c4e96bb4fb40d28b5d20e641c42f684c308c52ec61ca8bb694ef29dc5de9125176121e679f901d10f200fc76246578a0a195ca6f4d47a7ce08fc37688a085a70b4c85d41f9845a0b7c0fc485f9cc2217a54ec22d2d112a3e54e8381151d34fe62c8c41070230da69ec299208533f626082e299eb498c1804cf180361f5a661cd9f06f12e5e1f583ed04ed201e78c880695a30a647c44997a8e2265c708485f90be09da4cac85b04ed03ce18080f3049922461f9940c891744ac8979127225211a4245889090db1c0c1d3888f0f52077443644a38a0a2654251496da7f6539a49cc46521c923761f595e4917b0d542c083ed04e20f1c40693dc90b702bc29b81af0b7616441b5d3bb056506be05793bb035e2e5c0e780af0e0e1b0c1f2868d29c20acca1b890707b6439c21481a0835f02bc9dd80af0a6e3e3c05793bb056602bc29b80070b6222a463181af172e167ca2694670eaa0fac1b5443d859e4ca21b5c2b3078e004c45e8017002a001c256834307b60d6421e836b159e130c215845f03423a2c8728f9b21da11c446e436b800e10f425684c72a4a0daa21ec5ab10b621fc14b95e912710dae0038299087a25b414b95e9127256641b58e3292db171c2f182810342330a45ec581075f0d5413882cf2a2106be5688353172e001c0578537053219dc33283c70026005c02788bd2b96) (ReplayFast.packedGroup 6 0x18b42cf8007082a08b416f8113060e1f5c38588a90c7626e44128d2d192e49d433e85570866110410981af02a2053c3d8849b03f63e048c0869b266a04f20fdc22d05be12b40e08aa912c621dc0fd8b791742245426a936283f70dbc26a9672835f006c14c84cf035e5664493853e8227006c1878415045a0b7c2d780230a6a18b42cf80070e1622a431d89b9104a34b464b867d0aae10cc220825109360c2c3eb821308c20bc408981cb1f0207ec34d82e711f219a467284bb05ed044e185849b082a08b416f859f095a2aa408980c70386033c4b188711392339410682f68227167c029811303f60bdc1748d5d06de2de45d0891526c50dbe35484e317263c945a242f1861611842d7821300361f5c14c836f1f0222d4178436f861611842568aa9116a245a17bc8f9079e3392128c67d045a006c31682990b3e549418587d708c20bdc12882e711f2398c1e78ac684a3133c2b38251070d0bdea9284cf03061aac3b882e705ed05060458141039d0c3e338802282835a4445980c70282398217bc4e30d521fe45cd91bb16c5094626087588427487455941af899e33f42b390be8307264c3c5413d882a1f5c270822d08823cba08dc8052a9e0bdc44b823d1a9502c63a190a0812f1f3c0e74061a1de11b487c402380c2008c2db81ae80c30a640038061016216d42d7857b0e16006c04b93bb29820f1c1f283db0566004c00a88b70ea618342828db70bae57a4a9695e5122636142628c3b039e251a04bc061016216bc2da80070e1615ec00d88a9004604f404b811b116e1d4c30683f71b6e175c7ec8f1d002601bc0c1835300360d0c189861508c20e8469c8d850669060e00d8343000e0d643e383412bca11846c284450669046e04b813d00c202c42d785b5000e1c2c2bd88a9004617ec22083dd02360d4c0c1419d8fe243e20c1c01b05320c4c2308445030602cc6da8d4300f20dbc25282f08307111400d8343039e0eca08dc01b04a1043617190be812f018405885af0b6a001c385857b00364eac2678097021a22dc3a9860d033a52146db85d71fb2070c0c1410d8046025c05885af0b6a001c385857b27561314256813d00c2006c4548343053210cc2fd8441155204340598db51a8623ec5f2853d04260cd4378890313163b2408d8fea821b1c2c00385b50b5e22a455484cf275612b41a18299038e04340f3889700f214f46d7801b1932084e4138df918ca177204bc0b10b5e16d4003870b0af6133c9d584c500c2006c04b88b70ea618340ce85051b6e175c7ec81c31226060e00e8d2a812f02c42d785b5000e1c2c030802306b212b409e88a90686167c2fd8aa91bd219f404b413d80c202c42d785b5000e1c2c2bd801b1152008c0c1813d0606084c45b87530c1a18ac2eb8fd9003a3e64204897a842704f40c1802300c202c42d785b5000e1c2c2bd801b11520d0c14c84330bf611041ee821307aa590c6da95e50ab2352c99c8d99094625ec547833484270d4c00d83430532001c15985ab061e084ca818d0b11f601e41ba8371164a33ac1c743758d5638441c3430f800e25ec7c08a8f05e3159429f413d80c204f212bc1b7061d060e0118061016216d4003857b00360a6426784c5275607140e082b3033a17ec1ee818306a6095c37586950e6e30144b1872484af006c6a884ef1295060e1ac895b03050676385857b0c1a0fdc2eb8412830716d42d788a90e1615ec2fd83dd1bd22aa434a8a451a5502c642d802280c3008c2c0885b0b6a1c2c03083e5294e1d4c45e406180c2008c42d85b5000e1604385865111fa0d5c1aa80b101660ac46da8d4303063f5c45b94a70ea61754503808b012206746b58257000e2fb44cb837484af12c4627419d898a133c063819c830702cc6a1885b0b6a0d0c00385fb07ba0fcc0c182518532080629f81b798aa313c25d8c58830701e433e859f095a13145548daf0d2a14f41d18c39104e17744ab8ebe821b13149d584cf0d22071c0f38d5081630184011885b0b5e16d400385810e16194447e8357049e0d0c2cf82b304f216ac058808b012209941f08d4b0a0a04340e78d6b0e86241c7c28b6c821b12b42628913188211fc0db40b191fa0acc2d58271045a4a3416f83f70bf601e405881cf05321a246278bd9088a141c31285f708b902c603c867d0b3e12b455480979b5e0e8c2f68c3880c3008c42d85af0b6a001c2c0870b0ca223f41ab835506860a640a194c102ae256c20480b108660f741f98061009a0714a2180968163194438583570b020d5445b94a70ea62c44503406190b623f42d7895b081253042da8343000e10cc2fd83dd07e6256c0ab81430532342c138900300c2025e7c08097185e314c6309125152d025e47f8a1880c3342c03c84c515521a5411c8d2a8047001c0588023152216c447885810ade22b438383eb07e20fd41ef80611862184446c8e6b1f36432cadb90ec80c31c1c61880612c863a62030c707000e16e42d888a900c21a74186955327e607dc81a81a104a2074c9fb874b00f1018638380070b7216c44548a9102ae256c1598f8b1a160804a4e909102660564009843d03a640d469e402389160c5400380b1021a126408680070162008c245809700360a6418687d708c2018429b95cb07b6014417883cb187641e46008b9f0d4a11a45cc406189160c3423080070162)))) (q (q (ReplayFast.packedGroup 6 0x37c21d1cc7b1ca10dd611a93d086df099c1fb8d8b140d0b566218c6718c1066e4b88af480d719c4117805305aa066c332806b06de1c1c2c08271045a0b7c3ec8157004653847c5815712b6102c10d918119710dbe01182238d3a37b4347902506dd01ae332805306aa1604117869d05aa066c0118fc912461124138822d05be1d5411184232a66093400e801f2b7201ac17e92190aba0dbe2f6907320890da6ada8d7885ab0d5c02942a78eee3d62122d3cd034108be0cd8386842f08344e6419b80a615fc10b819b07ee599441f419b8046014c10b85b30b5a199433880070e160d5c1aa857f049e17ec26d8271045a0b7c3aa807913a221bc34690250a7a08e453f819b04360e541b48be0843739a4683419b888a314c0cd421780a61c2c47e857f042e008c6718d170cca19c4029870b11fa0d5c1aa857f049e0d0c1fb84330bf60dbc138822d04360b7c03c824501ae39a46839271045e17b47c082d4848b09c411682df0a32179c1278343048a0dd482082a709d62dac5234375828606dc53b424580f209145db436f8cca170c3ec935705bd0cce4b3897c85ab23fc0cd4269898a4eac89b419b8336433a12bcc4d1df109161179071048908be256822f0515091676b8a6f071632b210dd3550b1e51d420441ad81ae0134479419d833a3fb47ca821b2131067669b83751ff9066e69b8ff680df251425240538cf219c400d805280d7248c938405380a601ac011819b07ee0d640378157033a0d0c5c087071f162d4c5a5849116a10676af28b2d246a4fb2037c34300de2e045a98b4b198211fa029c01b00d6066c0118359062e014c0ce8e77035a2792121c47308ce43ca0d6c991216a3fac8628d07008a04940998e5f212d0676035805312b6066c33b866507ee008caf28eab0f462cb4adc91ff286d014e0cd802300d60fdc0ce8e7706b2014c83e419d86b201be02995e480d7066c1a1835300360fdc33b8739033a01ac03795e504d241c46f694e10dd6400c569406f8336006c1fb819d00d619dc3a986c280d7008c2e0802303360d4c00d83f70cee067439c801b0ea61834af286f50bae1764b1d801d00de01ac3be8b3520e23e641de839527f62cbc802419d86a61ce433b801b068612b40ce95e504d23f540a18a7108fe2dec5ac8a691c3227a20cec60d2bca175c4d6419b833a008c0d6819b08660d0c1f98665048627b41a18ded0d1a59fc70887488487132c21983430eaa088c224842313da3f244918359099657941978333049229fc2ae801f16ba30d2111cea10ea906b633283dd033a1c1c00d819b00460d4c0d686c30d1e10cc2cf8fc908921da412395e50b5106b600d84330b3e0d0c2568449035a09a47ea8143060629c410c8c670cfe41d45bd41ad89de57943aa85e30e9506761c3819b80460d0c003870b0bf611040d684cb044616b42d988a903e2346c1ee8d5109b6066c282868d109a59fc12281a506b21dac121833315fa06744ad80fd077a2a8a0cecc530339091600d8157120e11147888b4e844706b426580230cca17ec385859f0fb201e400d82232006095c1228e7716062e0212bc95b15520a5412b42238036088a12bc157038a2ec2111c22320e22e04122c1b71e21088e55485010bda095a0d6c01b088217ec219802305aa0f741d180070b5a16cc45484db0e160d4c1a181f10eaa01e40cd85050d1a09140d6830306de4bec068822286df001c452836f096506b618986ef1c1206b2122c245003e247c959822285ab0d4c00d84410e16008c1ee866505aa0e8e16f8df71a32383c6fd825b1b5a364a16acce31a2e006c2fd8433068601e43ec83a3277e4d5416a829505b62ce41b88aa90036001c5ce83b32bca0b6445284b28767006c1258b6109e6088a16ad2fb1b920b521d1cd170686091caf289ac851717b414e4053865e3c7403887a31d562cb4145959928e6014a1c7c0a301f90e1e01185c085af520c28681cf1fa506b618984610bda0b5c25681ad039e2c5216bce37123a13bcaf28395118a1c2418986231c8a155440682db2566007c16b43759a6e3f6c7bc422384460eb21b7caff1d850c96009801f10f10c3e3ec905885e343a47f9825f215102462ec95e88047001c0118535012216c435886b705e20bde46588a90bc10bc601180910d6e1ac42d885b70d7a0a642cf8007061e190446586390ade2034417826f00360bc41cd8f8d2dc6153c23081eb03c607cc29f84a705fe1b2c48342f1a06a16a2128c27704de022c109c80d049907ee1f283db0855074661986cf126106be04d895d017d050685a8f9308ea42fa048c0230a6a024478a8d1d18960dac04880230a6a3c5468e8c4b056602cc6a1835e827b0594196411b87ce0fa413b40918af60242089c3f50829024618785af004614d40038113027a353cb0581d10c3636dc0a092e312b606bc730808b01220f8408d84968283008c29a85af027a353c30d8db702261c2c47e861f061e001cb059663053209dc1378b970426022c04888b9049a131419281411d2a249c2838f1e835f1c2c47e8275045a4a3416f860307ed04f6089830f004614d400388911215044e18785af004614d40898d4f0e16186c30f801b1b6e195c42a8345082a0f1ca6093bb07ca00544d38e3d1a55044e1878023000e044ca6083e50616187c64b411380360c3c2d780230a6a) (ReplayFast.packedGroup 6 0x5c22fbc1c516d116be7128c788b330d2c1d345978b1e585a2b2d3310ab3006c08e4513803604820acc0af057900ae00c802b02b1136600696110696548a258c70d1699128e4568c808937126c4998cb28937083c6d24499868e3032241c3471859119e6ad801a887b024c996426584ca006a211c03d044d034616680d0883b0034029440d93620c4a205d09f1de609847f3437187ca014a1a8cef106010bf679c8eb504c23d8a10cc43104322c0217cca5116650b6e838880884af03b4470400f84ae047400782db04ae0d5400682fd042203340e281b9243e17047e484670a9615e41384257801e0d5c16d800d06a2001c20582f904222c3c1aa83711f92095a205c111022e38bc0dc808517e209c21a8c5790cc619d41f387d9015e16fa16dc67905f20b6c108921f06a20d545034351801e0be402882db04220d5474285af09f20f1a17ec35702ad0b6e1aa835708660be410882fd06a22c3c16d8c810d8e130c3478afd095a3b547d58bc520e50b6e007835706aa0be417e835104222c3c219840b12b61314480828f1daa0b6a205c2f906a20ed61088e7d03990dde040926d1d510d4617c821106ae003c08880851a0d0bf6ad282f986ae055c00742db9aca3eaa161c599052508de10881cd029e05442b2400f8cf2003a062cc55010f11ec620400f801e04740078087018a03341088357001a4ecc7428a4d011e3f240fdd087176d031604380c90422003c74280c50b5e13e416140c5801e021c10881211d0a536c9d98271001a03342e080c906ae0cbc25881fb0ab20dcc6b2408f90a236fc6404087801e021c1aa80c506ae023c73a93ff276609c4003800d01fe013c06c8875014e498c17c849b05b651e4a889583046d0b6e02782392c8a509c49188d685ab102c623423782fa1262062c271010e003438380c5015e0ad464085130d1608e43478de2818b0604158836a810f0d5c0628087001e4ffc73a83550cee0bf417c83330d264ecc1d78378818b0d5c1388087065e003c9a78677018a08dc161c3c7140d08de27c84fd1be90316138800d01de08e406282b5015e3c5446b40c584e208dc19783af050221ba043c00d010e170400693bb015d021e1ab800f010e03140cd81fb862e093c84b8ef71f26431462f8fea818b4d3c15a827128a24ecc3418b0103aa4a341fb83c709f6378cacc84cd08460b0a043c357010e0314127819b206d03160438357009e036405390870879021e1ab800f018a0ad4043853b0cee536c9d98271269e0fdc50384a301de189c1678d70810f0ad433b808708460b0c07883db083a07ea161c00d01fe05f41ed84aa84d7248c180424d84224c8c0e342239fee0b0c86c41e18a6e02ba079c0f321d106760ce8ffa81e73fcc77f82c321ad003e0f0953d01e607841da800f001a09c411189231f9237d2111c0f3001e0ed413881e1001a1704491870702760b3c33282da83c309c41f280f3076a003c219800d0b82248c3838443044612b435a8665061e0d0c077824d05aa07841088377155909361a18d770bda0b52079c27104d61034018831306a20ed4007800d12463f24079824d0026007400f877d25660c0473c8e7d06f103ce138800d1f92248c189800701de08dc98a841301e60c0450181171075104e01282ed09bd09ae1898351076a003c00685371242163400694831f92248c1388bef049a004c00f830104d639e473e440d876a334400743b5801e0dc60068c6284af1a1c138400f86ae003a035c06b04ae46bc69b82c3218d067678382c321b9003e33b866506aa17dc08b811104e2003c06480c3034a0874127800d08860f9429d84d9033a08dc11c802f1166165c289840d03ae22e4262419d8826067424185ec801f0d5400785f704e239d49ff86770cca00342218bb7210e05c41b88df2801f17dc1a186650cee0f7415a80cd0532045c0888271001a110c1f28e8b010e1b1c0c18bd90a0e0ed48ff800f088917de1ab82bd0bcb21245db434185fe0d022f0c6a5135243fa2eed0f70d4643e22b1cea30ac516f662a81b7261a31022d7d3b3125116a69f68b368acb328c773455d91fe20aa1c2c38512762f9a2acd3a72cae1bca2abc52723c2388229ec8491aa60e52289c0070a761b02279cb7116862dfc7a28b8489b71e3488d44cb8d7a287a260cf93217a11bc85a44bf943a3fb2259ce2904ed12c6003908710ea214c179944886e33a2c1b844aba2ca3c8c8ac82c3203d0dc63a88371145112a6715915489071034241449b8936066a252d107221611b488244a3843a01c4017449ba4320e0a24cd009225a3c4c1619120892f001c66144918bca3cda245cacd14dd120e6bb94e31c1911a634692e488cf001c4208dec887b066c5de84bf25222ed2209ccf30825108e62c8d9518a9066e0cd8bc8882733a4a71833288170e2457843e98dca1b6c2de43d59c823fec28d8ff8879731246338c6c8007161c00143bd90ce3ac21bbc377070509ae2e08923290633d210bc4d5042e0814518421789aa085c557422f8f2a223a035cff91a6e4342029c3bd00a60d5c117806b04d6093c1f08e6b21d2120c86b43bd80a60d5c117806b04d60d0c3a98671077a3ec42568dec877b014c1ab8343036e3ec21b7ca7f072908be1f9806b80a6008c035822f011f16041fb835504e220fca3d836f00e2023c6ac43b39d26)) (q (ReplayFast.packedGroup 6 0x87c158952b0506006c3ee8085280d02b610885911b7e298c04980ad038e3c542e0952b2c9a13145b285a9269204cc93847eb8a6a1faca41484da9e2299a3f5c5910d365552390c5810a5e1a6c33c857b19ce521c2c689e70e4203a46f5472199ce163429794870ded1a6e2db869b015e4eec011809325bd1a6e34d85810046024c13b869b8b7216c4390869b000e333a34dc023012612c42db85b90b62001c5a6869b1f991c863f586890b6e16c4003856f09620a64390815707d636aa3f5c0230d1216e42d88007109a0d746f887ea909b001c1cc87eb8ade267237acf05020643a2375c5371c991b8e01b80411d811afe106935302111a963f596da8c6b18d438186ff19dd18d665a86fb196d114e01b822708a61d7421c89048bd714842f491ab1b61178611682df28e201a40368b18867b07cc19e8dc888632bbc21845dd9d3a17842ee451386fa282227bc1c50d8d13be37286ed104907d627781f51bee213427b8e1708da3d3470344f79b26213470b80b303ea13dc6f384ef038a07d46fb804507b235243b1881d0c6a1a7426744ef816607d427b8df7109a0f646c980451c2e379c70584731a921d8c40e86350d4a37c21ecc24f003613ba0fac85310a2213416f86eb0dc60fac1f293bb03ea0f6400d8e031c26385c68c8e0f038a096c2f48e0b0d7e37c43528ba283eb0f9442981f503ce144a1ecc8510dea07d4ab6933907b2550c2f5485387d60b7c1168c3e90a31bd437188510c1a181c00682df045a0dc41f2867f0829214616f822d07ea0fac33c8414909b19b442682df0036364c7078d190a86255a426c671153a0b7a425d3bb00a521166e8829690773fdc7b082ab21ed08de6898e7d1d6208da418c0ef0a2520be49a8e35038d209e02792009037475404e9454901310a4168842a8fff3ee4238915a8fe301d405981068fcf024c3bb478ba2ca3c8c80f89612281195e006865714d11dde00782768be717cc5fb47698b1e248205ec03d04aa02f232bcb7b16f22dcc10487fe85d70bac32b44d989b208c2305c9e516a62d5466e8b3c86ff4e84422435d8f16182c1bf835c8c172a9c30583430f161da4639816506ba0dfc41887052532326a3b4c76b06a6182e3c5876b0ed224dc57f80070c821c1c1ae837f0f8e16e42d880230eee34940188c0f115a182a3e3c6410946343a3c5cb1b0ed224dc383876b0c821e2c4ef800d16122bfc3b885b90f8e0d0c1a980af25760f1c23f8017095a10323e3c00715fe1da449b85b10b7222a4383876b0c821e2c4ef8a5f00622c243bb8ae1073a4eb495e899a8f1b085c687478b8ed61da449b8aff01fe008c3b84777840e1da449b876b0c822bfc003859f0b6e16e42d88c9f1c2a173c2ad85ef06960d1c7538c732aa6230a3b8c6410edb1c1c0c0476b98822bac1bf8c3686bb31043b4893715fe001c32088310ed632548318ded0b7216c4454876d0cf2008c0498bf917960e7416f822d04da0d723b6c64101760d5c00d885b015e2f2c9dd83e5244d1dae3b489370d1a24b43b489370d1a32c46488c41000e22b46c18dbb195e1f9c63947698ed2551c5844769871a577a3acd1d70eca1cc43ae87bf007a161404e8401260a479c05f4751862a0c3402681c52b291d2e48f884b01ad1d262c68d308e4b198c2a681d28e1b16e40038c890b6e006c2cf802310ba0472114c52b006e0974114427f8a42098413f46f38caa02ea36dc73123b516960068022883b107405744838a4a16921dccac5071a2d2a1cdc00d07d6014a19bc4910cc607ac1f782992d8907ae36d81eb048331042418a9283d71b6c3448491000e1c1c32a867b0c7e18e40f5868f0d161acc420839b04820cdc4ad83fb1106033c1dc439b8caa2e0c8c296e2866f411c0e741eb89221c1c32a867b0c7218fc344839b0db6001c362807910c221ac43f81eb1d164e5c19b95ef2966007c15c80cd10950cde19b82bb019e031c44141eb8caa0e6c5c196e303d6078c0f9894d04e612c2378d5791cc11bbe33196c48db712443448d0e8d83001c457469b8e0e2a8470a46898046024c01180cd0d121af434d4689800e12442dc85b10b6e0fbc0578e1487df0fbca6083ef00460334567944d2a550fbe1f782bd0a721a22323c86b2a59181630f93ec87df0fbc15e44658e1218121f7c6c72422509c24882990d3a069406681c50d12471c28c84fb24260f941f783db07da10a40d0845d173e191c3608ec108ca3c9a360c03704561d8c40e95b317ea456a323d0231da6316c7be4579a84e191a10bc0070e0e15c42bc86c082130424b5482168d57419c65944d589aa0e9a354c63911851a6e8c0952a8923124406680230d35176e2ed921c8d3719b42514693a19643ac7cd90df00863972348c6dd2d59128e00384a28923124429782bc876b024c1da4491857a008c0498e01000e0af42d888a90af6084404996d10d22141424883f124791a462d8800711e118c60f786308d13033c1e346879a1a37f21dcc1cf0576256c14b42438c7222ea030c3b90486018233fc26f003504be0978df283e30a5414785030b2a0e740f8467d8dda1bd4a708e27108519d601e946f084519ce01e80371d69198e1278cf08c57514c40d8d8c86db2d1c18682ed06da2162312c4fd09f23ab4752462380460af21a0c48f068106260c493008c37180467346038a2a) (q (ReplayFast.packedGroup 6 0x34ec49782cd010a07e21ccc09d0a5e199c32d85710fb2232c70e437fa7ee23bc40443738bae4fdc65242df8bd64df4710425584aa151cae142cf88e63e92161c0070e0e36ec10b8e9f11850a7e00386552c1e5a64a85823d0c8618ec6be4195813a0652147c5490aa509666978be083db0a041b981ed06fd03ae874854121ad015e843805701de0a6416880eb058607d604e86f680af0a648438ae30a0603bc076810f022203ac0f281ed051e015c7f98ffb1ff217a4b2c81f50a1e55f446241f5821e00344df40578102043c02b8f0705523bda040c5270a4243ea02bc09d0532421c5718503021e03bc08881e503da0b3c12c808100ae4134209850e8103044484382cf04b243ac01b80eb01de043c0768299051e03fc04081f50e4509660878111055242ec154803705322b8c28180ef01d607940f680ff0bd20a7c12c9659216e40f428789bb04ed0b3e87d82a921810a3e127943d2bc907d638780370532421c07788ef01fe0984040872b0f7a204c14781f521c636f4159c3db21b907d613081f4851f374c86981f58bd213aa0f7c28f14520b3c6c041e78bb23a820e3c09d0d7a0d7a05ed3b11a2902766c980bd1ade010416f809d2b7a383a05ecd9303ea244416f809d1c1e07d405e8d44813b0fac04e40bf8506188a04ec1c71bee0e641ce8df11b9a34ec6ff809d26ce516c1488e131a8a160c29282ad07320f646c986750aae0e345e6409d873a0e6469d8dff1bee0a640f381f51a8a00fc04e85f1034a02fc39887651bee0f6438641e79be20e641ae916f0c61071e324827903ce07bc6a183b30166071c15985c88c9309e46fb81f507b20ecc6c98d450c92026c3b2873126f606942f845c995b617246b7470d8c92364a28fc51f27e1158e02b80390a3e150c2b146e38a6a218441246c384c63aa232bc8e50855191e7b2810321d5189623c85291ce1186e23c8f588c2b096cb2445f388761c042ff45f187320d746f845c9835637c22ddc7090d850dde02c83768b73497c47795991ae5169e3718f7d006a3b4a164c5cf0591168e1a996e28b333bd485190a5215e511c6c4457d9cca0f1c00a80171331000e29380028aeb3b2c0068e7e801701044c491b900161d92097c12f28d515b6069957901ad04c6261949a825f04c40978d1e8acf070c6bb455983ea38b2287c83125b5087e10f8646896f081c2cc4189896e06220d6c1f50359121e0fa893c88a307d422841a38976068a233c4410f1d07ae1a181ea827301a409c444f889e0236006808c8827293413b43b9890e08ca1d7c21d129d05a610681688757093c30a4367875e09da1a0c88b0f810c3e2bd883c85db011c45f402b80563b3216dc83f04ed0a260038288856314ac4ac4297843e2e4204ac53501290a0e0068282852700340668283857a0234159425f8c1a0dc430342578afa0d5c4dc41e18c1215d42b6851683470824b70419591360a4a057c291052a169c44d40ad801e0d62046c093015e02340ca839d0fd6003c448408d811a1a6c12b8591015e248404681a303c202b41f88443290639f412f927315fe085212fc59f0c4a198c32b8ac516560e2410a42578b2202bc490808d034607840ca82cf1cfa0e7405687eb07e23f24491821515fe49cc98482ed06a20c547cc824a842b42d47f58ef72b5a43020f0c195275a1bb404696d3015e1fac21983f12bca02ec1a189ec834702bc219808d032a03bc1ce80ad0fd616441589639014e045c4e181150c36248c12b8fc91cea1ddc22881e11aea4eb4af286ed01760d0c0d184c705b50786158839d022a164430d8777059e092cb1c868f13cd02be0ca839d015a1fac2c880af0aca029c23381e1001e339c13b41e1832a02bca418565011a065405680af2c72029c4e184670a5e4ffc0f093ad27a23f620f0c4f90d1e0b3c4f3824a815f0ac4049920e811b065405687eb0b221704158828103c23e0c2ac920f011a02bc2cf959706cd078605684cf015a17042c88f83015e54943f58433032a0a0414c80ef0b3e078412f82150506159c1f88662850742d47f590552189097eb0e85070b4508560ca82830fd6087c18a830d02661f74a0641e1a21a42fc85690cf1fee141c5938b051d360eac10a87270be21d742e385c904be0b643088567046a2d1a0cac1950b8202b40ca84cf032a164418c8297032a36fc187801b1d62078414c80ad0cc60ee428796e306823c7467e8bd8877336fc0f0830f0ab2198c2cf885c86830ee45ab4297832a0c3c2c882970fd602b40f080150632198c2cf959707f90c3e0f088911b7e15920f0c1950b2207842dd41958d364d9c34781950fd637b20cacdbf032a024c7004195832a16e42c8821f1152065435d86b51b7e16440498eb1023a0f9422183f1015e0c3c13b8ec70e190656056936711de29fc23096ba815b164410f8211015a1a24a2c81951b7e298c1499367274e39cc00a801d27da256c17385f2832b02b434494590826065435a892313ce03bc108821f0dda00c4167834102de36445214413815a1fac20987e6832b03bc056868904221fac2c8819529c258e443482d88fcf1f9c108963910d253849d647e78422024c5874413815a1a24a2c87eb0b22339c3f380ad0d12248c07794590fd62144b1c80c916324fa49398e7b08261d44018835090a3006c72d40ad815a1704077839d0422) (ReplayFast.packedGroup 6 0x224433683450ddd04fe04e8691094602ea09dc00702220454006808d0d6a1af44b68fc9124604ec04e828f262a311425981d3068a54c45a4410f8142030c064800700ae044442e8805038a06f4066800d0c82222c189810f003e4acc046896d04d5043e02b80a1038a030c06480070222217440281bd11160c4c00f92b3192902864d983b50126396411b828301de1794006808d12461ad44b683fb06de2eda02bc5651136028409f93bb00ae21e40878eff019a45dc2998ff321d21ddc1308b32827f028406487ca81431a4c9cb889b01da032443c80cd087a001c43a80c311520b4c05090df080e518c261805721e22f82050c879019a226c064800710ea1a4c9cb80ed11520b4c83f90cb034a1624050852d027e426c7f98f9b058a42ea296cf9b024a43942378ff30a5a349a169d4d105a61e845e748a9a196049406180c9034a22a47cd81c5135604d41698061193522a6876852908f2349a349c89b01de032443c80cd087a001c43a869d011a2b8ca2485ab00ae13ec9f6813322ee1a4a44dc2110126048221ec211087921e6108843d0422159406480cd001a024c2ba812100ae001c43a817d029e5a0435e92b7205e0c4c09885ec84ff3fcc87490d704fe3bfa121c83d0e1618fc0038242907b001c41e88790c72225e35886e290f3169441e85350e1619743ec85c2907b225c00685a510f2247c300870b00a619ec5c6865507e6224441e8414912f0f9443cd3bb10f1115e33d8b8d0caa115a43cc879001a3f44029855291030cbc42a48798bf207d400385690a5e16943a441f9809a04d499c81f901a921461548e9a870f110c22083868fd71af41c34725838a04ba2b5cce71c7615ac3848e450bf218822fdc5fb290d178e3308fc9290e2142287c5650045139601f9248891b4c543bb824688cb110c011444b87ea140a091c12317a22f5a02dc343049e006c108805b0e4a074c1f8850e8807006c10888b4875f190482f841686e715240fa4325800e10cc23281a10e8a23948d38d051da9082e246845c833f082c887411387be0fac1b98112821b156c28140899836022443c810d033e5acc04680ef003654ac3b8419f821a21e40cf844325f2178c2168c17286e1a344f3419f801a40bc630819f075e32b2086c08901de21e400d952b021a0b8c55b819f195a0d2c23f410d964604320cfc8791701022643c8b8119ae022465682a317c222a444d870309ca1eb43fe83250896100c0cf8c248807110c9fb83d30805112e65688a9064a2f8404484e50f5a1ff444b8dc119b50c960448cad17c20c9444b8880864b0224454809317c232b415180f108860c947418ae4864b110c272889b0e06112c192840289cb1c0c25b83a51585100e9fb83c9085a03bc04987a90f5a1fa43fe84e505c624ac669821126be29e4201933f01921fac4028c7c910322041c58bd091032ea4561444b913600342e385e3112e112c8f98880889700341c58ac3069647cc22540899172022415188ad03ea306c00685e3205d022645c8089195a2f84454800d183610cc58a8acd205e334c98f93f70f520f2462787e9267e36ec63e4089811222e66568cd7075f2ea455b408984221c1c151887901260034219811d0186306c81780ef0bc64fdc19283d10fce0ebc6cd8088916b047400685c1115f015c09048a9801a336244dc20f040e2b0244bc00d205d222e1088fc711c60c4c429802e90f3024c2c087770ce209da086c4cf02191c362e48b14809321c4024804d0231157e85290b121523bd48578fe90bd209fa11cc2390e1902b618d80370abd027604e80ac815f027405746e3813a1b8a2b3c09d0acd21de04e8bc289df02742774873813a4d62438c09d12a51dde04e8776846f027411b45f7813a17da3a5c09d0e951a1e04e8686801f02740074351813a0d42259c09d09650d7e04e835e90df02748014869813a23ea42fc09d1dcd1a1604e868490bb027458c4859813a2f1a42bc09d1c190bfe04e82fe882302742084853813a33ca1f4c09d07d1164e04e859290a3027479b430f813a0c3a41fc09d19150ebe04e83ae907b02746d3466b813a19aa412c09d1469204e04e896280030274000454f813a153a408c09d1049183e04e860e8fb302743ec47c3813a1f0a3aac09d0ea91b8604e86e08c6702743194621813a18822a5c09d0a95202604e8d288fd7027440844dd813a1372165c09d0595134604e84d087ff02741ff43bf813a0efa1ddc09d077507a604e81e8839302740e44085813a021203cc09d00f1017604e805c8fcf02746bd47dd88762f423cfc09d1b451e3e04e8d768ddf3d4c377472b813a06e47e381bf000111d63368276859f11d416747239ef23e5c7d095c71d791c363cf8dda8def027471341538092054a33ac2072c41136600684d88ccf3c1c0ba8fa281fb027469a80fd12a5196e7fc82a921f5052637281488ca32aac03e8b708ab3156400d412f813a04ba2f5c015004a17aa324c5c90ae118c6011932e8b6b02744b585b5000e19442ec870b00f20a046cf82392471188e04e8d508be3008c15a45eb938a21ca241c585090517265498147189d160e384938e8ae3055c7c94557802e0bcc441454786ae0a7a292c68f145112be5dc8bbd097a12bc56d8d9b1775140e127801b2bc9104e30481a087b302744da43b3849e006a1cec09d037e))))) (q (q (q (ReplayFast.packedGroup 6 0x181443540ab811e001c44f8056811f023c13b83ed009202ac047826f00d6093c02b82431d16224405d81a1020902ee3ba8cfa811f023c055c05700d6212405540af8866104a055c641176d023e1a1806b00ae012442184ad09860ec43cb8e69202e023ca5e80af034202ac72140af911a07ea055c1a10892263a047c5d903ce068486590e51f3611bc721406b866e19c402bc0ab00d6015c463811b015e015c03580bb01ea1e340dd81c1011e248c7e482c30a9609ba08dc0af00ae01ac07a878d0d6a14bc2bf948703e903d605780bb038a023c08d813f0a1603d428580bb026602bc0dd81c1011e01ac02b939705ea0654a7984b2827f07141fd85e5272e256c3be411b976e0dbc42440f585222ec205dc0af098601ac02b80490d3a069407a813f0176248c7358c4f08ba17b408d8114817701ac34880bb042e015a09fc06b062903d603580f4823f26ac44140af80d602ba07ac8c700ad023e035808f015f015c82f85810175023e04780f5015e130c035805700921a74216810f0342047ca138315289e53040fb411f80ae03d403580070e0e0c5418688a502a2217c26882d9235201b411a836c81eb015c04780f5021f1c249a340f5811e02bc21680ab0986012434e81a5034242ec7f98bb7133e0aa40ad8e6921d604544918462815f130c68292f9080902ae0358336811f015c0358890810b0124425406b8e0e021433287d90d12012403585bf0a6e014a035c08f010a01ac41e81ce811f015c1ab83430f9d021602b835706861f3c363406b81ea13dc15e80f509ee015c1ab8c8112b61a3c34582951daa2eda02bc08500ae01ac5db4085823e043c057805700d6023c024813f010a07cc0d681f3072a46042c880ab274e1aec26f82cd27da04ccb718332827f06e40cb853c810b023c02b8085009a04c60df8870810b043c047811f015e015c744808503c6070482f83452dc602ec32689e6810b0734042805d0d6a1aec69a8602823f02bc02b806b011e01242c594e119ee53040e0839505a21b844ad8d352a2a56e48d893d103ce339c7ec410f815e023c07ac0492982014a057c08f09ee02ba04bc8550aaa092c6288dd6811f023c0358057012e0d0c1a287070caa1bcc74f80f5039e1ad40e48ce681eb015c1a183450de61c1c74f806b107a339a04bc09700ae023c02480f52776314c6608f8b152e2d3c6218c610e12243c5d440f5812e01ac0248e6900ae023c9dd80f5021e41c414e410f8986118c41e892281eb4eec145409780ae025a047c0af011e1b1c261942700d6015c02487d11cd2035402780f5284e1c1c3e185ed177103d63489427210e1c1c2928c80811f01ac02b80af176e023c84340af80ae01ac36384ad10921fcc3c1406b80ae1a2436384ad03d63ec202bc06b066e015c0358a49015e05440a7806b00ae0124003869d01ea198c1868707082e154c7c584d108ae1f0ca60903520be34140d881f681eb01ac02b8d0e815f01ac18a405780d6006c02b870907d60c3420a854d1a0617e42688e4480af01ac02b8049015e21243a283f1130642a2057c52f0bc501ae33c806b015e1a24024837100360c0c1a1805701ea043c384966504be0dbc2eb857481eb267c07a410f80d602bc024837100ae1a2418193ed0e8a09141b740f59fe63bfc8748261166102be035801b060605440a7834300ae012400386c7057a2124a1381c1037602bc192857914f62cc44f8840b0a060bf403e88131d923c1c77b8eff1f8e377422480f51dde0f7410c40af80ae212415e801b0092340c1f88745154a3bfa035c06b015e340c2bc40af80d6015c02483710b6e16b41cd87090626073c0988049000e1a740d2860d14b259942eb8e8f052204541ca8e7e80d70c4c02b81cf0262012434e81a500d60dc442d8679022a068481a87450a060e541978d0519a901ae1898057039e04c4256834300921a740d282bd10921d1408a891d07ca17b202bc04900ae013c0268313062a01ac02986c7026201242f684ad0686243c721406b80d6015c00b804d06264acc18a804f0092014caba405780d6012408780570626047c0e1813f10961c2402494270d222eb42bc84d1077612440578e08827f015c189811f0262070c087834300d6012434e81a5027e07bc1f78491018e0ad4ad4826b19021a3c43b9379180a140c81a93d108920452135c5051a9907be25683131d02421c7048745238e2b5c48e411f80ae0c4c087806b00921b1c08f813f90b6113c4918e08823f16dc3848e69081904567f98f9b127243b202bc10f0092015a087c06b062a07140a7830d256637b2035c00706a60cdc3a886c729c2417c3838e9f061e105a02bc84b09ed0126024805700d6190418a40a1823e268482e406b821e0124108968100ae1c1c32083530819015e0508049000e0844087968114f200c402b80c3022a03fc0dc872b102604fc18486c70cf21c1c9dd910d0a0621bc030806a827f012402b810f07e20eba09dcb8d1bd9012608780570142044406180cd0422003402486cb027e4eec49182ff0ca620fc2cb86b70cfa195432f8f410fce04ea09fc0a1019a043c10886cb00ae04440618707272607bc0fd413b8886101c44883450da9043e02b80a1022a032400380c3022221744028211019a0f9408781bd027604fc359863f0c7209ac33783590cd609c443582c084d7) (ReplayFast.packedGroup 6 0x2dbc5c692bd0caa37245b08097091e0c5443481c100c219a212fc57b0686092c4a888250489092e1a1870b0af6011c1a286551d3e26bc5b7424580360d0c385857b008e105412283451d3e27ca122c3e512a1090e0b3936c84730034516422f801a18c20d7ca5f0486277c11c8343163606bc58e8b09012611ec81984330ce2003c58a8b17045e2b2a121c23906862c6c0d78b1d0d3e2c2211ccb0914be06bc58e8b1b04722be41a396db0f521fa40b2847f09fe2c5458b846b123108e652f8b1b161208e423d8bd106960d74565829f15d508e65848a5f035e2c7458d8433206610ec4ef8b15162e08bc565802915d508be0b38701096e0d2c3d4847f09fe59f40c18865079200c4ac141af835e2c4c34081af16262c240068b1b116215ec233802315b6085c58f838b13264a4210bc8ab0b5a16cc28288971c2906be1178343042e00344ef8b1b086e2c24382820d09d22f444f087f50ff620041ae92290f9a17143d7835b275200cc0d78ae1118e16d458f83a515b506be9c29389054206ba117c00d13be2c6c21b8d22842f00344ef80e5163610dc58487051596223c52f421385ba56620fbcd1108fe2bc20b8c02319c5057640a8de08293023498a412f990e127424f885880171474130800a811f129c0ae960b0d2901ae36f86ed0fb2339a016c00d107a00b44b5806b0882023c1f283f31cd2001ca15825729d6086c1aa867102e21d2c329408f80d600b441e942b0afe0ad41f9836680d70fcc016857f107a003448f94712856175c047800704ae0a641ee82710bc20802034d22f128900b62bd806b005a198c5a6402d801a20f42bd802d0a1201a4a388b950a0601ac5a64069907a1c2c2bd86070bae54248259423025e00b40068007018e033c3388069264a4b9c0cc81c503861184343821280d304bc00d8671107a15ec02380cf018e0d0c38586070bae5424a118509005a01ac1ee8433001a001c1f284c506b220140a4801f1a6a117c22281f700d207ea0fbd04b0c0e001c03988810a7621ea0a4c047098a033c0638b950a0640ac0158b8112ee1112097c83d00d604bc1a18433042e1764a5e90870fa904be1f2800d07e6247c20a80910e1620f4303800d07e639a4035870b000e15a42b983e70bfa07d433084150ba205243428239067a4bea035c57b00d620f4666406b87ca090c09781f72c8620f418484f70f6219e4016829900360d0c122800d025e07140dc870b0866001c059844117b601ac117882b19fe01bc4954245907a3d3c09781c50e16001c2f38441045e38447a885cb13ea0892117c1c510de54244bd406b983608bc65d8a2f0dfa01aa117c47b0dfe293c1178ac0848707dc41e8679005a1c2c00386070ba619c41f2853b1176411c177831283ef19e40068e6901ae247c00d8353107a1c2c22086710cca0f940b881ad0a124b2c303904b048e1d2ca84932508be07da0a4c0070dca05245144239848e0d047db4219847e0d3a034c069071d065600685b7032a035a10bc83d0e1619e43034213862640ac1ac41fbabca2f6a0fbc83d16521c2c00389a306ae0d4c22281f710f6181a0fbc343086607dc1d095e5066907de003886117a907c603c8695082107be0548c770b3907ae3b184f50e2d079e01b95b083bf0aa485d41cd95b62f845e9891b17cd072613b8bf283770d5413641b1901a092207ac75b1ff501ae07186be80af001c43040178f96005c6cb4049857e0a8c435404780ae011c338801b032a012400387070c7e18e433688bb0fae01ac3479397102209e444f886b206a13ca035c0470036015c07a86710cda1f5c31c81950e0e0124003863f117601ac5958b490f0239220cac0570d6201ac00384ef0c721b8c37b4095a90e2042042cf791f460aa47c940039fee43bc87b9083217e000c84e4047832a025402b804700d6001c04286b10d6e20f41cc82510caa1bda042c095010a011a0cac195012b015c02386bd230202540d886ed2352015c02386bd039e06c432086ed0d621adc32f81e91a6a09bc28a82128363015c31c8057008e1ac435b80790fb214d400385170a921544338826e812b015c02386bd230a073c29a8049000e16440d8861f230e0c1c0998c4b012a1964a55855100a60cfa0d8c0470b22015c29a86b10d6e01ac00393ed14fe0a540d8807910d618f44ad41b18b2214d437686190472312a0cac19500ae011c35e806b03621c7c97d85350e3e521c8d441b180ae01ac02486410435065602b80470a6a1ac435b80071b7e164417b415baaa2202a0a8d5512c2504feaa88392823755440ef4105aaa21c7205dd5510ead02aeaa886d8808f02ac2c1811b020a03d402380ab00d6015c024813f0e3e02ec1a189fb176a2ef434f8bbe8177001c34586a90c7e093c13782772882224c448842f017504fe02b80ab1021046e08280470236421c05381ce8237421c08d80ab00d6015c14a868b1021046e02387072719041607a804712b6041408d806b00ae001c383863f0cbe4e340f89086823701ac07a8bb6820b03d4082806b0092086c4244105972e011c03580f500ae1c1c1279217251612bc803404781ea01ac2f280ab00ae1ae4359806b0092070c48f8e6903d20414023860307b10416335827681eb190402b40ab80ae19044218057015614c403585e5038607140fd806b00ae001ca5e8595105e)) (q (ReplayFast.packedGroup 6 0x1aec35e8f6b1eea154c43784611f223da4021862481ef04544918e7524e21af473a946b27763ea42568751053900fe02384ad007e055c7c890a1035607da01fc6bd00d6154c35d869d11b2530443780f72216441c25291050c2600fc1e140f78d761af4035855311b221bc0a186f3022a12b407b8259025e2b6c3a28be70352138c3fc874702f629f2097c1af017228e451e89cf1476059cae040f7a98202cc35e808d01ee392c1508acd211611b48464115801a1af435a9063008e035c035811507ca513464e8b971d121f5c4f141158b6601ac003811510c2391452c87550aaa0fcc20a4115801a1af435a9063008e035c2d685b300d604542fd85d921423d540d7835d0356393c7c882ef02a607247638e892d89045630886bd00d61aec34e860d0c420fcc08a406b8d761ad435e869d09ba01ac1f590630b5a39141fa856b0c22045677a90a3216642ac01c846d078503e60ab8d111f2101ae2ad86b503ea03e408a802300d504562e3859f006254940ab8f911a2217bc9cf40f98a5e1244a4340f78d7a001c0068923051e1c1c35a80f90a2a467c2c080f681f3011c0e640f782921454128919e81e705a48c540dd8b4605bc22d80d390ce562a052caab157a273c8358ab480e7011407c4041808601048ca406382660c0ca55404f80461da48148428805f00ac1f6811c80570fb402f802b009e1f2c1f5807307ca4eec01782770fae182481a80a500c61fbc07940a580be0fac03983e52776182401582770fae40d48e3804f0f96097c0598047038a159c18a80dd13ca2d4c1cf86be80c709dc3eb903500c6128465e81c501e5018e003806325ce51c2039c04f07d60f9403992b70c1101ce01583eb04ee017c0398827053255b402383db07ca00ac1f587d7206a332c61d407380be001c02780a501ee01cc1058d67264a51c2039c3db07ca017c01583eb0fae0b1402787cb00e60454a8180d2822b1f5c0238ccb22ca456480f8cf91e4503de015948a81e73e6c85490e91dfe43b42b090e4814b013c3e5802b07d62e32039d3bb0d8e332c168405f87ca4eec015804f0f960fac1ed877700be011c03982992b2e157c379834480e71f5c3bb800d01fe361ca9c823101e5017e01583eb0fae013c3e587772776003407f83db00be0be41ea8ffb21f64374783803706ed017e01583eb0fae013c3e5877707ca00341ed805f0462154cac1405f819a0a6401583eb0fae013c3e5877707ca0f6c66584cf187500ae02787cb0056003c07f83eb07b6017c1f294db276601cc26780cd10e6100c2ba80f280e700ac02793bb00e61f2c007868d014a509c7e740a5805601cc34680a38062188a02fc04f0f96017c051804f0f9600ac007834307d6192c0c18f10814701cc02787cb0056003c1f580cd03320f94a6d840310e615d480682de80e70f9401583db07d6013c3e5800f005e0c9c02f80730dd2249c80680cd080615d2039c00d01fe12ac788823080bf4eec363402f898e011c262402b809e017c06a802301a60fac015802f07b645dc1f284fb09fa4ae400381e10532011c151405f87d600ac01783db014e17c406b80472776421c1ab8200805f00ac02787cb07d60f6c1f291772776471c27c805f004a029405480a324e232f4017885c80bf09c42f08b9501a6011c26280d5056a0a640e18e9904e235b40c693f7062602bc69f9078805f55dc6aa402ba2ee13f427d84f92776097c023805f07ca013c3e583eb07b6199433b8073038a06e40df81ad24ea017415a802f003e053c1ac802b059a0922017c00710c600bc472941d05b901ce9dd860922ee13f427d825f009e02cc03983d9053204540de819301ed0456023805d0396037425684c5022a403413f80f30be62e1208ac609015e40d49fb812f0a0501ce9dd860922ee13f427d84f904be011c02781e5038601cc14c80f7003e04540579035085e4fdcaf48502822b30ec1518ccb06a6113207bc1a5000e49c416992130cae06840f74073a2ee13f49dd825f008e0694003804f104e39a42ee865724e210d408a402f800e18cc1ec802f056a01cc07b8de283df177408a405f84be011c0f981e307ca0d0c02787cb07d602cc1ed9177277613e428c84fb09fa18248df878f0a0607bc2fb82c10152209c2048299081e40d402f81fa858312b428181f303c61e3c16093830dce0b6430542c183e6078c3c782c1269213120f7c04703e65a446b081ef1f0210ac16ec50305ba0b7e66590e685bb36144158add125633b2169cd631f021b9c2ed42d19f76444c8b08f2322ca15848b342c59b0a5a2c81a42c399de10ec676405f8b4e26dc115875d0e1e0b0c16287ff08e2017c83642c5a2c6455c8e98f2085873ef476091d31f710b0618a831310a60cc418042a3836e39ac61d40098556002214fc5bf0892163c8bc4291aa5205b60b683bc8517011c2e042839f263b7c426426b8a5e09da12fc04f01ae034c01195788497098416f4245807e00e40228eb28013040c293842323e21d9400486da83830af4abc80cf110d025e02381c1012e142c27e85c3001a008c0e040978af6001c1a18c97275e025a0e0c3430af64f0404bc3430af6001c04b86091e9200b415e88490fe5025e00680230e1615ec0038343048a092c4dc81c11d3e1f642c6859127f6025a0e0c57b000e0d0c12589b9048a1c2c02389f304be) (q (ReplayFast.packedGroup 6 0x1c9c2e78198837b06ac24d8aab1576064c55f8171157a273c76881b11b9e1c9c44c838b0702173c55a8a7d154e4f2454341b183262afc0978aba8357064c55f8171157a168453e859f057602965558171157a064c55f86fb016606ac2d08a7d019a273c76880a50362388c0cc41b1816606ac0c98abf02e22af42d08a7d019a02944e78abb0d4e33740cc40a5939e2aec0c98abf02e22af455a80a527521a9c8cc41ab95562aec0c98abf02e22af40d58ab5025e22620d5c0b309362aac55d8193157e05c455e92f9150e0edc4e780cd14fa0e2c3bc8d57154e1e9c41693f9292a2ae2098c0cf0f6204c20d4c8af0239065e0cb82e72365066697c8a8680bf06bc0ab805e8327011c0c986411525064e0c9869b0ed9064e5558abb035e29f49558ab6831b19240d74183804e014a0b8c17115762aac55b8183157e12ec948838d012e06ba0c1cab7157615ec555800d008e06bc9558a7d00462234549417195562aec382857b001a273c90387ad0ffa11eca748433156a175cb238abb155611fc55f812f89762ada094c3e50015023e01383e50016182401783ed04ee04a2017c3e5005d00561f2801480c703a46658ed8802b0fac5cb83db0cc6002c00a802711a2018c2a9955b206a58cc11840638a7218ec42790350462006643f9632802f0f8c171401580160fac01583db07da018c991810f2c6654e49af86ed0dbe154c29c87cb002e005400c8411113e133c047410f801a05f2031c00b1cd60fac013860880bf17247c8402787ca009a025c50d025d009e005805f01fe012c01380070a6e008c7e494870e92188a013c5370bea17542eb85d907da0f1c0098b95004e23746c2404b80be03fc00385370096018c385866d116e085c0b84063a5c6017c07f853722ee008c3f582d68097017c07f802300c614dc2e094c1078e012c3908663062a09dc5a640638e160fac2a9959280bf018c29b805f0b82520c023802f1402035c1ca405f8046024c02f850e80c7063411785e700c6063429b8193021e060c8bb8394832700342f38063147e28ec0c98238831b00340c68a3f0b4a1bac1f585e700c600344f5800b0a06321c3e48a3b0327083c1d287ad0ffa4dbc51b418d801a27ac384853707d61d4c28196650362004c1e341838a6e1df400a83c682f71d6c868415587e6002a0a9c00d051505365af878a8297474c86841298fae40d2093c04d017d04961228dc51d9e00cc79e411582ae084443840eb8126068206dc2912dc5034632a88a0813f011c0d7406397d2003450040518cb64302005c00b049e0664028400b801601441f590cb00c6439c239809e80c703440318f4d00a2036c0bd83eb023a014c6508bc081b7034402883eb00c63d3458540d180a20fac865800b1f3611e404fc66d21d90146028817b201a0f6c5e0405182f63bfc8748ff306361d7c3898521201a3aa486b400b80163e6c04f90e900c604d40bd8ff3201a014485480d11b2e43b2068c52100c605ec77f82290ec62074a1c8461213501460058f9b013e03440288063026a19c487681552176011c5cc86a3256e43aa068c17b1b65027e04f83eb219605ec7f98ca10306357c876409f82f63bfc0058f9b07d6432c01c866f21da3fcc4b287bd0ece027c85d96b9106634dc4c58f5d20fe036c14c8dbf011a034204fc17b1dfe432c01c90eb23d642ea005c17b1dfe002c0ba90a90cf205ec77f90e91fe6027c0758956813f05ec1ed8db2801705ec77f8ff3022a43b404f800b21d1027e094806302f63bfc01a809f0e7e052c093909b024a29b4314822101b632842a6832f0a2e0c043e0828d12d104a608a90ed1fe605ec77f800b21d214bc29990eb2196077c904411582f619c46508a6c813f1ee43b1817b1dfe3fcc04f831b0319027e4b290ca80c743940bd8eff032643b43098ff3006e14ac0318f9b025211c404f875d0eca1d8c3ed8741103a11640a6905b0912069425c869d099a439a04fc0631f363fcc0c990ed02f6262404f900c80c705ec77f8ff3035243a418d81a921d2064c87690e502f63bfc3b287bb00c612048654063822a064c0d490ed00c6426c0bd900d1fe6530487590bb274a1a8c1584115832606a487490ed1fe614ac0bd8eff2152054c11490cb0ebe1c4c3618114835343940c990ed07d6432c236817b035219e465041a9944a432a04fc3eb013d064e338817b1942064c0ccc3eb1781064e0bd8ff3194243a40a990cb07b6435c0bd8eff006e4a520c1c6710cda060a0c6c3eb21d1060e0a990ca82f7024c1fa83ed2196006c127815300a62c1c67d415385e22b547f9412f839e06ba04fd0ed21ca0fd477f90cb0a5219e404f90a8822b0f6c86b406b97660c4a01fc00d000a011c04686b50d7a167ca92806b08660fc4221896d007e154c379812f1866052408a81d0825f00344918b46822b17342e780890fa62eac60a92ab184500fe03583f1007d01ae34d872100d503deb71834480d7024c08e800d000a011c73a8fc91246023435a896d01261af42a986f306020c34246826f068900160358005007f001c2654005808e00fc07b8f6b00d63dcc08a80050a6e5304a2683db29063e4475b8f3b11b232fc7b78f4b05364dcc05640058d7a00fc07b8f7500d63dcc28e869d1eda04bc7b8861308da18bc1e184c710520014244962c825f03dc01f8f6d00d6) (ReplayFast.packedGroup 6 0x1ff41178cd9121e462c164809301ce04748588ef50056547c85140b3995a02540118031068e313c63e87c70a8e00a423380b2818f5a2401840b39f7e243c5374095806202cc66c809d012a23dc22340b3812a02742f3890e812b024c006809d086600c48178095001e024c9af821101e200c46568581014a003466c898d002a0fdc1e483d319a629e43648c7d068e1a9499f4095806232b4006809d19ae160466c809308662f840d78acd1b961ea43f4800f002a0fdc1e4929119a64cfc63e8095002d003e338800e81471104005409d995a2f84245804719b60e2c53740959b76313a031c5471f7d00c6052801b00622e04656834b00c6313c0468cd7195a481c3d6873b0f521d1c77a820906a631f40b281770286027451b80951c86041c25680b3039d0276006801f0d8207dc78340958306243c2338446811b133c00b8f0280c7335c90387a90e8e3bd4052804700c60d4c33a8c7c806332b45c080a500fa28dc66b800d19b2007c0448075131a0d2c0de87ab104200c4281810d0ade15dc3578433205e536c9d98873035e4cf423f8c4f19b612b432089a480632e04052807d146e003466c81bd0f4a48a41a58089057e335c03a822d1e3a4b6466484432b06536c9d98873035e4cf4627803119b5018e38681571d79008e00f802280ab338451c843b19bd014e06780c7069d00feae78f048027004c00e823f114100be0138053003f003400f803f0532007c006809d00aa071c1ee8443005e082c049808d01fe0d7c35b80470d62001c03188c9101a09d41d184691bde241c320809501b60bea04ac19909b6414c88b81cd1e19018e00f800d0c720d7a02ac02f003e082c049800d07ee0154003835f0d6e1ac42d8854f1195015600f800d007f14d41f48094803f0274049800d003e0f9405185372ae6052410582771a3a0234a6083c72776093418a80132646092424b85070505007e04e801f0866082c0498277001a028c78a95f31a3a00fc02a82471d8e018a02ac09d051e052201fc09d007e0344105809304ee04ec00680a31a3a0a6407f8553171a19540a494df0492118402a801d28c64e0c0a68663170105362e5880706463d42068c093013a007c1ee803f001a028caf980da803f082c049809d027600340518d1d07ee007c1eb928d00260074068401f827600341058093013a09dc1fb87391d8e028c68e82311e2a0f5c00e801f171a518c13492711996053209dc00d01463c5401f809d0416024c04681f104ee04ec11482211d8e2e345a68379168d08a61c3820b01260034a9c95cb07ed088604e803f0146024c1058277001a57cc1e9809d070e082c09d809301e2167c92e850f29b6140c433833905e6116c1fe413b870e082c049808d001a321cae58fe507ed028e34d803f8416027400685c1007e04ea04ec229013a082c0468671044208e40518dbb1bda25b41c1818c8147088400689231f92001c11c8229012619c4007834304161ad4347868d108214dc051838308ba241c7958ee51c6d028e114809d041636ea04ec00d04423f2400382390452024c338800f0416023404e803101461ad43468841204a241c28c8537047a0f7407f848d1e22433c781806106d108f604983f70e7257940308b808147028c1144239808e08a66688221811a0dac20e420b8e423344003820b0a1616341b9420b8d36003418c4201ac1e0b9ca63823d22fe1a5c2d741fb8652246409683b883ef47cc5f041f1812611949d941ef908e4f1c16341e788760d940ee88de83130624368824282a71acc26441159e6a186c7b340fda4e211846dc40ed80560fda037c987286d0006000867903e500060268007038a19c400080c3005601bc07688751f8e04d40f3406f800219c400380c30ab2003c0e281b902a613dc33c81bf009a050c1a1811500ba222c0af806d0bba140c53a8ba309fe2df2000c00106aa0d5c0a9867109ee050c1a180a50c6a31fc05e8c40800306e40df83ff0ce219e40a981f5005614ec06384f70cee01346b08007038a07c43958001288621c40f7953f00de0f5c07e862323661dca0f7c00707a2109c57780fb051207bc0fb41f1837206fc1ff86710cf2054c0fa802b0a76031c3328677009a358400381c507ee11240fd814f0f6223940f8886f083e25ea0f8caef08621cdc0f841fb83ea19e40dc81bf07fe0a640a9867109ee071410041f79f8615745a641f5809a086c06a81ad06a635520a9c153109507ce41e802d0c1107be4bd8f8083cf018462741e5974a2ebc1c08ba6808b00e40228ec8836b06d427a83c483c317745f541ab869606aa0efc0131a8d07461ce925e839b096c2b141cb807218520c9c4f90325054e0668152839301140f341c3804a155a0dec703096d06ce05c81ff036506c6152862a8357081c4364199868636820c9c50510f905c60f982ca825f1fec1bd40a583262afc55d8aab014a06bca0083a8814b2aec0b880a5033252ba052c193157e2aac097838b14fa02941c08aa705022a1c0d8849b157605c455e8885111253d40b48293139d06660c98abf155604bc1c58a7d02e23b4410880f1019a12d2097c1b1014a09e45558abb03262afc0b88abd27de373c98687a7139e52bc3bd821101e212d405980cd14fa168415740a59576064c55f812f037a08440d580a509362aac55d8171157a226455a80f1096a)))) (q (q (ReplayFast.packedGroup 6 0x345054111801a2852087c00d141d03c60068a1281db003452940dd801a288a06dc00d147503660068a1081a7003450d40cd801a2762065c00d13ed02c600689dc812b00344e34093801a276a043c00d14ad01e60068a3c80b70034224404b801a28b2014c00d1401007e0068a5480330034519400f947e00360258093023a003410880cd003d003600c8093001e006433c801900f2006433c805b00320d64014802f0096140c197808703da1dac816800c810f00a404385031e3a03b202dc0190cf2006402d8079810e00a41a985030e7203b202dc04b0126536c00c83590e36021c014805b00f2066c33c8ec280f30064017804b0e0e01e47e781d52a861a34b1888ea80f3227ca13405b821e01e200fc019005e01e4049804b003d00a644a80190686576c5c2400d801a4e7c2b8401fa9b64ecc0d488090ae9006608c801900520f7c04a804b06fe016c00f9086812b04dc02d801f1ea5016e049804b023a006404a802900960f7c03c85752a72016c33683eb015203640268daa812b084400c809300f2012c996857480b70064014866d233e1fcc330809500b62cca04ac09300960c547cc95032a0e047a02fd0a31fda097477c40298052198c00c81af16662e145b892ab012900a6014866300f2003407882308053084408840198032024c0148391096100a604380cd0032017c05840198126012c08e802b15a2024c025802901b605bc0bb877f01a6037400c8c87084a3c7490787d1019608620bbc02901d1006602580192b06190c2a9416f805204de26c807881b700a403c84d901d21dfc01480d30aee15bc049804b01ba321c9478eab0031034e02582eb1e86078c418405f80be007c3e3870700f2012c08c834509b21954a6180d301e2064c64385931196036c33d405f866e017c00f87c681a7530c049804b06760cfc0b7813701a505b6338801482c71c2c45d416180e250aa0adc5850f661edc3df8817080247946f2415381ee2e1a097c147013d048e038857882431a64a6340ed8126012c07640e781ce2c3208bc04d2abd0446049804b024103fe363908703c1013e038801f009d03e61fa83f301ef01c430440b780e24cba055c0710b81028e07180ab02b61e1c18e884680e3028c2fc802300e210cc003802f042e2302051c071086623d2038c0a302aa04a40058071005e180413b4097a1ea433c781803921b226f486740718016180401787d700462ccc0058601005e1f5c00689eb0016180401787d7170a002c300802f0fae2dfc300802f0fae01c400685e701f202dc4bc809701ed03e610682a7275206542e2812f171101c601180f9005e03fc68b83e107b6105403883d6821b0f7400540ff87c2008c07c8ce307a20f6c1ef83dd005e043427080ff01f62332086c02f1c3d03fe01783db082a0f7c1ee802309c21ce49e687d72d322d3207cc007005e16cc38485ad07b603e42eb83e1082a01c444988fd0f3d03e61ed802f251a0f8420a40f7a14a42bc4de90a281df289c519834713ad013e21981a107b6013a075c0eb0015039e57d834714c103260b081630e310316155875881871b7442b40878126012c08e40798096002a036c6d3079d012e00f80c3057a012c0618111019a01b408b80e7012610cc7c980a51dee05d403c404b81860334036874301fe19c40254079810e03ba025c0c3066e01b421980c501fe012c376810d0186007c0368093001a0d14a61889f01920ad474580f6809703fc32e80c3066e01b407f81570c7218fc383810d003e10cc03c82b50d161a343478153009605dc1a280c5818a11ec07c404b9bc6012a08cc0930721043604982770cda03fe023801f0ed903260b7816c8187030c02380c900da03fc04481af18aa4aac5db40f982ae3e44077c10d18c103260368c40818b011c07c40c380da031406480ef18aa0d0c0368433001a0294120849b09622f5c65a865504762b9c0618c1281df01b462c806d18aa03241c5843317a103260368bb6818b01b421980c48187007c04980ef103220dc3338487023101b61f8806c811b324c5f3406d8306024c03686c1002e133c1ee82990a7d01b60cc809301fe0f740ce808d030606340e680c30222084410e812300da3f1c064406d80da123c5c540c9830606340468123039a03240888211043a22cc53c885303ae16a45c541238866003409141cd812608da0cec19d21f502360c1809301fe0f740468017099e088c87a4199830633420c6c18307ca024c00680ff0a0609c40cc85c10319066600682f8831b43ec783904d039a434a0c1c01f008e1dc2091cfab0532048a0bbc297275905962a9886e829b008c378414981c6237a09dcd6908c20c32093c1c90455046e08d87850591043654c814715e1039e093860e808301047bd40db843a15342bb884100463202068c5ed0061033e003889d03d1031e01782b880c7150c28f403180c600c41ab8c4e8167011c0c6408980c6025414c8031146e022404982bf0166011c2c083570e1a055c16d8722816700c404a802300c656941ab8017099e1c3424a4063814a32b404a80230062081c66b8705018e02cc91487a5231e0e9c1a38c4f18fa1f1c03140c799ae02540188c1b0112031c23d8433045e243a063c031068e313c63e8581267502ce063822d25b233246568cd7012a008c018824f0166481c23d87ad0866) (q (ReplayFast.packedGroup 6 0x11dc04f403b84ee1f5c0a94011802a1052003c03b009632cc04a801100160f940898cab041a001c3fd85c524ee01d43fa922901e6304c96c822d082a0d5c6204011807602846098cb3196a1c040258095041a13a43fd88010b8a160403681db021601d4a28804b014a32cc04a8cb50e02083427487fb0b8a00ec400806d03b6042c03b8075021202640198581195e1fe43c987e90fea093c050896f12e631d4327933f12320f2409587190ede076409e82330c2e0d0c00a83f700b6103c008403b8162012c659820d012a00ec65592770b8a1fec003c04b1966025410692c506f6138c65a8cb7095a001c2dd868d100500ee0258cb3012a0434659804b014a044c65a80a118260254058820d22f20fe496280270ff21fec0ed81dd01c2037c3a385c502fe05e40838caf096203a401d804b196602544b78973009200c465b8493028a0d9465881af0e2a048475c923a80db01b4128809c80db0284609840f06ea093c0528caf02ce012c659820d196a094496287f90fd21fd43a6873d0f3202844b7897318ea246499f864f02a2236c07080df027a04b430b8031002205e40838365007611ac09784710e2a01b465b4011996632d4380896f12e6012c03d8719002201243c887c5196e0b941e68545027d02861288cb5009632cc4b78973014a026e2e780e3072e083496280272c0a2b9cb03808d0fea200403b807b245249444238587013602cc0c580a10e5902ce0a881051b8e03243b740a181c6061c0c281ee812b363c089823880c70d5411a867f0129015e11f81130ae9012602380490e0e00140c040498cda001402487070d8a001c02b867104ee1f5c5c38641008e1a3c736917d1afd015e02b8811288201240188641008e40940ab80a080af0fcc31f8639039e015c07540498092190405940498c7218fc06780570092073c2e384ad00621904023806314b6065454d8a83152a07fc071843915321c04a52814919ba4e44367841b0a361c42031c6390c7e033c02b8049039e19040238063019a2bcc56f8aed08722bc43208047019a229c45180db031e2ba2031c64101a607f431c863f019e015c02481cf095a19040be806318da3024271839701c61fec2e28c490212042c1e58705034e05cc8de40638c7e18e406781cf0c82015c01880470092171c3168063049e05f40fe8147095a1a7405a87011f5a1c9c0f3825b0fc202e428884f11a4102d60fe8147095a3174603879505aa311c21f839703121cd43d287df103e3764085959d08fa4bfc0d380b509ca05cc0ad8418831348a43f287ed24a209e4a4a8c6b031231a2031c63f0c72073c320805702fa00c40a380490b8e12b4316806316a606ac623406383fa051c27187011f5a079c3fa87e100f601f49148b3d00c6211a067c6b31021001e31c863f00ae033c003418f808e0d745e840fda4ea03f2003c071000d060e1aa820082e301c415e40c38dda030a0b2c01d03bd047e0389634823701c4303411580e24dc2080c1e302e103ce038896a81cf01c482540dbac0a03ca06bc25308a5003e161800e8163194402540ad84c202b2057c005015d027e29391d703d64c1204ec05b0015025611a81ba81270e5c18f83210235023621d96952d51009e21d9696800b008c055808d008e008c06b8005004e027c01884bd25563d8405c804a804f011c01180d7011a088c0178f55126200bc390818f18a90016023802301ae01c4491808d005e071c00286b50d76009c12686f30126025401880e701723d647b3811508da05947af4095812601c4017849b0046248c35a824d038e1bcc0138047000a12b406b808d0d3a025411c800b09c61fdc3fd874f0b8a027405c81b31eb218dc7b3409d805e297457b834911222b2204ac4ad011a011c9488389035d024e0238071005e008c49186b5049a071c3798005011a07c404e809501620d1c049409d81b64aac025408d808e008c038802f0b3e2fa456d808d0306080c11f800b15ce0fc41f983dd023e092413587d7166502360118071047e008c5f38023013a008c0388be9008e2b6c0ff859f0d9e1b5c380800b07ba0fcc1f883e5014a00bc0a384bd03ce096c080808d237a38fc0b98598811b011c0118adb034e008c046425ba3f6076c2ff42599e1e1f02089c441022507d633c86711291072621989d480db168403640bb872e038c05d411381ee15fc33c811280e70b34313404180e607240204163808e035a07ac0f521a5001e0038162801b00340fa40ef801a03ba12bc00d0ad90156006805484a300343554201800e0802126c00706e50926006829e848f001c59041c1800e07020fcc00d03f1086e006821a815f00340574245800e095a121c00d0a25042600681088483003426a41ad801a06b211fc00d0e8908f60038eea8273003409c4239801a419a11bc00705d908be00388e4845300347354223801a1b32110c00d0fc50876006891e843300345bb4217801a27c2108c00d0655068600681a0841700341d64207801a40d20f8c00d13a507b6006837c83d300344e041e1801a3a020ebc00d0fdd07560068e68839f001c43f41cd801a347a0d4c0071009035600680d481af003406b419d801a285a0ccc00d1441065600689ca832700344f5418d801a28220c1c00d140905de00689fe82df00344fe4137801a28aa08fc00d13f104760068a0c8233) (ReplayFast.packedGroup 6 0x1fe017800d001617a47a7822b0eca1d7c3dd87132492240c275405d8052005c020802f001a434492487bd0ece2144860404b87ee00a60b6800b07b600bc006802b00523c1475a8ec918563bec7848031001205740258ebd1dfa11c42be8f00805300bc015800b07b600a400b8f391ff2040c02e402987aa00ac005807f1e723d8c7ad82fd0052257c18d407f8016040c03f8ff900bb00a402e407f8016040c1ea800d0556092c86d90fd1f42016441a807f0eca1cc406081470111012e75e8f031d92012c75a409580de002a008c011039101560088054810f00445c34081802207da03cc01117d1003e008800e80ef004431a407180222f5a037c011034101b6008820680d300441cf405f8022021a02ec01100f1016e0088c82809f004463840438022307a01fc01118ad00f60088cc68073004468040378022323a01ac011195100b67948fee8053013c00ec5e90019006e0088228802b004402d4003800a0fac336801b002a54140e280031fee3ff47f684730061005614c801b00160f7c00283eb0cda00540068ec91ffa3fb47f780950072492402c91cd0f661edc27885850e1e205c1e68ff109da10e40eb86c71fee11cc076401b800a003400583df07d600240928ec91fda3ce492487bd0e6620e47ee82bd00163ce47f6800d1fde1ab45ad8ff0802b0a642ef800d0a4e0a6400a801b049e08943af871307c2002c13e90c71bbe0fd48684003809a0074a82821b03c203540d6821d008e421c07f80a9060e040411e83850005007600b804d2af2095c15a81b900520074005802d045e03ec09a8133029e1a0c03786d5006210a4258806107c211d2016c01102725a2400d81d304610076008805b009a00a4117814f026604d41f98031003a018436a8475096100a6008804d008e18d400381b9037e02940a1845100ba04c41df815f035209b407480bc803b06fc026806922a22c040e8842100de3424747878e802f005c1f6801d04ca2e3c1f0802f001a00a41558a9f28163d6c12a8f468053005c1d983ed003a2e3c1f0802f001a1d6c7ac90d1218e00f4a0f8154803b00bc0364017805e01b4004c849002e2124006801d0012177c78483eb21fa092c09440098ce20044006866d0fae09dc5c3802907ca0022014c0110cda1f5c13b8b87001a00a4004c00b001200fa014c00d0cda1f5c4aa800d1c421d7c38985270cda434475483dd218d007600888490ce600342938eb51ece19b433882fd1ec609dc1138b870bd2002c1f28da91eb1005e00a801700160fac006801d0bd23d8c37a82bd0051007600882bd17d1005e1f28015801a005400b90cf0d423be401b862d003a3d6454f930509ea3a4200ec6c700620184036813b18b1005e00a8ef9001a005c7ac91d70eba1c3c00e801107ba016c863840f07e2052a00ec00d002a3be400b8f5923ae1d9439880c521922a7c0058839018241ec0d280111eb23be4005824b21a2002402f815707be056418185b8802f00dc0068523038a075ca8290c9053216141158761102e491485a4015802a005c0e29505053209f200bc84904f90056018801508e620ec13e4015808a0034291862d009a00c42398061026a030c00a822b0ec2205c2ee86c71bca4384054806d03f242b4450826d11f1005600682a9217d00360068f07005a0034783801b049e0f8486e8ffb1b5a01c2006c075001a00547fd8081006e3cc487d801721ba15041bb851f0c8e0f94869401780ea00347fd8f3107b6005a00ac00d00ea3cc40158014802f2b5486940018002013414c940f210d00361f590d3007219b487f852907821ef43b380151ff60974858800d1eca139c861400d9ff6005c00682991d35005e00b801d0cf243ea00ec03521a63fec00e8f2d15a900d600e8ffb07d63cc404090fb1f463c1c01a882307ca1d743b2875f00161c3c39487131c360aca00bcfa3003a3c1c85881751ff6010c87d84d7015a43741ed801d002e3c1a021c01d1e0e3e8c0ba866d21fe508402c83df21b900761fa8fa307da434c021801d1ff643ec00d824f0f7a1d9c411407187da434a016c3f521f500768698fa30086472487f866d21f6391c1e040178eca1eec6c490d2802b434c56a8ffa80231c2c00886790236175c00a8343041601dc0388848802b01dc0b84011802a025c00b829907e2004403b8071013217642e9802d003a29aa00bc01507e2025c03b801700e21f5c15e8b3281331c2c08d409787e6005607b83f5002a0044089857b253d02567fd8feb0d463ff2048c24303da05bc1c0817680ef15ec0f94069815207e41108069084204c2016c091002f02dc016801680db00040268256802f025408980f929d60d0c05b843300e2005c2d58ed517c5005e03888490afe005c0038095022603e4a75834300ee04940388f4f022a1be408f80b70866093c2f38bdf00522f9c07a8beb01ca067c3ce806d10363fc204ac11301f201dc09280170bb2093c03885e7053217ac15b8285081203d40368fed09063fc2036c75b1eb225fc8644017816e0f9400b806d068602dc21980710c8a044c2d580c717c5005e05b83dd00da15fc00b86710245005e2f3857f01f2093c00b85e70afe03e4073824f012a025c9928454812b12b4036834302c209147d84017899e005c04b407b8092066a03bc3e5016d01b6089857f015e0554a75404b8d42))) (q (ReplayFast.packedGroup 6 0x4ad2008c0110015005e0078037003200d4181802f060a12a400081270eca1eec020803904b20fc41ef800b001a121477c90c7002e40fa01cc035006e0c0c18280390bda01ac01d89690c5200ec00383510a061544699403b865e005201cc0010032262c4818006806f0d5c01ac00f006a006413b80338cda00ca01ac019000e000c3eb400da4920032016d0c703b240fa00ac503000f001c0008049010e003c5c2819317122ccc016950101d206bc00a8b670fb900560528197002900b6003802d010d00560368b8511a60052019c009062900b60c9869f170900a61ab800e803f001c0078c1b183a00b4021918b0ff21e4c3f480490052007c5a18357003216042a38273045a00cc5428a8902d6193c0c8832d04262a2a019c04309321a7a016c049003e2d0c08880f100520d6c0528c1b01b2068c3fc87e90f26003c2a3811d068e07ea014cc21021e010c607800708760e045e8401f849e010c003810f1686307434f834b0149000e00183eb0cda007c068401781ae021a00ac087119e064c04d8b428013006400480150006000413b87d7010e00cc005801707ca0f74016875b2b8e3be200bc00300121f5c13b8ec9002a021c019800b07ca0f747f696b11fdd00260048003000200bc3388017001a3ff47fb92d50032008476483e51fda0114239851109ea0f0a00ac0190006000400a8ff9002e1f5c1f2817a802b001400180210fae00a2004c005001a000c00c803507ca1c941ee80091fde3fe47648fed1e72016427287b30e1e00544074035803200140018021001600ec3eb803300533fe4004802b005100ce002801c803f118400f4031803209da013c30b001d007e188800e80370c54007c00f0061004e00c8274801f00045db801f001e046402481990036310400282b5050206741c085bc801f00cc024802718aa00fc00d8c41041e53d440087af003e373c269800f18160e045ff8a83037a0d1c59e8bfd000a19541a181c30476091c15e400f804e315401f801b1882083ca7a88010f5e134c1a18dcf006601240028013006e0ad41408fb5001e0d1c1c08c288027009c62a803f0036310410794f510021ebc2698dcf00660124002801301060d2c7da40138686560414083450dca070c0098247057500ce01e8c4118aa009c01f80cd1b9e007c56f80050071009e01e81af008e06da00fcc55003e12ec01e803f0036310401a80e3041e173c9b280270e5e2b9c04687f50066146c91481b124a100d601a80cc803f00fc01e801b18aa31041078c67261a034ca7a87f5245220042e7872720421c0466e8149242a494442380331b3a0d841b180bb003e05cc1a6879b1b8d00f662a84bd007a3154101803f003653d40d2800118824c343ce80490432250c4a08169187900f66018c4118aa00fc25e81a5000a00f402580490331012e6208c55040600fc00d84bd29ea20043d78dc2807b373c03d8039ab0a1daa01bc2351cde002a01ac0470331007e2e780e3072e024c051401982aa001400c82bd0002015a00cc3f3001601bc1f083f300aa029400c801f046e07340ea8007068e006c029893101ba10ec02d401f80ca022c225806c803301d4052800709363c5c024807680030a6400c80ab1092421c14c81e1009a00c4000884900560214843800d053200d400f814105520b847f6401f82021874053801f09f603f414a4035810a003426082a9097d00064249087014e0a640008035022e00c40f48060806b000401a80d08003421c4248299000207a401b400190920134000813b288500de006801905320204042800d155a0aa497040358056212200ac40f0029009623c803080070fd41f88002803f040430e8d970a0203f4012821f1021006600288490532058a007c019000a011c0078039198a1c0c1a58347174231bc64685810306195499d8ca70382309c5fd92f724564f3a007c019001e007c6208047068600f421d8069040a0014006803516fa462c90a8c19006e01c45e94035808e00f421d8981130a160499d809b1831007e023800f11f2006401e843b000a0034620918b0ff6171400f807117b9003e1a58347068600d432a800e806b011c642401fa5721fc415e400f8032003c00f8047006a250c4a08b570b02018c04d8c0a806b0064102870509d220043d787fb0b8a2f44002800d008e012c01a92f727020ab4083807523be16040c194511821012e00280470382239c474803701362d1201bc16500a60af201ac01917a2011c4868b3b121216040c1933b0136079200fc005008e021c02780370306195401a81c111da01e200cc005001a011c02f801f00320144076804b086608442f4805d01de0d2c32a80cb033216041ba818303820444a6a8137031a09ec842405d8866019c23f83eb07ea19b400182cf2145012e0238019003e012c23d400f808e003a028c047003e017c3808019068609043d687fd0412003c962404b808e007c002801901de2f441a58655019606640e08183012100a60148005001a002c04385e91ff24344028875a805309dc010c05d001600bc00680291fda3fe42f4804524921ed438984eb00960174005802f001a00a47f68ec91ff217a40e58fcb008a49243d98789049e0eac91a8317081654647fa928d0f463aac207859b0042040c79c94691fee06d40fa405d805200bc00680170082017403f82a90429) (q (ReplayFast.packedGroup 3 0x9c01b8007005e00d40a6808b001e007c0198038802300543388010802b00ac05f401380260052008c021005a0094008401f80e6007a01cc2bf1089003e143800e806f2ca40074035a572003a019c2e9001d00360068ff8805f18ec007402d801a3fb2010c00d1ef1005e0068ec880233ff4006c009002200340134011801a002400786710625003600683eb011e003400c83eb07ca0082006c00f001a005c1ef83f127ee0252006c019001a000413e8902801b005c01a800d07e20f7c008400d800200cc182802f095208943b287bb0eba467400b803504ce00641818041057e0f7c006802c806700cc01ac0070032) (ReplayFast.packedGroup 2 0x600041f880110015000e00c8017001a000c0008009000a00740038263002601f40074009801201e2009c00914f500460048056801f002410b40038052000c01840098012000c33c8009801200440098023056a005433195790036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35116 : (runProg 6 (evenMask 217) (s35116,get4 s35116 0) p35116).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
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
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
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
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h26 h38 h76 h82 h88 h94 h96 h100 h102 h108 h112 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u100 Z2276 100) 108) 124)
  have u106 := (R u124 (R u108 (R u100 Z2282 100) 108) 124)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35116 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3764,(R (R Z7227 u82 82) u94 94),(R u1 Z3 1)⟩,⟨(R u15 Z761 15),(R (R Z4790 u38 38) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1896 u38 38),(R (R Z5420 u26 26) u96 96),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2897,(R (R Z6372 u24 24) u88 88),Z2897,Z2897⟩⟩,⟨⟨(R Z164 u36 36),(R Z4072 u76 76),(R (R Z7405 u24 24) u88 88),(R Z164 u36 36)⟩,⟨Z1051,(R Z4949 u76 76),Z1051,Z1051⟩,⟨Z2204,(R (R (R Z5621 u38 38) u102 102) u112 112),Z2204,Z2204⟩,⟨(R u63 Z3127 63),Z6622,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z354,Z4296,Z7590,Z354⟩,⟨Z1287,(R Z5131 u106 106),Z1287,Z1287⟩,⟨(R u113 Z2529 113),(R Z5870 u112 112),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3272 63),(R (R Z6800 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4549 u96 96),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1504,(R (R (R Z5278 u38 38) u102 102) u106 106),Z1504,Z1504⟩,⟨(R u124 (R u100 Z2693 100) 124),Z6148,(R u124 (R u100 Z2693 100) 124),(R u124 (R u100 Z2693 100) 124)⟩,⟨Z3539,(R Z7049 u82 82),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3829,(R Z7275 u82 82),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4825 u26 26),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2007,(R (R Z5480 u38 38) u102 102),Z2007,Z2007⟩,⟨(R u113 Z2952 113),Z6416,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z213 1),Z4128,(R (R (R Z7501 u24 24) u88 88) u94 94),(R u1 Z213 1)⟩,⟨Z1084,(R (R Z4984 u76 76) u106 106),Z1084,Z1084⟩,⟨Z2331,(R (R Z5679 u38 38) u102 102),Z2331,Z2331⟩,⟨Z3194,Z6672,Z3194,Z3194⟩⟩,⟨⟨(R Z404 u88 88),Z4360,(R Z7698 u94 94),(R Z404 u88 88)⟩,⟨Z1351,(R Z5173 u106 106),Z1351,Z1351⟩,⟨(R u49 Z2545 49),(R Z5986 u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3341,Z6863,Z3341,Z3341⟩⟩,⟨⟨(R u79 Z659 79),(R Z4628 u107 107),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1628 u24 24),(R Z5309 u112 112),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2768,(R Z6198 u82 82),Z2768,Z2768⟩,⟨Z3591,(R (R Z7092 u24 24) u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3878,(R (R Z7311 u24 24) u88 88),(R u1 Z43 1)⟩,⟨Z961,(R Z4876 u106 106),Z961,Z961⟩,⟨(R u100 Z2062 100),(R (R (R (R Z5533 u26 26) u38 38) u96 96) u102 102),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u124 Z3004 124),Z6488,(R u124 Z3004 124),(R u124 Z3004 124)⟩⟩,⟨⟨(R Z273 u38 38),Z4190,(R (R (R Z7519 u24 24) u88 88) u94 94),(R Z273 u38 38)⟩,⟨Z1141,(R (R (R Z5038 u76 76) u106 106) u112 112),Z1141,Z1141⟩,⟨Z2367,(R (R Z5740 u96 96) u107 107),Z2367,Z2367⟩,⟨(R Z3225 u94 94),Z6741,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z455,(R Z4417 u26 26),Z7750,Z455⟩,⟨Z1393,(R Z5211 u96 96),Z1393,Z1393⟩,⟨(R u49 Z2597 49),(R Z6036 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3418,(R Z6911 u82 82),Z3418,Z3418⟩⟩,⟨⟨Z710,(R Z4710 u112 112),Z710,Z710⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5339 u26 26),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2803 u102 102),Z6248,(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3644,Z7160,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4006 u96 96),Z7356,(R u65 Z115 65)⟩,⟨Z986,(R (R Z4917 u76 76) u112 112),Z986,Z986⟩,⟨(R (R Z2133 u106 106) u107 107),(R (R (R Z5568 u26 26) u106 106) u112 112),(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,⟨(R u124 (R u108 Z3105 108) 124),Z6568,(R u124 (R u108 Z3105 108) 124),(R u124 (R u108 Z3105 108) 124)⟩⟩,⟨⟨(R u15 Z305 15),Z4236,(R (R Z7542 u24 24) u88 88),(R u15 Z305 15)⟩,⟨Z1254,(R (R Z5093 u38 38) u102 102),Z1254,Z1254⟩,⟨(R Z2475 u44 44),(R (R (R Z5804 u38 38) u102 102) u107 107),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3251 127),Z6769,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4484,Z7819,(R u15 Z513 15)⟩,⟨Z1455,Z5244,Z1455,Z1455⟩,⟨(R Z2670 u36 36),Z6094,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3491,(R (R Z6955 u24 24) u88 88),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z742 79),Z4763,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R (R Z5383 u38 38) u102 102) u106 106),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u127 Z2850 127),Z6344,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3708,(R Z7195 u82 82),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3773,(R (R Z7241 u82 82) u94 94),(R u1 Z8 1)⟩,⟨(R u15 Z765 15),Z4798,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1920 u102 102),(R Z5428 u26 26),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2908 u88 88),(R (R Z6380 u24 24) u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u100 Z174 100),(R (R (R Z4087 u38 38) u76 76) u102 102),(R (R Z7410 u24 24) u88 88),(R u100 Z174 100)⟩,⟨Z1058,(R (R Z4960 u76 76) u107 107),Z1058,Z1058⟩,⟨Z2295,(R (R Z5639 u107 107) u112 112),Z2295,Z2295⟩,⟨(R u127 Z3151 127),Z6632,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z377 u24 24),Z4309,(R Z7640 u94 94),(R Z377 u24 24)⟩,⟨Z1330,(R (R (R Z5139 u38 38) u96 96) u102 102),Z1330,Z1330⟩,⟨(R u113 Z2533 113),Z5938,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3292 127),(R (R Z6805 u24 24) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4592 u38 38) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1514,(R (R Z5284 u38 38) u102 102),Z1514,Z1514⟩,⟨(R u49 Z2719 49),Z6168,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3553,Z7061,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3842,(R Z7287 u82 82),(R u65 Z30 65)⟩,⟨(R Z888 u26 26),(R Z4838 u96 96),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2024,(R Z5509 u26 26),Z2024,Z2024⟩,⟨(R u113 Z2958 113),Z6438,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4136 u26 26),(R (R Z7505 u24 24) u88 88),(R u65 Z227 65)⟩,⟨Z1094,(R (R Z4995 u76 76) u106 106),Z1094,Z1094⟩,⟨Z2345,Z5706,Z2345,Z2345⟩,⟨Z3198,Z6702,Z3198,Z3198⟩⟩,⟨⟨(R u1 Z415 1),(R Z4376 u26 26),(R Z7712 u94 94),(R u1 Z415 1)⟩,⟨Z1364,Z5191,Z1364,Z1364⟩,⟨(R u49 Z2549 49),Z5996,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3357,Z6870,Z3357,Z3357⟩⟩,⟨⟨Z685,Z4638,Z685,Z685⟩,⟨Z1659,(R (R Z5318 u38 38) u102 102),Z1659,Z1659⟩,⟨(R Z2778 u38 38),(R Z6206 u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3616,Z7108,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3883,(R (R Z7316 u24 24) u88 88),(R u65 Z63 65)⟩,⟨Z966,Z4882,Z966,Z966⟩,⟨(R (R Z2080 u102 102) u112 112),(R (R Z5539 u26 26) u96 96),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨Z3018,(R Z6512 u94 94),Z3018,Z3018⟩⟩,⟨⟨Z284,Z4204,(R (R Z7523 u24 24) u88 88),Z284⟩,⟨(R Z1154 u24 24),(R Z5062 u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z2397 u106 106) u112 112),(R (R (R Z5789 u38 38) u102 102) u106 106),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R Z3229 u94 94),(R (R (R Z6750 u24 24) u82 82) u88 88),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4434 u38 38) u102 102),Z7756,(R Z480 u26 26)⟩,⟨Z1402,(R Z5223 u26 26),Z1402,Z1402⟩,⟨(R u113 Z2621 113),Z6050,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3436,(R (R Z6932 u24 24) u88 88),Z3436,Z3436⟩⟩,⟨⟨Z719,(R Z4734 u76 76),Z719,Z719⟩,⟨Z1765,(R Z5348 u112 112),Z1765,Z1765⟩,⟨(R u63 Z2808 63),Z6288,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3663,Z7171,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4020,Z7375,(R u65 Z126 65)⟩,⟨Z1006,(R (R Z4926 u76 76) u96 96),Z1006,Z1006⟩,⟨Z2142,(R (R (R Z5573 u26 26) u107 107) u112 112),Z2142,Z2142⟩,⟨(R u124 (R u108 Z3109 108) 124),Z6578,(R u124 (R u108 Z3109 108) 124),(R u124 (R u108 Z3109 108) 124)⟩⟩,⟨⟨(R u15 Z320 15),Z4251,(R (R Z7549 u24 24) u88 88),(R u15 Z320 15)⟩,⟨Z1264,(R (R Z5104 u26 26) u96 96),Z1264,Z1264⟩,⟨(R Z2479 u44 44),(R (R Z5810 u38 38) u102 102),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3255 127),Z6775,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4502,Z7831,(R u15 Z524 15)⟩,⟨Z1471,(R Z5251 u106 106),Z1471,Z1471⟩,⟨(R u124 Z2678 124),(R Z6102 u82 82),(R u124 Z2678 124),(R u124 Z2678 124)⟩,⟨Z3498,Z6959,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z746 79),(R Z4773 u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1857 100),(R (R Z5387 u38 38) u102 102),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2871,(R (R Z6352 u24 24) u88 88),Z2871,Z2871⟩,⟨Z3719,(R (R (R Z7203 u24 24) u82 82) u88 88),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3799,(R Z7251 u82 82),(R u1 Z18 1)⟩,⟨(R u79 Z786 79),(R Z4807 u107 107),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1978,Z5453,Z1978,Z1978⟩,⟨Z2912,(R (R Z6392 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u100 Z183 100),(R (R Z4098 u76 76) u107 107),Z7446,(R u100 Z183 100)⟩,⟨Z1071,(R (R (R Z4968 u26 26) u76 76) u96 96),Z1071,Z1071⟩,⟨Z2312,(R (R (R Z5654 u38 38) u96 96) u102 102),Z2312,Z2312⟩,⟨(R u127 Z3162 127),Z6650,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z383,(R Z4316 u26 26),Z7656,Z383⟩,⟨(R Z1338 u82 82),(R Z5147 u96 96),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u113 Z2537 113),(R Z5962 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3319,(R Z6829 u94 94),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4602 u38 38) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5289,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2733 113),(R (R (R Z6177 u24 24) u82 82) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3560,(R (R Z7083 u24 24) u88 88),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z35,Z3849,(R Z7292 u82 82),Z35⟩,⟨Z940,(R (R Z4855 u96 96) u112 112),Z940,Z940⟩,⟨Z2029,(R (R Z5517 u26 26) u112 112),Z2029,Z2029⟩,⟨(R (R Z2987 u26 26) u60 60),Z6448,(R (R Z2987 u26 26) u60 60),(R (R Z2987 u26 26) u60 60)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4154 u38 38) u102 102),(R (R Z7510 u24 24) u88 88),(R u65 Z239 65)⟩,⟨Z1112,(R (R Z5009 u76 76) u96 96),Z1112,Z1112⟩,⟨Z2351,(R (R (R Z5720 u38 38) u96 96) u102 102),Z2351,Z2351⟩,⟨Z3208,Z6713,Z3208,Z3208⟩⟩,⟨⟨(R u65 Z437 65),(R Z4392 u26 26),(R Z7719 u94 94),(R u65 Z437 65)⟩,⟨Z1370,(R Z5197 u96 96),Z1370,Z1370⟩,⟨(R u113 Z2569 113),Z6016,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3378,Z6881,Z3378,Z3378⟩⟩,⟨⟨Z691,(R (R Z4660 u106 106) u112 112),Z691,Z691⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5327 u26 26),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2788,(R Z6220 u82 82),Z2788,Z2788⟩,⟨Z3620,Z7131,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3980,Z7324,(R u65 Z70 65)⟩,⟨Z972,(R Z4886 u106 106),Z972,Z972⟩,⟨Z2089,(R (R (R (R Z5553 u26 26) u38 38) u102 102) u107 107),Z2089,Z2089⟩,⟨(R u127 (R u124 Z3045 124) 127),Z6536,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨Z294,(R (R Z4218 u38 38) u102 102),(R (R Z7528 u24 24) u88 88),Z294⟩,⟨Z1171,Z5068,Z1171,Z1171⟩,⟨Z2401,(R (R Z5793 u38 38) u102 102),Z2401,Z2401⟩,⟨(R u63 Z3237 63),(R Z6755 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z502,Z4450,Z7766,Z502⟩,⟨Z1422,(R Z5230 u26 26),Z1422,Z1422⟩,⟨(R u113 Z2633 113),Z6064,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3456,Z6943,Z3456,Z3456⟩⟩,⟨⟨(R Z723 u94 94),(R Z4743 u76 76),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u100 Z1797 100),(R Z5359 u112 112),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u63 Z2826 63),Z6298,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3684,(R Z7179 u82 82),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4034 u112 112),Z7392,(R u65 Z130 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z4933 u76 76) u112 112),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2146,(R Z5585 u26 26),Z2146,Z2146⟩,⟨(R u124 (R u108 Z3113 108) 124),Z6594,(R u124 (R u108 Z3113 108) 124),(R u124 (R u108 Z3113 108) 124)⟩⟩,⟨⟨(R u79 Z335 79),Z4262,(R (R Z7554 u24 24) u88 88),(R u79 Z335 79)⟩,⟨Z1271,(R (R Z5111 u26 26) u112 112),Z1271,Z1271⟩,⟨(R u49 Z2514 49),(R Z5818 u106 106),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3259 127),Z6780,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R (R (R Z4518 u38 38) u96 96) u102 102),Z7850,(R (R Z562 u76 76) u107 107)⟩,⟨Z1493,(R (R (R Z5259 u38 38) u96 96) u102 102),Z1493,Z1493⟩,⟨(R u124 Z2682 124),(R (R Z6116 u24 24) u88 88),(R u124 Z2682 124),(R u124 Z2682 124)⟩,⟨Z3517,Z6976,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z750 79),Z4779,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u108 (R u100 Z1861 100) 108),(R (R Z5399 u106 106) u112 112),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R Z2882 u24 24),(R (R (R Z6358 u24 24) u88 88) u94 94),(R Z2882 u24 24),(R Z2882 u24 24)⟩,⟨Z3739,(R (R (R Z7207 u24 24) u82 82) u88 88),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3816,(R Z7256 u82 82),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4815 u26 26) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2001,(R Z5463 u96 96),Z2001,Z2001⟩,⟨(R u113 Z2940 113),(R (R Z6400 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4112 u76 76),(R (R Z7491 u24 24) u88 88),(R u1 Z199 1)⟩,⟨Z1076,(R (R (R Z4975 u26 26) u76 76) u112 112),Z1076,Z1076⟩,⟨Z2326,(R Z5662 u96 96),Z2326,Z2326⟩,⟨(R u127 Z3166 127),Z6662,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4344 u106 106),(R Z7690 u94 94),(R Z400 u88 88)⟩,⟨Z1343,(R (R Z5160 u38 38) u102 102),Z1343,Z1343⟩,⟨Z2541,(R (R Z5974 u24 24) u88 88),Z2541,Z2541⟩,⟨Z3325,Z6842,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4612 u38 38) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5297 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2744 113),(R Z6184 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3579,(R (R Z7087 u24 24) u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3868,(R (R Z7307 u24 24) u88 88),(R u1 Z39 1)⟩,⟨Z950,(R (R (R Z4870 u38 38) u102 102) u107 107),Z950,Z950⟩,⟨Z2040,(R (R Z5525 u26 26) u106 106),Z2040,Z2040⟩,⟨(R u124 Z2992 124),Z6466,(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨Z261,(R Z4174 u112 112),(R (R (R Z7514 u24 24) u88 88) u94 94),Z261⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R (R Z5024 u38 38) u76 76) u102 102),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2358,(R (R Z5733 u96 96) u106 106),Z2358,Z2358⟩,⟨Z3215,Z6721,Z3215,Z3215⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4406 u26 26) u112 112),Z7737,(R u65 Z447 65)⟩,⟨Z1388,Z5205,Z1388,Z1388⟩,⟨(R u113 Z2575 113),Z6028,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3395,(R (R (R Z6903 u24 24) u82 82) u88 88),Z3395,Z3395⟩⟩,⟨⟨Z702,(R Z4692 u107 107),Z702,Z702⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5333 u26 26) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2797,(R Z6230 u82 82),Z2797,Z2797⟩,⟨Z3637,Z7138,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3994 u26 26),(R Z7349 u94 94),(R u1 Z92 1)⟩,⟨Z979,(R Z4904 u76 76),Z979,Z979⟩,⟨Z2108,(R (R (R Z5558 u26 26) u38 38) u102 102),Z2108,Z2108⟩,⟨(R u127 Z3062 127),Z6556,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4226 u106 106),(R (R Z7535 u24 24) u88 88),(R Z298 u102 102)⟩,⟨(R Z1180 u88 88),(R Z5074 u26 26),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z5799 u38 38) u102 102) u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3247 63),(R Z6762 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4460,Z7778,(R (R Z509 u76 76) u106 106)⟩,⟨(R (R Z1441 u76 76) u96 96),(R Z5236 u96 96),(R (R Z1441 u76 76) u96 96),(R (R Z1441 u76 76) u96 96)⟩,⟨Z2645,Z6076,Z2645,Z2645⟩,⟨Z3465,(R (R Z6949 u24 24) u88 88),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z731 15),(R Z4754 u26 26),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u100 Z1845 100),(R (R Z5369 u96 96) u112 112),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u127 Z2841 127),Z6318,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3696,(R Z7185 u82 82),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z147,(R Z4058 u76 76),(R (R (R Z7400 u24 24) u88 88) u94 94),Z147⟩,⟨Z1023,(R Z4939 u76 76),Z1023,Z1023⟩,⟨Z2156,(R Z5605 u96 96),Z2156,Z2156⟩,⟨(R u124 (R u108 Z3117 108) 124),Z6604,(R u124 (R u108 Z3117 108) 124),(R u124 (R u108 Z3117 108) 124)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4278 u38 38) u102 102),(R (R Z7563 u24 24) u88 88),(R u79 Z344 79)⟩,⟨Z1282,(R (R Z5118 u38 38) u102 102),Z1282,Z1282⟩,⟨(R u113 Z2525 113),Z5836,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3264,(R (R Z6796 u24 24) u88 88),Z3264,Z3264⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4530 u96 96) u107 107),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1497 u94 94),(R (R Z5264 u96 96) u112 112),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u124 Z2688 124),Z6134,(R u124 Z2688 124),(R u124 Z2688 124)⟩,⟨Z3527,(R (R (R Z7039 u24 24) u82 82) u88 88),Z3527,Z3527⟩⟩,⟨⟨(R u79 Z757 79),Z4784,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1871,(R Z5412 u112 112),Z1871,Z1871⟩,⟨Z2886,(R (R Z6364 u24 24) u88 88),Z2886,Z2886⟩,⟨Z3760,(R (R (R Z7212 u24 24) u82 82) u88 88),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3765,(R Z7234 u82 82),(R u1 Z4 1)⟩,⟨(R u15 Z762 15),Z4791,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1912,(R (R (R Z5422 u26 26) u38 38) u102 102),Z1912,Z1912⟩,⟨Z2899,(R (R Z6374 u24 24) u88 88),Z2899,Z2899⟩⟩,⟨⟨(R Z165 u36 36),(R (R Z4078 u76 76) u96 96),(R (R Z7407 u24 24) u88 88),(R Z165 u36 36)⟩,⟨Z1052,(R (R Z4952 u26 26) u76 76),Z1052,Z1052⟩,⟨(R Z2211 u44 44),(R (R Z5622 u38 38) u102 102),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3128 63),Z6624,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z366,(R Z4298 u112 112),Z7593,Z366⟩,⟨Z1317,(R Z5134 u112 112),Z1317,Z1317⟩,⟨(R u113 Z2530 113),(R (R Z5898 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3273 63),(R (R Z6802 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z618,(R Z4550 u96 96),Z618,Z618⟩,⟨Z1508,(R (R Z5280 u38 38) u102 102),Z1508,Z1508⟩,⟨Z2700,Z6156,Z2700,Z2700⟩,⟨Z3540,(R Z7052 u82 82),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3830,(R Z7277 u82 82),(R u65 Z27 65)⟩,⟨(R Z885 u26 26),(R (R Z4829 u38 38) u102 102),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2013,(R Z5484 u112 112),Z2013,Z2013⟩,⟨(R u113 Z2953 113),Z6426,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4133 u26 26),(R (R Z7502 u24 24) u88 88),(R u65 Z221 65)⟩,⟨Z1085,(R (R Z4987 u76 76) u112 112),Z1085,Z1085⟩,⟨Z2342,(R (R Z5689 u106 106) u112 112),Z2342,Z2342⟩,⟨Z3195,Z6696,Z3195,Z3195⟩⟩,⟨⟨(R Z405 u88 88),Z4368,(R Z7701 u94 94),(R Z405 u88 88)⟩,⟨Z1355,(R (R Z5174 u106 106) u112 112),Z1355,Z1355⟩,⟨(R u49 Z2546 49),Z5990,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3351,Z6865,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z660 79),Z4632,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1629,Z5311,Z1629,Z1629⟩,⟨(R Z2774 u38 38),(R Z6200 u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3613,(R (R Z7093 u24 24) u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,(R (R Z7312 u24 24) u88 88),(R u1 Z44 1)⟩,⟨Z963,(R Z4877 u107 107),Z963,Z963⟩,⟨(R u100 Z2063 100),(R (R (R Z5535 u26 26) u96 96) u106 106),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u124 Z3006 124),Z6490,(R u124 Z3006 124),(R u124 Z3006 124)⟩⟩,⟨⟨Z275,Z4192,(R (R (R Z7520 u24 24) u88 88) u94 94),Z275⟩,⟨Z1142,(R (R Z5041 u76 76) u106 106),Z1142,Z1142⟩,⟨Z2384,(R (R Z5747 u96 96) u112 112),Z2384,Z2384⟩,⟨(R Z3226 u94 94),Z6742,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z459,(R Z4419 u26 26),Z7751,Z459⟩,⟨Z1394,(R (R Z5213 u38 38) u102 102),Z1394,Z1394⟩,⟨(R u49 Z2598 49),Z6042,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3420,(R Z6916 u82 82),Z3420,Z3420⟩⟩,⟨⟨Z712,(R Z4712 u112 112),Z712,Z712⟩,⟨(R Z1736 u36 36),(R Z5341 u96 96),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2804 u102 102),Z6256,(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3649,Z7162,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4014 u38 38) u102 102),Z7361,(R u65 Z116 65)⟩,⟨Z990,(R Z4921 u76 76),Z990,Z990⟩,⟨(R Z2134 u106 106),(R (R Z5569 u26 26) u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u124 Z3106 124),Z6572,(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4240 u112 112),(R (R Z7544 u24 24) u88 88),(R u15 Z308 15)⟩,⟨(R Z1259 u26 26),Z5094,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2476 u44 44),(R (R (R Z5806 u38 38) u102 102) u107 107),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3252 127),Z6770,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4488 u106 106),Z7820,(R u15 Z517 15)⟩,⟨Z1456,Z5246,Z1456,Z1456⟩,⟨(R (R Z2671 u36 36) u60 60),Z6096,(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩,⟨Z3493,(R (R Z6956 u24 24) u88 88),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z743 79),Z4768,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1854 100),(R (R (R Z5384 u38 38) u102 102) u107 107),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u127 Z2852 127),Z6346,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3710,(R Z7196 u82 82),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3774,(R (R Z7244 u82 82) u94 94),(R u1 Z9 1)⟩,⟨(R u15 Z766 15),(R Z4799 u26 26),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1922 u102 102),(R Z5430 u26 26),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2909 u88 88),(R (R Z6386 u24 24) u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u100 Z177 100),(R (R (R Z4088 u38 38) u76 76) u102 102),Z7424,(R u100 Z177 100)⟩,⟨Z1063,(R Z4961 u76 76),Z1063,Z1063⟩,⟨Z2300,(R Z5640 u107 107),Z2300,Z2300⟩,⟨(R u127 Z3152 127),Z6640,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z378 u24 24),Z4310,(R Z7642 u94 94),(R Z378 u24 24)⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z5141 u96 96) u106 106),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u113 Z2534 113),Z5954,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z6818 u94 94),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R Z4593 u38 38) u102 102) u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1515,(R Z5285 u106 106),Z1515,Z1515⟩,⟨(R u113 Z2727 113),(R Z6172 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3555,Z7062,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3843,(R Z7289 u82 82),(R u65 Z31 65)⟩,⟨(R Z889 u26 26),Z4848,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2025,(R (R Z5510 u26 26) u96 96),Z2025,Z2025⟩,⟨Z2961,Z6442,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z232 65),Z4138,(R (R Z7506 u24 24) u88 88),(R u65 Z232 65)⟩,⟨Z1095,(R (R (R (R Z5003 u38 38) u76 76) u96 96) u102 102),Z1095,Z1095⟩,⟨Z2347,(R (R (R Z5717 u38 38) u96 96) u102 102),Z2347,Z2347⟩,⟨Z3200,Z6706,Z3200,Z3200⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4378 u26 26) u96 96),(R Z7714 u94 94),(R u1 Z424 1)⟩,⟨Z1366,(R Z5194 u26 26),Z1366,Z1366⟩,⟨(R u49 Z2550 49),Z5998,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3359,Z6873,Z3359,Z3359⟩⟩,⟨⟨Z688,Z4640,Z688,Z688⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5319,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2779 u38 38),(R Z6208 u82 82),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3617,Z7112,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3885,(R (R Z7317 u24 24) u88 88),(R u65 Z65 65)⟩,⟨Z967,(R (R Z4883 u106 106) u107 107),Z967,Z967⟩,⟨Z2083,(R (R Z5541 u26 26) u96 96),Z2083,Z2083⟩,⟨(R u63 Z3030 63),(R Z6520 u94 94),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z285,Z4208,(R (R Z7524 u24 24) u88 88),Z285⟩,⟨Z1155,(R (R Z5064 u38 38) u102 102),Z1155,Z1155⟩,⟨(R (R Z2398 u102 102) u112 112),(R (R (R Z5790 u38 38) u102 102) u107 107),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 Z3232 63),(R Z6752 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4436 u38 38) u102 102),Z7758,(R Z483 u26 26)⟩,⟨Z1411,(R (R Z5224 u26 26) u96 96),Z1411,Z1411⟩,⟨(R u113 Z2622 113),Z6054,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3437,Z6934,Z3437,Z3437⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z4737 u26 26) u76 76),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1783,Z5349,Z1783,Z1783⟩,⟨(R u63 Z2811 63),Z6292,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3668,(R (R (R Z7174 u24 24) u82 82) u88 88),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4024 u106 106),Z7380,(R u65 Z127 65)⟩,⟨Z1016,(R (R (R Z4928 u38 38) u76 76) u102 102),Z1016,Z1016⟩,⟨Z2143,(R (R Z5577 u26 26) u112 112),Z2143,Z2143⟩,⟨(R u124 Z3110 124),Z6580,(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u79 Z328 79),Z4252,(R (R Z7550 u24 24) u88 88),(R u79 Z328 79)⟩,⟨Z1265,(R (R (R Z5106 u26 26) u38 38) u102 102),Z1265,Z1265⟩,⟨(R u49 Z2509 49),(R (R (R Z5811 u38 38) u102 102) u112 112),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3256 127),Z6776,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4504,Z7837,(R u15 Z531 15)⟩,⟨Z1490,(R Z5254 u112 112),Z1490,Z1490⟩,⟨(R u100 Z2679 100),(R Z6104 u82 82),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3500,(R Z6971 u94 94),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4775 u38 38) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R Z5389 u38 38) u102 102),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2876,(R (R Z6354 u24 24) u88 88),Z2876,Z2876⟩,⟨Z3722,(R (R (R (R Z7204 u24 24) u82 82) u88 88) u94 94),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3800,(R Z7253 u82 82),(R u65 Z19 65)⟩,⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z4809 u112 112),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z1983,(R (R (R Z5455 u38 38) u96 96) u102 102),Z1983,Z1983⟩,⟨(R u49 Z2920 49),(R (R Z6394 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u100 Z186 100),(R (R Z4100 u76 76) u107 107),Z7449,(R u100 Z186 100)⟩,⟨Z1072,(R (R (R (R Z4970 u26 26) u38 38) u76 76) u102 102),Z1072,Z1072⟩,⟨Z2317,(R (R Z5656 u96 96) u106 106),Z2317,Z2317⟩,⟨(R u127 Z3163 127),Z6652,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z390,(R (R Z4334 u38 38) u102 102),Z7669,Z390⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z5157 u38 38) u102 102),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u113 Z2538 113),(R Z5964 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3320,(R Z6832 u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4604 u38 38) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5291,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2738 113),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3575,(R (R (R Z7084 u24 24) u88 88) u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,(R (R Z7293 u24 24) u88 88),(R u1 Z36 1)⟩,⟨Z941,(R Z4858 u96 96),Z941,Z941⟩,⟨Z2030,(R Z5518 u26 26),Z2030,Z2030⟩,⟨(R (R Z2989 u26 26) u60 60),Z6456,(R (R Z2989 u26 26) u60 60),(R (R Z2989 u26 26) u60 60)⟩⟩,⟨⟨Z247,Z4160,(R (R Z7511 u24 24) u88 88),Z247⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R Z5011 u76 76) u96 96),(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨Z2352,(R (R (R (R Z5721 u38 38) u96 96) u102 102) u112 112),Z2352,Z2352⟩,⟨Z3209,(R Z6714 u82 82),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4400 u26 26) u107 107),(R Z7727 u94 94),(R u65 Z440 65)⟩,⟨Z1375,(R (R Z5199 u38 38) u102 102),Z1375,Z1375⟩,⟨(R u113 Z2570 113),Z6018,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3380,(R Z6884 u82 82),Z3380,Z3380⟩⟩,⟨⟨Z693,(R Z4676 u107 107),Z693,Z693⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5328 u26 26),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2790,(R Z6222 u82 82),Z2790,Z2790⟩,⟨Z3632,Z7133,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3984,Z7339,(R Z87 u82 82)⟩,⟨Z973,(R Z4888 u106 106),Z973,Z973⟩,⟨Z2095,(R (R (R Z5554 u26 26) u38 38) u102 102),Z2095,Z2095⟩,⟨(R u127 (R u124 Z3049 124) 127),Z6540,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4219 u38 38) u102 102),(R (R Z7529 u24 24) u88 88),(R Z295 u102 102)⟩,⟨(R Z1176 u88 88),(R Z5069 u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R (R Z5796 u38 38) u102 102) u106 106) u107 107),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3238 63),(R Z6757 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4454 u112 112),Z7767,(R Z506 u76 76)⟩,⟨(R u124 Z1424 124),(R (R Z5231 u26 26) u112 112),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u113 Z2634 113),Z6066,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3458,Z6945,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4744 u76 76) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u100 Z1798 100),(R (R (R Z5364 u38 38) u96 96) u102 102),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u127 Z2834 127),(R Z6306 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3688,(R Z7180 u82 82),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z139,(R Z4036 u112 112),Z7395,Z139⟩,⟨(R Z1020 u82 82),(R Z4934 u76 76),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2153,(R (R Z5589 u38 38) u102 102),Z2153,Z2153⟩,⟨(R u124 (R u108 Z3114 108) 124),Z6596,(R u124 (R u108 Z3114 108) 124),(R u124 (R u108 Z3114 108) 124)⟩⟩,⟨⟨(R u79 Z340 79),Z4266,(R (R Z7556 u24 24) u88 88),(R u79 Z340 79)⟩,⟨Z1273,(R Z5112 u26 26),Z1273,Z1273⟩,⟨(R u49 Z2515 49),(R (R Z5819 u106 106) u112 112),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3260 127),(R (R Z6793 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z573,(R (R (R Z4519 u38 38) u96 96) u102 102),Z573,Z573⟩,⟨(R Z1494 u94 94),(R Z5260 u96 96),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u124 Z2684 124),Z6120,(R u124 Z2684 124),(R u124 Z2684 124)⟩,⟨Z3521,Z6979,Z3521,Z3521⟩⟩,⟨⟨(R u79 Z751 79),(R Z4780 u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z5402 u106 106),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R Z2883 u24 24),(R (R (R Z6359 u24 24) u88 88) u94 94),(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3756,(R (R (R Z7208 u24 24) u82 82) u88 88),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3817,(R Z7265 u82 82),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4817 u26 26) u38 38) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2002,(R (R (R Z5474 u38 38) u102 102) u106 106),Z2002,Z2002⟩,⟨(R u113 Z2943 113),Z6402,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4122,(R (R Z7494 u24 24) u88 88),(R u1 Z200 1)⟩,⟨Z1081,(R (R Z4976 u26 26) u76 76),Z1081,Z1081⟩,⟨Z2327,(R (R (R Z5673 u38 38) u102 102) u106 106),Z2327,Z2327⟩,⟨Z3175,Z6666,Z3175,Z3175⟩⟩,⟨⟨Z401,(R Z4348 u107 107),(R Z7693 u94 94),Z401⟩,⟨Z1344,(R (R (R Z5161 u38 38) u102 102) u112 112),Z1344,Z1344⟩,⟨(R u49 Z2542 49),(R (R Z5976 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3326,Z6844,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4618 u38 38) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5302 u107 107),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2745 113),(R (R Z6192 u82 82) u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3581,(R (R Z7088 u24 24) u88 88),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3873,(R (R Z7308 u24 24) u88 88),(R u1 Z40 1)⟩,⟨Z951,(R (R (R Z4872 u38 38) u102 102) u112 112),Z951,Z951⟩,⟨Z2050,(R (R Z5528 u26 26) u112 112),Z2050,Z2050⟩,⟨(R u124 Z2995 124),Z6468,(R u124 Z2995 124),(R u124 Z2995 124)⟩⟩,⟨⟨Z268,(R Z4176 u112 112),(R (R (R Z7515 u24 24) u88 88) u94 94),Z268⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R (R (R Z5025 u38 38) u76 76) u102 102) u112 112),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2360,(R (R (R Z5734 u96 96) u106 106) u112 112),Z2360,Z2360⟩,⟨Z3217,(R Z6731 u82 82),Z3217,Z3217⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4408 u26 26) u112 112),Z7741,(R u65 Z449 65)⟩,⟨Z1389,Z5207,Z1389,Z1389⟩,⟨(R Z2593 u82 82),Z6030,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3397,(R Z6905 u82 82),Z3397,Z3397⟩⟩,⟨⟨Z704,(R Z4696 u112 112),Z704,Z704⟩,⟨Z1712,(R Z5335 u26 26),Z1712,Z1712⟩,⟨(R Z2800 u102 102),(R Z6232 u82 82),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3639,Z7154,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3996 u26 26),(R Z7350 u94 94),(R u1 Z101 1)⟩,⟨Z980,(R (R Z4907 u26 26) u76 76),Z980,Z980⟩,⟨Z2128,(R (R Z5559 u26 26) u106 106),Z2128,Z2128⟩,⟨(R u124 Z3099 124),Z6558,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R Z299 u102 102),(R Z4228 u106 106),(R (R Z7536 u24 24) u88 88),(R Z299 u102 102)⟩,⟨Z1181,(R (R Z5079 u38 38) u102 102),Z1181,Z1181⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z5801 u38 38) u102 102) u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3248 127),(R (R Z6765 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4470 u96 96),Z7781,(R Z510 u106 106)⟩,⟨Z1447,(R (R Z5238 u38 38) u102 102),Z1447,Z1447⟩,⟨Z2647,Z6078,Z2647,Z2647⟩,⟨Z3467,(R (R Z6950 u24 24) u88 88),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z732 15),Z4755,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5370 u96 96),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u127 Z2846 127),Z6334,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3697,(R Z7186 u82 82),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z152,(R Z4060 u76 76),(R (R Z7401 u24 24) u88 88),Z152⟩,⟨Z1025,(R (R Z4941 u76 76) u96 96),Z1025,Z1025⟩,⟨(R Z2159 u44 44),(R Z5607 u96 96),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 Z3119 124),Z6608,(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4288 u106 106),(R (R Z7564 u24 24) u88 88),(R u79 Z346 79)⟩,⟨Z1283,(R Z5123 u112 112),Z1283,Z1283⟩,⟨(R u113 Z2526 113),(R Z5844 u106 106),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3266 63),(R (R Z6797 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4534 u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1499,(R Z5265 u96 96),Z1499,Z1499⟩,⟨(R u124 (R u100 Z2690 100) 124),Z6136,(R u124 (R u100 Z2690 100) 124),(R u124 (R u100 Z2690 100) 124)⟩,⟨Z3528,(R Z7043 u82 82),Z3528,Z3528⟩⟩,⟨⟨Z758,(R Z4785 u26 26),Z758,Z758⟩,⟨Z1885,(R Z5414 u112 112),Z1885,Z1885⟩,⟨Z2888,(R (R Z6366 u24 24) u88 88),Z2888,Z2888⟩,⟨Z3761,(R (R (R Z7213 u24 24) u82 82) u88 88),Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3767,(R Z7235 u82 82),(R u1 Z5 1)⟩,⟨(R u15 Z763 15),(R Z4795 u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1918 u102 102),(R (R Z5424 u26 26) u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2906,(R (R Z6376 u24 24) u88 88),Z2906,Z2906⟩⟩,⟨⟨(R Z167 u36 36),(R (R (R Z4085 u38 38) u76 76) u102 102),(R (R Z7408 u24 24) u88 88),(R Z167 u36 36)⟩,⟨Z1053,(R Z4953 u76 76),Z1053,Z1053⟩,⟨(R Z2212 u44 44),(R (R Z5624 u38 38) u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3138 63),Z6628,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4300 u112 112),(R Z7633 u94 94),(R Z374 u24 24)⟩,⟨Z1318,Z5135,Z1318,Z1318⟩,⟨(R u113 Z2531 113),Z5918,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3274 63),(R (R Z6803 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4551 u96 96),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1509,(R (R (R Z5281 u38 38) u102 102) u112 112),Z1509,Z1509⟩,⟨(R u49 Z2706 49),Z6158,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3542,(R (R Z7054 u24 24) u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3831,(R Z7279 u82 82),(R u65 Z28 65)⟩,⟨(R Z886 u26 26),(R Z4831 u106 106),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z2015,(R Z5493 u106 106),Z2015,Z2015⟩,⟨(R u113 Z2955 113),Z6428,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4134 u26 26),(R (R Z7503 u24 24) u88 88),(R u65 Z225 65)⟩,⟨Z1086,(R Z4990 u76 76),Z1086,Z1086⟩,⟨Z2343,(R Z5692 u106 106),Z2343,Z2343⟩,⟨Z3196,Z6698,Z3196,Z3196⟩⟩,⟨⟨Z406,(R Z4372 u26 26),(R Z7704 u94 94),Z406⟩,⟨Z1356,(R Z5177 u106 106),Z1356,Z1356⟩,⟨(R u49 Z2547 49),Z5992,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3352,Z6866,Z3352,Z3352⟩⟩,⟨⟨Z671,(R Z4634 u112 112),Z671,Z671⟩,⟨(R Z1630 u24 24),Z5315,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2776 u38 38),(R Z6202 u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3614,(R (R Z7094 u24 24) u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,(R (R Z7313 u24 24) u88 88),(R u1 Z45 1)⟩,⟨Z964,Z4878,Z964,Z964⟩,⟨Z2066,(R (R (R Z5536 u26 26) u96 96) u107 107),Z2066,Z2066⟩,⟨Z3009,(R Z6504 u94 94),Z3009,Z3009⟩⟩,⟨⟨Z276,Z4196,(R (R (R Z7521 u24 24) u88 88) u94 94),Z276⟩,⟨(R Z1150 u24 24),(R Z5059 u26 26),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R Z5749 u96 96) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨(R Z3227 u94 94),Z6747,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z463,(R Z4420 u26 26),Z7753,Z463⟩,⟨Z1399,Z5221,Z1399,Z1399⟩,⟨(R u49 Z2606 49),(R (R Z6046 u24 24) u88 88),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3432,Z6917,Z3432,Z3432⟩⟩,⟨⟨Z715,(R Z4720 u112 112),Z715,Z715⟩,⟨(R Z1737 u38 38),(R (R Z5343 u38 38) u102 102),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2805 u102 102),Z6264,(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3651,Z7167,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4016 u38 38) u102 102),Z7363,(R u65 Z117 65)⟩,⟨Z1004,(R Z4922 u76 76),Z1004,Z1004⟩,⟨(R Z2135 u107 107),(R (R Z5571 u26 26) u106 106),(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R u124 (R u108 Z3107 108) 124),Z6574,(R u124 (R u108 Z3107 108) 124),(R u124 (R u108 Z3107 108) 124)⟩⟩,⟨⟨(R u15 Z309 15),Z4244,(R (R Z7546 u24 24) u88 88),(R u15 Z309 15)⟩,⟨(R Z1260 u26 26),(R Z5095 u106 106),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2477 u44 44),(R (R (R Z5807 u38 38) u102 102) u112 112),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3253 127),Z6771,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4498 u112 112),Z7827,(R u15 Z518 15)⟩,⟨Z1464,(R Z5247 u96 96),Z1464,Z1464⟩,⟨(R (R Z2672 u36 36) u60 60),Z6098,(R (R Z2672 u36 36) u60 60),(R (R Z2672 u36 36) u60 60)⟩,⟨Z3495,(R (R Z6957 u24 24) u88 88),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z744 79),(R Z4770 u26 26),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u108 (R u100 Z1855 100) 108),(R (R Z5385 u38 38) u102 102),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2855,Z6348,Z2855,Z2855⟩,⟨Z3716,(R Z7201 u82 82),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3793,(R (R Z7245 u82 82) u94 94),(R u1 Z10 1)⟩,⟨(R u15 Z767 15),Z4800,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1923,(R (R Z5434 u38 38) u102 102),Z1923,Z1923⟩,⟨(R Z2910 u88 88),(R (R Z6388 u24 24) u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z179,(R Z4092 u76 76),Z7428,Z179⟩,⟨Z1064,(R (R Z4966 u26 26) u76 76),Z1064,Z1064⟩,⟨Z2301,(R Z5649 u112 112),Z2301,Z2301⟩,⟨(R u127 Z3153 127),Z6642,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z379 u24 24),Z4311,Z7646,(R Z379 u24 24)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z5144 u96 96) u112 112),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u113 Z2535 113),Z5956,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3317,Z6825,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z631 15),(R (R (R Z4594 u38 38) u102 102) u106 106),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1516,Z5287,Z1516,Z1516⟩,⟨(R u113 Z2731 113),(R Z6174 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3557,Z7067,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3847,(R Z7290 u82 82),(R u65 Z32 65)⟩,⟨Z917,(R (R (R Z4850 u38 38) u96 96) u102 102),Z917,Z917⟩,⟨Z2027,(R (R (R Z5512 u26 26) u38 38) u102 102),Z2027,Z2027⟩,⟨Z2965,Z6444,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z237 65),Z4142,(R (R Z7508 u24 24) u88 88),(R u65 Z237 65)⟩,⟨Z1096,(R (R (R Z5005 u76 76) u96 96) u106 106),Z1096,Z1096⟩,⟨Z2348,(R (R (R (R Z5718 u38 38) u96 96) u102 102) u106 106),Z2348,Z2348⟩,⟨Z3201,Z6710,Z3201,Z3201⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4386 u26 26) u38 38) u102 102),(R Z7715 u94 94),(R u1 Z426 1)⟩,⟨Z1367,Z5195,Z1367,Z1367⟩,⟨(R u49 Z2551 49),Z6000,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3372,Z6878,Z3372,Z3372⟩⟩,⟨⟨Z689,Z4648,Z689,Z689⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5323 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2781,(R Z6210 u82 82),Z2781,Z2781⟩,⟨Z3618,Z7117,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3886,(R (R Z7318 u24 24) u88 88),(R u65 Z66 65)⟩,⟨Z969,(R Z4884 u106 106),Z969,Z969⟩,⟨Z2084,(R (R (R Z5551 u26 26) u38 38) u102 102),Z2084,Z2084⟩,⟨(R u63 Z3031 63),(R Z6522 u94 94),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z287,(R Z4210 u96 96),(R (R Z7525 u24 24) u88 88),Z287⟩,⟨Z1167,Z5065,Z1167,Z1167⟩,⟨(R (R Z2399 u102 102) u106 106),(R (R Z5791 u38 38) u102 102),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3233 63),(R (R Z6753 u82 82) u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z484 u26 26),Z4440,Z7763,(R Z484 u26 26)⟩,⟨(R (R Z1418 u26 26) u60 60),(R (R (R Z5226 u26 26) u38 38) u102 102),(R (R Z1418 u26 26) u60 60),(R (R Z1418 u26 26) u60 60)⟩,⟨(R u113 Z2624 113),(R Z6060 u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3439,Z6936,Z3439,Z3439⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z4740 u76 76) u96 96),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1788 u36 36),(R Z5352 u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z2814 63),(R (R Z6294 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3680,(R Z7176 u82 82),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4028 u107 107),Z7382,(R u65 Z128 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z4930 u76 76) u106 106),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2144,(R (R Z5581 u26 26) u112 112),Z2144,Z2144⟩,⟨(R u124 (R u108 Z3111 108) 124),Z6588,(R u124 (R u108 Z3111 108) 124),(R u124 (R u108 Z3111 108) 124)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4258 u26 26),(R (R Z7551 u24 24) u88 88),(R u79 Z331 79)⟩,⟨Z1267,(R Z5107 u26 26),Z1267,Z1267⟩,⟨(R u49 Z2510 49),(R (R (R Z5813 u38 38) u102 102) u112 112),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3257 127),Z6777,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4510,Z7839,(R u79 Z550 79)⟩,⟨Z1491,Z5255,Z1491,Z1491⟩,⟨Z2680,Z6108,Z2680,Z2680⟩,⟨Z3501,Z6972,Z3501,Z3501⟩⟩,⟨⟨(R u79 Z748 79),Z4776,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z5393 u112 112),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2880,(R (R Z6355 u24 24) u88 88),Z2880,Z2880⟩,⟨Z3733,(R (R (R Z7205 u24 24) u82 82) u88 88),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3810,(R Z7254 u82 82),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4812,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1984,(R Z5456 u96 96),Z1984,Z1984⟩,⟨(R u49 Z2921 49),(R (R Z6396 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z188 u76 76),(R (R Z4106 u76 76) u112 112),(R (R Z7489 u24 24) u88 88),(R Z188 u76 76)⟩,⟨Z1074,(R (R Z4971 u26 26) u76 76),Z1074,Z1074⟩,⟨Z2318,(R (R Z5659 u96 96) u112 112),Z2318,Z2318⟩,⟨(R u127 Z3164 127),Z6658,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z392,(R (R Z4336 u38 38) u102 102),Z7677,Z392⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R (R Z5158 u38 38) u102 102) u106 106),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u113 Z2539 113),Z5968,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3321,(R Z6835 u94 94),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4606 u38 38) u102 102) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5294 u106 106) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2739 113),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3577,(R (R Z7085 u24 24) u88 88),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,(R Z7296 u94 94),(R u1 Z37 1)⟩,⟨Z948,(R (R Z4868 u38 38) u102 102),Z948,Z948⟩,⟨Z2038,(R (R Z5521 u26 26) u96 96),Z2038,Z2038⟩,⟨(R Z2990 u26 26),Z6460,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z249,Z4170,(R (R (R Z7512 u24 24) u88 88) u94 94),Z249⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z5021 u38 38) u76 76) u102 102),(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨Z2354,(R (R (R Z5722 u38 38) u96 96) u102 102),Z2354,Z2354⟩,⟨Z3211,(R (R Z6717 u24 24) u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z441 65),(R Z4401 u26 26),(R Z7729 u94 94),(R u65 Z441 65)⟩,⟨Z1376,(R Z5201 u106 106),Z1376,Z1376⟩,⟨(R u113 Z2572 113),Z6022,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3392,(R (R Z6887 u24 24) u88 88),Z3392,Z3392⟩⟩,⟨⟨Z694,(R (R Z4680 u107 107) u112 112),Z694,Z694⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5329 u26 26) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2792,(R Z6226 u82 82),Z2792,Z2792⟩,⟨Z3633,Z7134,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z88,Z3986,Z7340,Z88⟩,⟨Z974,(R Z4900 u112 112),Z974,Z974⟩,⟨Z2096,(R (R (R (R Z5555 u26 26) u38 38) u102 102) u112 112),Z2096,Z2096⟩,⟨(R u127 (R u124 Z3051 124) 127),Z6542,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4220 u38 38) u102 102),(R (R Z7530 u24 24) u88 88),(R Z296 u102 102)⟩,⟨(R Z1177 u88 88),Z5070,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z5797 u38 38) u102 102) u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3241 63),(R Z6760 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4456 u112 112),Z7768,(R (R Z507 u76 76) u106 106)⟩,⟨(R u124 Z1429 124),(R Z5232 u26 26),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u113 Z2635 113),Z6068,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3460,(R (R Z6947 u24 24) u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4747 u76 76) u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u100 Z1801 100),(R Z5365 u96 96),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u127 Z2837 127),Z6310,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3690,(R Z7181 u82 82),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z141,Z4038,(R (R Z7398 u24 24) u88 88),Z141⟩,⟨(R Z1021 u88 88),(R Z4936 u76 76),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2154,(R (R (R Z5599 u38 38) u96 96) u102 102),Z2154,Z2154⟩,⟨(R u124 Z3115 124),Z6598,(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨(R u79 Z341 79),Z4268,(R (R Z7561 u24 24) u88 88),(R u79 Z341 79)⟩,⟨Z1274,(R Z5114 u26 26),Z1274,Z1274⟩,⟨(R u49 Z2518 49),(R Z5820 u106 106),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3261 127),(R (R Z6794 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z579,(R (R (R Z4520 u38 38) u96 96) u102 102),Z579,Z579⟩,⟨(R Z1495 u94 94),(R (R Z5261 u96 96) u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2686,(R Z6128 u94 94),Z2686,Z2686⟩,⟨Z3522,Z6981,Z3522,Z3522⟩⟩,⟨⟨(R u79 Z754 79),Z4781,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R (R Z5404 u107 107) u112 112),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R Z2884 u24 24),(R (R (R Z6360 u24 24) u88 88) u94 94),(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3758,(R (R (R Z7209 u24 24) u82 82) u88 88),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,(R Z7272 u82 82),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4819 u26 26) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2004,(R (R (R Z5477 u38 38) u102 102) u112 112),Z2004,Z2004⟩,⟨(R u113 Z2946 113),Z6412,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4124,(R (R Z7497 u24 24) u88 88),(R u1 Z201 1)⟩,⟨Z1082,(R (R Z4978 u26 26) u76 76),Z1082,Z1082⟩,⟨Z2329,(R (R (R Z5676 u38 38) u102 102) u112 112),Z2329,Z2329⟩,⟨Z3177,Z6668,Z3177,Z3177⟩⟩,⟨⟨(R Z402 u88 88),Z4352,(R Z7694 u94 94),(R Z402 u88 88)⟩,⟨Z1349,(R (R Z5162 u38 38) u102 102),Z1349,Z1349⟩,⟨(R u49 Z2543 49),Z5978,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3327,Z6845,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4620 u38 38) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5303 u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2750,(R Z6194 u82 82),Z2750,Z2750⟩,⟨Z3585,(R (R Z7089 u24 24) u88 88),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3874,(R (R (R Z7309 u24 24) u88 88) u94 94),(R u1 Z41 1)⟩,⟨Z952,(R (R Z4873 u38 38) u102 102),Z952,Z952⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5529 u26 26),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2998,Z6472,Z2998,Z2998⟩⟩,⟨⟨(R Z270 u38 38),Z4186,(R (R (R Z7516 u24 24) u88 88) u94 94),(R Z270 u38 38)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z5026 u38 38) u76 76) u102 102),(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,⟨Z2361,(R (R Z5735 u96 96) u106 106),Z2361,Z2361⟩,⟨Z3220,(R (R Z6734 u24 24) u88 88),Z3220,Z3220⟩⟩,⟨⟨(R u65 Z450 65),(R Z4410 u26 26),Z7744,(R u65 Z450 65)⟩,⟨Z1390,(R Z5208 u26 26),Z1390,Z1390⟩,⟨Z2594,Z6032,Z2594,Z2594⟩,⟨Z3399,(R Z6907 u82 82),Z3399,Z3399⟩⟩,⟨⟨Z706,Z4700,Z706,Z706⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5336 u26 26) u112 112),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2801,(R (R Z6238 u24 24) u88 88),Z2801,Z2801⟩,⟨Z3641,Z7155,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4000,(R Z7352 u94 94),(R u1 Z103 1)⟩,⟨Z984,(R (R Z4910 u76 76) u96 96),Z984,Z984⟩,⟨(R (R Z2130 u106 106) u107 107),(R (R Z5562 u26 26) u112 112),(R (R Z2130 u106 106) u107 107),(R (R Z2130 u106 106) u107 107)⟩,⟨(R u124 (R u108 Z3100 108) 124),Z6562,(R u124 (R u108 Z3100 108) 124),(R u124 (R u108 Z3100 108) 124)⟩⟩,⟨⟨Z300,(R Z4232 u107 107),(R (R Z7537 u24 24) u88 88),Z300⟩,⟨Z1235,(R Z5084 u112 112),Z1235,Z1235⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z5802 u38 38) u102 102) u107 107),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3249 127),Z6767,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4478 u38 38) u102 102),Z7783,(R (R Z511 u76 76) u106 106)⟩,⟨Z1452,(R Z5240 u106 106),Z1452,Z1452⟩,⟨(R (R Z2668 u36 36) u60 60),Z6080,(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩,⟨Z3488,(R (R Z6952 u24 24) u88 88),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z735 15),(R Z4757 u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z5372 u96 96),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u127 Z2847 127),Z6338,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3703,(R (R (R Z7188 u24 24) u82 82) u88 88),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z158,(R Z4064 u76 76),(R (R Z7402 u24 24) u88 88),Z158⟩,⟨Z1046,(R (R (R Z4943 u38 38) u76 76) u102 102),Z1046,Z1046⟩,⟨(R Z2162 u44 44),(R (R (R Z5618 u38 38) u102 102) u106 106),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3124,Z6616,Z3124,Z3124⟩⟩,⟨⟨Z349,(R Z4292 u107 107),(R (R Z7565 u24 24) u88 88),Z349⟩,⟨Z1285,(R Z5127 u96 96),Z1285,Z1285⟩,⟨(R u113 Z2527 113),(R (R Z5847 u106 106) u112 112),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3267 63),(R (R Z6798 u24 24) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4538 u96 96) u112 112),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1502,(R Z5267 u96 96),Z1502,Z1502⟩,⟨(R u124 Z2691 124),Z6140,(R u124 Z2691 124),(R u124 Z2691 124)⟩,⟨Z3531,(R Z7046 u82 82),Z3531,Z3531⟩⟩,⟨⟨(R u15 Z759 15),Z4787,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1893 u38 38),(R Z5418 u26 26),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2891,(R (R Z6368 u24 24) u88 88),Z2891,Z2891⟩,⟨Z3762,(R (R (R Z7214 u24 24) u82 82) u88 88),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3769,(R (R Z7238 u82 82) u94 94),(R u1 Z6 1)⟩,⟨(R u15 Z764 15),Z4796,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1919 u102 102),(R (R Z5427 u26 26) u112 112),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2907 u88 88),(R (R Z6378 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z173,(R (R (R Z4086 u38 38) u76 76) u102 102),(R (R Z7409 u24 24) u88 88),Z173⟩,⟨Z1057,(R (R (R Z4957 u38 38) u76 76) u102 102),Z1057,Z1057⟩,⟨(R Z2214 u44 44),(R (R Z5634 u106 106) u112 112),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3140 63),Z6630,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z376 u24 24),Z4302,(R Z7637 u94 94),(R Z376 u24 24)⟩,⟨Z1324,Z5137,Z1324,Z1324⟩,⟨(R u113 Z2532 113),Z5922,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R (R Z6804 u24 24) u88 88),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4590 u38 38) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1510,(R (R Z5282 u38 38) u102 102),Z1510,Z1510⟩,⟨(R u49 Z2707 49),Z6164,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3543,Z7058,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3832,(R Z7282 u82 82),(R u65 Z29 65)⟩,⟨Z887,Z4837,Z887,Z887⟩,⟨Z2016,(R Z5505 u112 112),Z2016,Z2016⟩,⟨(R u113 Z2956 113),Z6436,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4135 u26 26),(R (R Z7504 u24 24) u88 88),(R u65 Z226 65)⟩,⟨Z1093,(R (R (R Z4993 u38 38) u76 76) u102 102),Z1093,Z1093⟩,⟨Z2344,(R Z5704 u112 112),Z2344,Z2344⟩,⟨Z3197,Z6700,Z3197,Z3197⟩⟩,⟨⟨(R u1 Z414 1),(R Z4374 u26 26),(R Z7705 u94 94),(R u1 Z414 1)⟩,⟨Z1363,(R Z5189 u112 112),Z1363,Z1363⟩,⟨(R u49 Z2548 49),Z5994,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3355,Z6868,Z3355,Z3355⟩⟩,⟨⟨Z679,(R Z4636 u112 112),Z679,Z679⟩,⟨(R Z1631 u24 24),(R Z5316 u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2777 u38 38),(R Z6204 u82 82),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3615,(R Z7107 u94 94),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R (R Z7314 u24 24) u88 88),(R u65 Z62 65)⟩,⟨Z965,(R Z4879 u112 112),Z965,Z965⟩,⟨(R u100 Z2075 100),(R (R (R Z5538 u26 26) u96 96) u112 112),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R Z3016 u106 106),(R Z6508 u94 94),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z281,(R Z4200 u26 26),(R (R Z7522 u24 24) u88 88),Z281⟩,⟨(R Z1153 u24 24),Z5061,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),(R Z5751 u96 96),(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨(R Z3228 u94 94),(R Z6748 u82 82),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z472,(R Z4426 u96 96),Z7755,Z472⟩,⟨Z1400,(R Z5222 u26 26),Z1400,Z1400⟩,⟨(R u49 Z2610 49),(R (R Z6048 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3434,(R (R Z6918 u24 24) u88 88),Z3434,Z3434⟩⟩,⟨⟨(R Z718 u94 94),(R Z4733 u76 76),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5346 u107 107),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2806,Z6272,Z2806,Z2806⟩,⟨Z3661,Z7169,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4018,Z7371,(R u65 Z118 65)⟩,⟨Z1005,(R (R Z4923 u26 26) u76 76),Z1005,Z1005⟩,⟨Z2141,(R (R Z5572 u26 26) u107 107),Z2141,Z2141⟩,⟨(R u124 Z3108 124),Z6576,(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨(R u15 Z317 15),Z4249,(R (R Z7548 u24 24) u88 88),(R u15 Z317 15)⟩,⟨Z1262,(R Z5103 u26 26),Z1262,Z1262⟩,⟨Z2478,(R (R Z5808 u38 38) u102 102),Z2478,Z2478⟩,⟨(R u127 Z3254 127),Z6772,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4500 u112 112),Z7829,(R u15 Z519 15)⟩,⟨Z1465,(R (R Z5249 u38 38) u102 102),Z1465,Z1465⟩,⟨(R (R Z2673 u36 36) u60 60),Z6100,(R (R Z2673 u36 36) u60 60),(R (R Z2673 u36 36) u60 60)⟩,⟨Z3496,(R (R Z6958 u24 24) u88 88),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z745 79),Z4771,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1856 100),(R (R (R Z5386 u38 38) u102 102) u112 112),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2859,(R (R Z6350 u24 24) u88 88),Z2859,Z2859⟩,⟨Z3718,(R (R (R Z7202 u24 24) u82 82) u88 88),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3794,(R Z7250 u82 82),(R u1 Z12 1)⟩,⟨(R u15 Z768 15),(R (R Z4804 u38 38) u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1977,(R (R Z5445 u38 38) u102 102),Z1977,Z1977⟩,⟨(R Z2911 u88 88),(R (R Z6390 u24 24) u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u100 Z180 100),(R (R Z4096 u76 76) u106 106),Z7433,(R u100 Z180 100)⟩,⟨Z1070,(R (R Z4967 u26 26) u76 76),Z1070,Z1070⟩,⟨Z2302,Z5651,Z2302,Z2302⟩,⟨(R u127 Z3154 127),Z6648,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z380,Z4312,Z7651,Z380⟩,⟨(R Z1337 u94 94),(R Z5145 u96 96),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u113 Z2536 113),Z5960,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3318,Z6826,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z633 15),(R (R (R Z4597 u38 38) u102 102) u107 107),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1520,(R Z5288 u112 112),Z1520,Z1520⟩,⟨(R u113 Z2732 113),(R Z6176 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3559,(R (R Z7068 u24 24) u88 88),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3848,(R Z7291 u82 82),(R u65 Z34 65)⟩,⟨Z922,(R (R Z4852 u96 96) u106 106),Z922,Z922⟩,⟨Z2028,(R (R Z5514 u26 26) u106 106),Z2028,Z2028⟩,⟨(R Z2986 u60 60),Z6446,(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4146 u96 96),(R (R Z7509 u24 24) u88 88),(R u65 Z238 65)⟩,⟨(R Z1100 u24 24),(R (R (R Z5008 u76 76) u96 96) u112 112),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2349,(R (R (R (R Z5719 u38 38) u96 96) u102 102) u107 107),Z2349,Z2349⟩,⟨Z3203,Z6712,Z3203,Z3203⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4388 u26 26) u38 38) u102 102),(R Z7717 u94 94),(R u65 Z434 65)⟩,⟨Z1369,Z5196,Z1369,Z1369⟩,⟨(R u113 Z2568 113),Z6008,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3375,Z6880,Z3375,Z3375⟩⟩,⟨⟨Z690,(R (R Z4652 u106 106) u107 107),Z690,Z690⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5326,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2783,(R Z6212 u82 82),Z2783,Z2783⟩,⟨Z3619,(R Z7124 u94 94),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3918 u26 26),(R (R Z7319 u24 24) u88 88),(R u65 Z68 65)⟩,⟨Z970,(R (R Z4885 u106 106) u112 112),Z970,Z970⟩,⟨Z2086,(R (R (R (R Z5552 u26 26) u38 38) u102 102) u106 106),Z2086,Z2086⟩,⟨(R u63 Z3037 63),Z6534,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z290,(R (R Z4217 u38 38) u102 102),(R (R Z7527 u24 24) u88 88),Z290⟩,⟨Z1168,(R Z5066 u106 106),Z1168,Z1168⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z5792 u38 38) u102 102) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3234 63),(R Z6754 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z491,(R Z4448 u107 107),Z7765,Z491⟩,⟨(R (R Z1420 u26 26) u60 60),(R (R Z5228 u26 26) u106 106),(R (R Z1420 u26 26) u60 60),(R (R Z1420 u26 26) u60 60)⟩,⟨(R u113 Z2632 113),Z6062,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3452,Z6940,Z3452,Z3452⟩⟩,⟨⟨(R Z722 u94 94),(R (R (R Z4742 u38 38) u76 76) u102 102),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1789 u36 36),(R (R Z5354 u38 38) u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2815 63),(R (R Z6296 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3683,(R (R Z7177 u82 82) u94 94),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4032,Z7387,(R u65 Z129 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4932 u76 76),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2145,(R (R Z5583 u26 26) u112 112),Z2145,Z2145⟩,⟨(R u124 Z3112 124),Z6590,(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4260 u26 26),(R (R Z7553 u24 24) u88 88),(R u79 Z334 79)⟩,⟨Z1268,(R (R Z5108 u26 26) u106 106),Z1268,Z1268⟩,⟨(R u49 Z2511 49),(R (R Z5815 u38 38) u102 102),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3258 127),(R (R Z6779 u24 24) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4517 u38 38) u96 96) u102 102),Z7841,(R u79 Z555 79)⟩,⟨Z1492,Z5257,Z1492,Z1492⟩,⟨(R u124 (R u100 Z2681 100) 124),(R (R Z6114 u24 24) u88 88),(R u124 (R u100 Z2681 100) 124),(R u124 (R u100 Z2681 100) 124)⟩,⟨Z3505,Z6973,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z749 79),(R Z4777 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1860 100),Z5394,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2881 u24 24),(R (R Z6356 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3735,(R (R (R Z7206 u24 24) u82 82) u88 88),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3813,(R Z7255 u82 82),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4814 u26 26),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1990,(R Z5461 u96 96),Z1990,Z1990⟩,⟨(R u49 Z2932 49),(R (R Z6398 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z194,(R (R Z4108 u76 76) u112 112),(R (R (R Z7490 u24 24) u88 88) u94 94),Z194⟩,⟨Z1075,(R (R (R Z4972 u26 26) u76 76) u106 106),Z1075,Z1075⟩,⟨Z2319,(R Z5660 u96 96),Z2319,Z2319⟩,⟨(R u127 Z3165 127),Z6660,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z394,Z4340,Z7682,Z394⟩,⟨Z1341,(R (R (R Z5159 u38 38) u102 102) u107 107),Z1341,Z1341⟩,⟨(R u113 Z2540 113),Z5970,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3324,(R Z6836 u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4608 u38 38) u102 102) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5295 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2743 113),(R Z6182 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3578,(R (R Z7086 u24 24) u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3866,Z7299,(R u1 Z38 1)⟩,⟨Z949,(R (R (R Z4869 u38 38) u102 102) u106 106),Z949,Z949⟩,⟨Z2039,(R (R (R Z5523 u26 26) u38 38) u102 102),Z2039,Z2039⟩,⟨(R (R Z2991 u26 26) u60 60),Z6464,(R (R Z2991 u26 26) u60 60),(R (R Z2991 u26 26) u60 60)⟩⟩,⟨⟨Z259,Z4172,(R (R (R Z7513 u24 24) u88 88) u94 94),Z259⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R (R (R Z5022 u38 38) u76 76) u102 102) u106 106),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2355,(R (R (R Z5724 u38 38) u96 96) u102 102),Z2355,Z2355⟩,⟨Z3214,Z6719,Z3214,Z3214⟩⟩,⟨⟨(R u65 Z446 65),(R Z4404 u26 26),(R Z7731 u94 94),(R u65 Z446 65)⟩,⟨Z1381,(R Z5204 u112 112),Z1381,Z1381⟩,⟨(R u113 Z2573 113),Z6026,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3394,Z6891,Z3394,Z3394⟩⟩,⟨⟨Z695,(R Z4684 u107 107),Z695,Z695⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5331 u26 26) u38 38) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2794,(R Z6228 u82 82),Z2794,Z2794⟩,⟨Z3635,Z7136,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3992,(R Z7343 u94 94),(R u1 Z91 1)⟩,⟨Z978,Z4902,Z978,Z978⟩,⟨Z2099,(R (R (R Z5556 u26 26) u38 38) u102 102),Z2099,Z2099⟩,⟨(R u127 Z3057 127),Z6548,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z297 u102 102),Z4224,(R (R Z7532 u24 24) u88 88),(R Z297 u102 102)⟩,⟨(R Z1179 u88 88),Z5072,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R (R Z5798 u38 38) u102 102) u106 106) u112 112),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3245 63),(R Z6761 u82 82),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4458,Z7776,(R (R Z508 u76 76) u106 106)⟩,⟨(R u124 Z1435 124),(R Z5234 u26 26),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u113 Z2636 113),Z6070,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3463,(R (R (R Z6948 u24 24) u88 88) u94 94),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z728 15),(R Z4750 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1817 u107 107),(R (R Z5366 u96 96) u106 106),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u127 Z2840 127),Z6314,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3691,(R Z7184 u82 82),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z146,Z4048,(R (R Z7399 u24 24) u88 88),Z146⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z4938 u26 26) u76 76),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2155,(R (R Z5601 u96 96) u106 106),Z2155,Z2155⟩,⟨(R u124 (R u108 Z3116 108) 124),Z6600,(R u124 (R u108 Z3116 108) 124),(R u124 (R u108 Z3116 108) 124)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4270 u96 96),(R (R Z7562 u24 24) u88 88),(R u79 Z343 79)⟩,⟨Z1277,(R Z5116 u96 96),Z1277,Z1277⟩,⟨(R u49 Z2524 49),(R Z5834 u112 112),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3263 127),(R (R (R Z6795 u24 24) u88 88) u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z586,(R Z4524 u96 96),Z586,Z586⟩,⟨(R Z1496 u94 94),(R Z5263 u96 96),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u124 (R u100 Z2687 100) 124),Z6132,(R u124 (R u100 Z2687 100) 124),(R u124 (R u100 Z2687 100) 124)⟩,⟨Z3524,Z6994,Z3524,Z3524⟩⟩,⟨⟨(R u79 Z755 79),Z4783,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u100 Z1867 100),Z5411,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R Z2885 u24 24),(R (R Z6362 u24 24) u88 88),(R Z2885 u24 24),(R Z2885 u24 24)⟩,⟨Z3759,(R (R (R Z7211 u24 24) u82 82) u88 88),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3826,(R Z7274 u82 82),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4822 u26 26) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2006,(R (R Z5478 u38 38) u102 102),Z2006,Z2006⟩,⟨(R u113 Z2947 113),Z6414,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z211 1),Z4126,(R (R Z7498 u24 24) u88 88),(R u1 Z211 1)⟩,⟨Z1083,(R (R (R Z4982 u38 38) u76 76) u102 102),Z1083,Z1083⟩,⟨Z2330,(R (R Z5677 u38 38) u102 102),Z2330,Z2330⟩,⟨Z3186,Z6670,Z3186,Z3186⟩⟩,⟨⟨(R Z403 u88 88),(R Z4356 u112 112),(R Z7696 u94 94),(R Z403 u88 88)⟩,⟨Z1350,(R (R Z5164 u38 38) u102 102),Z1350,Z1350⟩,⟨(R u49 Z2544 49),Z5982,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3333,Z6847,Z3333,Z3333⟩⟩,⟨⟨(R u79 Z658 79),(R Z4624 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1627 u24 24),(R Z5307 u112 112),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2753,(R Z6196 u82 82),Z2753,Z2753⟩,⟨Z3589,(R (R Z7091 u24 24) u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,(R (R Z7310 u24 24) u88 88),(R u1 Z42 1)⟩,⟨Z960,(R (R Z4875 u38 38) u102 102),Z960,Z960⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z5531 u26 26),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u124 Z3002 124),Z6480,(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R Z272 u38 38),Z4188,(R (R (R Z7518 u24 24) u88 88) u94 94),(R Z272 u38 38)⟩,⟨Z1129,(R (R (R Z5028 u38 38) u76 76) u102 102),Z1129,Z1129⟩,⟨Z2364,(R (R Z5737 u96 96) u106 106),Z2364,Z2364⟩,⟨Z3224,Z6738,Z3224,Z3224⟩⟩,⟨⟨(R u65 Z452 65),(R Z4412 u26 26),Z7748,(R u65 Z452 65)⟩,⟨Z1392,Z5209,Z1392,Z1392⟩,⟨(R u49 Z2596 49),(R Z6034 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3417,(R Z6910 u82 82),Z3417,Z3417⟩⟩,⟨⟨Z708,Z4708,Z708,Z708⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5337 u26 26),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2802 u102 102),(R (R Z6240 u24 24) u88 88),(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3642,Z7159,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4004,Z7355,(R u1 Z104 1)⟩,⟨Z985,(R (R (R Z4912 u38 38) u76 76) u102 102),Z985,Z985⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R (R Z5566 u26 26) u106 106) u107 107),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u124 Z3101 124),Z6566,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u15 Z302 15),Z4234,(R (R Z7539 u24 24) u88 88),(R u15 Z302 15)⟩,⟨Z1251,(R Z5088 u26 26),Z1251,Z1251⟩,⟨Z2468,(R (R (R (R Z5803 u38 38) u102 102) u107 107) u112 112),Z2468,Z2468⟩,⟨(R u127 Z3250 127),(R Z6768 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z512,Z4482,Z7793,Z512⟩,⟨Z1453,(R Z5243 u112 112),Z1453,Z1453⟩,⟨(R Z2669 u60 60),Z6090,(R Z2669 u60 60),(R Z2669 u60 60)⟩,⟨Z3489,(R (R Z6953 u24 24) u88 88),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4759 u38 38) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R Z5382 u38 38) u102 102),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u127 Z2849 127),Z6342,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3707,(R Z7192 u82 82),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4070 u76 76),(R (R Z7404 u24 24) u88 88),(R Z163 u36 36)⟩,⟨Z1048,(R (R Z4948 u76 76) u112 112),Z1048,Z1048⟩,⟨Z2203,(R (R (R Z5619 u38 38) u102 102) u107 107),Z2203,Z2203⟩,⟨(R u63 Z3125 63),Z6618,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z353,Z4294,(R (R Z7566 u24 24) u88 88),Z353⟩,⟨Z1286,(R (R Z5129 u38 38) u102 102),Z1286,Z1286⟩,⟨(R u113 Z2528 113),(R (R Z5849 u106 106) u112 112),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3268 63),(R (R Z6799 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4542 u96 96),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1503,(R (R Z5277 u38 38) u102 102),Z1503,Z1503⟩,⟨(R u100 Z2692 100),Z6144,(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3536,(R Z7047 u82 82),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z760 15),(R Z4788 u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1894 u38 38),(R Z5419 u26 26),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2896,(R (R Z6370 u24 24) u88 88),Z2896,Z2896⟩,⟨Z3763,(R Z7220 u82 82),Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35116 ok35116)
