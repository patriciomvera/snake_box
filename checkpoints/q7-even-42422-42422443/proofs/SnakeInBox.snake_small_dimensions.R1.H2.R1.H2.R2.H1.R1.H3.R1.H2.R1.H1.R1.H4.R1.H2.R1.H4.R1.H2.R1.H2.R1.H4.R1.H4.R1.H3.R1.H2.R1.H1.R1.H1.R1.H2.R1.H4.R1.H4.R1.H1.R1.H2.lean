import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def s22487 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116553869918232) (lf 57349) (lf 57349)) (node (lf 129754989936780) (lf 8043708263219759530048) (lf 129754989936780) (lf 129754989936780)) (node (lf 51133398294557) (lf 6125057704176870785044) (lf 51133398294557) (lf 51133398294557)) (lf 3260681)) (node (node (lf 9731956875) (lf 1117010363385823256) (lf 9731956875) (lf 9731956875)) (node (lf 66524279136297) (lf 1135043453861691504) (lf 66524279136297) (lf 66524279136297)) (node (lf 16711999657) (lf 945846087204864036) (lf 16711999657) (lf 16711999657)) (lf 3342663)) (node (node (lf 31338296188937) (lf 783718701655769128) (lf 31338296188937) (lf 31338296188937)) (node (lf 614467) (lf 134153237332016) (lf 614467) (lf 614467)) (node (lf 136905641320661) (lf 846777889713520696) (lf 136905641320661) (lf 136905641320661)) (lf 123156241842200)) (node (node (lf 1400995) (lf 102266795671606) (lf 1400995) (lf 1400995)) (node (lf 133605361377491) (lf 846766893925957640) (lf 133605361377491) (lf 133605361377491)) (lf 141304224653501) (lf 1134986279256260624))) (node (node (node (lf 1409359877) (lf 1116985074618007576) (lf 1409359877) (lf 1409359877)) (node (lf 35737416622121) (lf 9150593972437638709312) (lf 35737416622121) (lf 35737416622121)) (node (lf 139103053766869) (lf 945837291111579668) (lf 139103053766869) (lf 139103053766869)) (lf 3522845)) (node (node (lf 82209907356971112272592904) (lf 1116985074618007580) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 33539064487979) (lf 134153237331976) (lf 33539064487979) (lf 33539064487979)) (node (lf 1941613) (lf 91264834388006) (lf 1941613) (lf 1941613)) (lf 3391835)) (node (node (lf 51131384569869) (lf 7822284270745919422504) (lf 51131384569869) (lf 51131384569869)) (node (lf 119860593516682) (lf 120959097602118) (lf 119860593516682) (lf 119860593516682)) (node (lf 16577880247) (lf 8707809059874974351416) (lf 16577880247) (lf 16577880247)) (lf 11678277678)) (node (node (lf 100617059360903) (lf 113262583201856) (lf 100617059360903) (lf 100617059360903)) (node (lf 134705007206611) (lf 909828284765110280) (lf 134705007206611) (lf 134705007206611)) (lf 1007711) (lf 783705507516235792))) (node (node (node (lf 11208417415) (lf 15033171992) (lf 11208417415) (lf 11208417415)) (node (lf 102816619585683) (lf 9298140911126400680014) (lf 102816619585683) (lf 102816619585683)) (node (lf 6510321745) (lf 7748479269057321205780) (lf 6510321745) (lf 6510321745)) (lf 3260715)) (node (node (lf 12013723795) (lf 864791188308672540) (lf 12013723795) (lf 12013723795)) (node (lf 1548349) (lf 122605479182356) (lf 1548349) (lf 1548349)) (node (lf 1076488969238724782) (lf 990889780730806320) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3482023)) (node (node (lf 1564833) (lf 9298122875837170237480) (lf 1564833) (lf 1564833)) (node (lf 1695823) (lf 122609640030288) (lf 1695823) (lf 1695823)) (node (lf 2056315) (lf 1098989367538090058) (lf 2056315) (lf 2056315)) (lf 864793393975787578)) (node (node (lf 31338833158153) (lf 136353669906516) (lf 31338833158153) (lf 31338833158153)) (node (lf 8120885333) (lf 6789068428839538032652) (lf 8120885333) (lf 8120885333)) (lf 2023615) (lf 7896071233846752313360))) (node (node (node (lf 11476885643) (lf 1116998268757737496) (lf 11476885643) (lf 11476885643)) (node (lf 101717107957927) (lf 1135023662652325972) (lf 101717107957927) (lf 101717107957927)) (node (lf 1892515) (lf 765702099828031524) (lf 1892515) (lf 1892515)) (lf 3326265)) (node (node (lf 116558232961156) (lf 1117009263874179100) (lf 116558232961156) (lf 116558232961156)) (node (lf 1564855) (lf 1004403882979688484) (lf 1564855) (lf 1564855)) (node (lf 16577880275) (lf 5369282608) (lf 16577880275) (lf 16577880275)) (lf 3539325)) (node (node (lf 2214797329) (lf 7822284274044454305838) (lf 2214797329) (lf 2214797329)) (node (lf 7584096337) (lf 1099008059235991647) (lf 7584096337) (lf 7584096337)) (lf 68727329235005) (lf 119857707090010)) (node (node (lf 15771984011) (lf 8265006136212335362102) (lf 15771984011) (lf 15771984011)) (node (lf 104576584825608357357961242) (lf 990868890009862156) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 17249050817) (lf 8043744265628499492880)))) (node (node (node (node (lf 1106053) (lf 136347495137304) (lf 1106053) (lf 1106053)) (node (lf 26941189349391) (lf 9298086860234290741312) (lf 26941189349391) (lf 26941189349391)) (node (lf 6510321749) (lf 738671708118220820) (lf 6510321749) (lf 6510321749)) (lf 3457297)) (node (node (lf 11745222795) (lf 136347495825432) (lf 11745222795) (lf 11745222795)) (node (lf 66524816023577) (lf 122606552645640) (lf 66524816023577) (lf 66524816023577)) (node (lf 7315742763) (lf 828753594659766310) (lf 7315742763) (lf 7315742763)) (lf 3408207)) (node (node (lf 6107144219) (lf 105564391079976) (lf 6107144219) (lf 6107144219)) (node (lf 12027736550504854511682) (lf 909832140437930040) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 138555110105330) (lf 8117414170323392626744) (lf 138555110105330) (lf 138555110105330)) (lf 1335324)) (node (node (lf 1315106069458231330) (lf 123157516910646) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1089990970819895442) (lf 828753594659684360) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 139104664395965) (lf 1008885487810871312))) (node (node (node (lf 2483200005) (lf 927837185984806936) (lf 2483200005) (lf 2483200005)) (node (lf 62126769446959) (lf 7896161339924160348238) (lf 62126769446959) (lf 62126769446959)) (node (lf 138553297944788) (lf 6789203541226405904404) (lf 138553297944788) (lf 138553297944788)) (lf 3522847)) (node (node (lf 87970662170764) (lf 95665028186140) (lf 87970662170764) (lf 87970662170764)) (node (lf 94902964506261946789871642) (lf 105012756086796) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16980484331) (lf 1098969576328790054) (lf 16980484331) (lf 16980484331)) (lf 3408225)) (node (node (lf 85837127663781805736280076) (lf 9298023796645367906344) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 6241787979) (lf 134155384815686) (lf 6241787979) (lf 6241787979)) (node (lf 9150697582724241866934) (lf 909830484191166524) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 12214362166)) (node (node (lf 8486285992611741450374) (lf 123158187999296) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16443482325) (lf 103359462211592) (lf 16443482325) (lf 16443482325)) (lf 115457138689183988937637950) (lf 105562780467216))) (node (node (node (lf 9740061023700435124228) (lf 864791188308672536) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 837769598262853778) (lf 1117005965339525198) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 123709958095008) (lf 1098959680724058132) (lf 123709958095008) (lf 123709958095008)) (lf 3440943)) (node (node (lf 1220629) (lf 1008911876090232860) (lf 1220629) (lf 1220629)) (node (lf 68723839311901) (lf 122605479264276) (lf 68723839311901) (lf 68723839311901)) (node (lf 13577312605488510795824) (lf 909828284765110320) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3277173)) (node (node (lf 1564827) (lf 9150593959243499175976) (lf 1564827) (lf 1564827)) (node (lf 131405532717199) (lf 129757338239056) (lf 131405532717199) (lf 131405532717199)) (node (lf 16980599027) (lf 1062970465587003472) (lf 16980599027) (lf 16980599027)) (lf 963875884313002048)) (node (node (lf 11342766245) (lf 14362214486) (lf 11342766245) (lf 11342766245)) (node (lf 8120885273) (lf 9002677717688710758412) (lf 8120885273) (lf 8120885273)) (lf 2105473) (lf 9298023783451228373008))) (node (node (node (lf 1155085) (lf 1008919572671741976) (lf 1155085) (lf 1155085)) (node (lf 100617327796375) (lf 9298140915524447191126) (lf 100617327796375) (lf 100617327796375)) (node (lf 133056612319394) (lf 90164651491364) (lf 133056612319394) (lf 133056612319394)) (lf 3350935)) (node (node (lf 1677910023) (lf 117655261069340) (lf 1677910023) (lf 1677910023)) (node (lf 96716463925156082222497824) (lf 105014500917286) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16309182643) (lf 1062960569982206000) (lf 16309182643) (lf 16309182643)) (lf 3506559)) (node (node (lf 6509830161) (lf 9150449847353957941294) (lf 6509830161) (lf 6509830161)) (node (lf 1728595) (lf 828739301008310280) (lf 1728595) (lf 1728595)) (lf 114852675792889672658288700) (lf 79166716444688)) (node (node (lf 11476967565) (lf 9150593966940080570422) (lf 11476967565) (lf 11476967565)) (node (lf 120410684874907) (lf 828739301948194828) (lf 120410684874907) (lf 120410684874907)) (lf 1157563659344150720) (lf 9298122862643030704144)))) (node (node (node (node (lf 1138823) (lf 819747494782369816) (lf 1138823) (lf 1138823)) (node (lf 91277957943850287122137102) (lf 9298113881832055013440) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6510321693) (lf 6936723450620822208532) (lf 6510321693) (lf 6510321693)) (lf 3195157)) (node (node (lf 13892968591) (lf 11274616860) (lf 13892968591) (lf 13892968591)) (node (lf 106115288719529) (lf 14965850120) (lf 106115288719529) (lf 106115288719529)) (node (lf 15906726091) (lf 945847186716229670) (lf 15906726091) (lf 15906726091)) (lf 3162451)) (node (node (lf 12550627467) (lf 123156577386536) (lf 12550627467) (lf 12550627467)) (node (lf 1663051) (lf 945860937456959544) (lf 1663051) (lf 1663051)) (node (lf 8121147479) (lf 909828285167910968) (lf 8121147479) (lf 8121147479)) (lf 113260637044764)) (node (node (lf 92370051022980) (lf 105565599039546) (lf 92370051022980) (lf 92370051022980)) (node (lf 7852433491) (lf 103358119936008) (lf 7852433491) (lf 7852433491)) (lf 9445872513900345000124) (lf 7822176171160722800656))) (node (node (node (lf 11074183301) (lf 1116988373152940056) (lf 11074183301) (lf 11074183301)) (node (lf 62125695639569) (lf 8043744299713359953998) (lf 62125695639569) (lf 62125695639569)) (node (lf 778331) (lf 828743700665794580) (lf 778331) (lf 778331)) (lf 3309861)) (node (node (lf 1204243) (lf 13825064988) (lf 1204243) (lf 1204243)) (node (lf 103916399648923) (lf 122604942393356) (lf 103916399648923) (lf 103916399648923)) (node (lf 7584211023) (lf 6936777505910978658346) (lf 7584211023) (lf 7584211023)) (lf 3514795)) (node (node (lf 778273) (lf 927833889731887144) (lf 778273) (lf 778273)) (node (lf 6241738765) (lf 1004418179181199434) (lf 6241738765) (lf 6241738765)) (node (lf 16712130805) (lf 1098981670956695612) (lf 16712130805) (lf 16712130805)) (lf 15033720928)) (node (node (lf 26940786663461) (lf 116562057658446) (lf 26940786663461) (lf 26940786663461)) (node (lf 1098999269653364884) (lf 1098981670956531720) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2105567) (lf 119856431841296))) (node (node (node (lf 1138699) (lf 864793387331960856) (lf 1138699) (lf 1138699)) (node (lf 8929061901273685835922) (lf 8265105231896812109908) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 843877) (lf 1062930883168305172) (lf 843877) (lf 843877)) (lf 3162419)) (node (node (lf 83418980732527781374738436) (lf 963883575726948380) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16980123837) (lf 990873288258060308) (lf 16980123837) (lf 16980123837)) (node (lf 1990771) (lf 1062950674377408560) (lf 1990771) (lf 1990771)) (lf 3449251)) (node (node (lf 1564815) (lf 102266258800686) (lf 1564815) (lf 1564815)) (node (lf 130856783569038) (lf 1004423677276291154) (lf 130856783569038) (lf 130856783569038)) (lf 16846315739) (lf 981897979403911246)) (node (node (lf 1400875) (lf 136354072559706) (lf 1400875) (lf 1400875)) (node (lf 8120967193) (lf 747674507178983436) (lf 8120967193) (lf 8120967193)) (lf 8658034801) (lf 8265069165716397735952))) (node (node (node (lf 9731940491) (lf 963886874261880856) (lf 9731940491) (lf 9731940491)) (node (lf 9076653869361651925142) (lf 1117010363386036310) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1892455) (lf 990882084149395492) (lf 1892455) (lf 1892455)) (lf 3473729)) (node (node (lf 14429642899) (lf 123152819290140) (lf 14429642899) (lf 14429642899)) (node (lf 106115557171361) (lf 105015708942384) (lf 106115557171361) (lf 106115557171361)) (node (lf 68727597867093) (lf 134148203872304) (lf 68727597867093) (lf 68727597867093)) (lf 927831143100301328)) (node (node (lf 15101075617) (lf 9298086850338686091310) (lf 15101075617) (lf 15101075617)) (node (lf 102158438002440724053245970) (lf 81367081844744) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 139105067245757) (lf 819734300642705424)) (node (node (lf 15906201741) (lf 9150449853951027707962) (lf 15906201741) (lf 15906201741)) (node (lf 9224371956933029609626) (lf 8117396131735627300876) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3260675) (lf 1116971880479064080)))) (node (node (node (node (lf 1335435) (lf 954855485616750616) (lf 1335435) (lf 1335435)) (node (lf 1071961176664260774) (lf 9150548936441364922432) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 68725718556701) (lf 828743699055116308) (lf 68725718556701) (lf 68725718556701)) (lf 3375389)) (node (node (lf 26939175837705) (lf 963862685005709340) (lf 26939175837705) (lf 26939175837705)) (node (lf 105565532897448) (lf 122609640030216) (lf 105565532897448) (lf 105565532897448)) (node (lf 16846250187) (lf 6936777503711955402790) (lf 16846250187) (lf 16846250187)) (lf 3342675)) (node (node (lf 33537051025421) (lf 7084369471799921393704) (lf 33537051025421) (lf 33537051025421)) (node (lf 120410416439435) (lf 990896933999181884) (lf 120410416439435) (lf 120410416439435)) (node (lf 16712130791) (lf 990893079265935416) (lf 16712130791) (lf 16712130791)) (lf 11275624488)) (node (node (lf 100617059377319) (lf 123157785346106) (lf 100617059377319) (lf 100617059377319)) (node (lf 6241820693) (lf 120952453464072) (lf 6241820693) (lf 6241820693)) (lf 1056879) (lf 95667175669776))) (node (node (node (lf 2617319431) (lf 13825064984) (lf 2617319431) (lf 2617319431)) (node (lf 11216124835161333628944) (lf 9298122896727891165262) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 1827035) (lf 9002839851673342902292) (lf 1827035) (lf 1827035)) (lf 3309863)) (node (node (lf 10134659219) (lf 15033171996) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150620029098) (lf 1004392886789505044) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16040943791) (lf 990885382684540970) (lf 16040943791) (lf 16040943791)) (lf 3285391)) (node (node (lf 86441664369572614215221262) (lf 954855487496159272) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7315529741) (lf 1062972121162809418) (lf 7315529741) (lf 7315529741)) (node (lf 141303956283577) (lf 129749620490310) (lf 141303956283577) (lf 141303956283577)) (lf 864791194952532022)) (node (node (lf 26940786663433) (lf 138552290541646) (lf 26940786663433) (lf 26940786663433)) (node (lf 122060220809366) (lf 134148203872264) (lf 122060220809366) (lf 122060220809366)) (lf 2056415) (lf 138548129792016))) (node (node (node (lf 10403029131) (lf 963875879145439256) (lf 10403029131) (lf 10403029131)) (node (lf 65424633258023) (lf 1008922872280514644) (lf 65424633258023) (lf 65424633258023)) (node (lf 942115) (lf 747687701318516772) (lf 942115) (lf 942115)) (lf 3359031)) (node (node (lf 10000416900) (lf 963886874261880860) (lf 10000416900) (lf 10000416900)) (node (lf 516151) (lf 1098959680724262932) (lf 516151) (lf 516151)) (node (lf 16577896691) (lf 103359462211632) (lf 16577896691) (lf 16577896691)) (lf 3375485)) (node (node (lf 2214830105) (lf 123156980039726) (lf 2214830105) (lf 2214830105)) (node (lf 5436465169) (lf 1099000918718709842) (lf 5436465169) (lf 5436465169)) (lf 16846119099) (lf 1008923975214694486)) (node (node (lf 11745452171) (lf 138553498501216) (lf 11745452171) (lf 11745452171)) (node (lf 1794139) (lf 76970511958028) (lf 1794139) (lf 1794139)) (lf 8657969217) (lf 8265096187314162008080))) (node (node (node (lf 1140973575) (lf 1135023662652096536) (lf 1140973575) (lf 1140973575)) (node (lf 35737953558569) (lf 9150593986731289870426) (lf 35737953558569) (lf 35737953558569)) (node (lf 1892519) (lf 828752496758816804) (lf 1892519) (lf 1892519)) (lf 3162439)) (node (node (lf 31337759301641) (lf 95668786282536) (lf 31337759301641) (lf 31337759301641)) (node (lf 9445602264933595545760) (lf 14965932080) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13724918087124272316500) (lf 1099008059235991600) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 1335320)) (node (node (lf 352291) (lf 9150548926545760272430) (lf 352291) (lf 352291)) (node (lf 118211795902611) (lf 1098959680723648520) (lf 118211795902611) (lf 118211795902611)) (lf 141304224719085) (lf 963849490866044944)) (node (node (lf 15906349197) (lf 9150593969139103825978) (lf 15906349197) (lf 15906349197)) (node (lf 6510321755) (lf 945832893065330700) (lf 6510321755) (lf 6510321755)) (lf 3350935) (lf 100059182235672))))) (node (node (node (node (node (lf 155653) (lf 117653515763736) (lf 155653) (lf 155653)) (node (lf 129754989887628) (lf 8265069192104676802624) (lf 129754989887628) (lf 129754989887628)) (node (lf 8389369947) (lf 738671705970737172) (lf 8389369947) (lf 8389369947)) (lf 3293449)) (node (node (lf 9731956871) (lf 1117012562409111576) (lf 9731956871) (lf 9731956871)) (node (lf 66524279136281) (lf 76972189384712) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892521) (lf 990882084149657636) (lf 1892521) (lf 1892521)) (lf 3162443)) (node (node (lf 3825410057) (lf 9297942731852075089960) (lf 3825410057) (lf 3825410057)) (node (lf 680003) (lf 134148203995184) (lf 680003) (lf 680003)) (node (lf 139104664576213) (lf 7453331383668640809016) (lf 139104664576213) (lf 139104664576213)) (lf 10939662360)) (node (node (lf 1466531) (lf 105565330604086) (lf 1466531) (lf 1466531)) (node (lf 1089990970954121427) (lf 90165322481672) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 141304224522429) (lf 9663905808))) (node (node (node (lf 2483101701) (lf 1134999473395925016) (lf 2483101701) (lf 2483101701)) (node (lf 26941189333009) (lf 9298167925027583557696) (lf 26941189333009) (lf 26941189333009)) (node (lf 139103322218709) (lf 990873288056373268) (lf 139103322218709) (lf 139103322218709)) (lf 3359007)) (node (node (lf 82209907429036952849072140) (lf 1134999473395925020) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 67624059232307) (lf 134148203995144) (lf 67624059232307) (lf 67624059232307)) (node (lf 68727060930661) (lf 945847186716491814) (lf 68727060930661) (lf 68727060930661)) (lf 3490139)) (node (node (lf 85835946946058649289785356) (lf 8265006128515753967656) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 128656686538890) (lf 122610311200838) (lf 128656686538890) (lf 128656686538890)) (node (lf 16577781975) (lf 9002956965054864048184) (lf 16577781975) (lf 16577781975)) (lf 11677491246)) (node (node (lf 127005875364007) (lf 116561118134336) (lf 127005875364007) (lf 127005875364007)) (node (lf 121510330785941) (lf 101160438923272) (lf 121510330785941) (lf 121510330785941)) (lf 974959) (lf 9150368766067990708240))) (node (node (node (lf 91269532598407) (lf 917528) (lf 91269532598407) (lf 91269532598407)) (node (lf 133603213631667) (lf 1008919573745631310) (lf 133603213631667) (lf 133603213631667)) (node (lf 106390194929471084095471648) (lf 8707709960891962720276) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3309867)) (node (node (lf 12013756563) (lf 1116992771199516700) (lf 12013756563) (lf 12013756563)) (node (lf 35738222026781) (lf 909832138022010900) (lf 35738222026781) (lf 35738222026781)) (node (lf 62129722499121) (lf 1062947375842476080) (lf 62129722499121) (lf 62129722499121)) (lf 3506545)) (node (node (lf 1826977) (lf 8265123222106065813544) (lf 1826977) (lf 1826977)) (node (lf 44535523139655) (lf 120952655151184) (lf 44535523139655) (lf 44535523139655)) (node (lf 8389615707) (lf 990907372917112912) (lf 8389615707) (lf 8389615707)) (lf 927843788759089210)) (node (node (lf 31339370061833) (lf 138552693194836) (lf 31339370061833) (lf 31339370061833)) (node (lf 5839167513) (lf 6936642381429482881036) (lf 5839167513) (lf 5839167513)) (lf 1958111) (lf 8265006115321614434320))) (node (node (node (lf 13624369291) (lf 1135012667535654936) (lf 13624369291) (lf 13624369291)) (node (lf 101717107957911) (lf 8265123247394833252438) (lf 101717107957911) (lf 101717107957911)) (node (lf 1990891) (lf 801730896981262372) (lf 1990891) (lf 1990891)) (lf 3359035)) (node (node (lf 14228299908) (lf 1135023662652096540) (lf 14228299908) (lf 14228299908)) (node (lf 1564847) (lf 90166329475108) (lf 1564847) (lf 1564847)) (node (lf 16577880243) (lf 129749620408368) (lf 16577880243) (lf 16577880243)) (lf 3359103)) (node (node (lf 4362346521) (lf 7896071250339426730030) (lf 4362346521) (lf 4362346521)) (node (lf 6510223377) (lf 666609712007053320) (lf 6510223377) (lf 6510223377)) (lf 68726792364093) (lf 123156241973344)) (node (node (lf 102816082649227) (lf 864791191529979958) (lf 102816082649227) (lf 102816082649227)) (node (lf 104576584825608357357895706) (lf 1062926485121531916) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 17249018081) (lf 8265105194513416765456)))) (node (node (node (node (lf 1138821) (lf 138546786828312) (lf 1138821) (lf 1138821)) (node (lf 25841409253391) (lf 7896161332227578953792) (lf 25841409253391) (lf 25841409253391)) (node (lf 68725987057749) (lf 9002749779680795328532) (lf 68725987057749) (lf 68725987057749)) (lf 3490065)) (node (node (lf 13892706443) (lf 138546787516440) (lf 13892706443) (lf 13892706443)) (node (lf 66524279021593) (lf 12818186248) (lf 66524279021593) (lf 66524279021593)) (node (lf 7181262891) (lf 846767993437683750) (lf 7181262891) (lf 7181262891)) (lf 3457359)) (node (node (lf 6107389979) (lf 113260972589096) (lf 6107389979) (lf 6107389979)) (node (lf 12027664488512300269574) (lf 105015709139000) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136355885498580) (lf 8707709980683172020280) (lf 136355885498580) (lf 136355885498580)) (lf 100066497314844)) (node (node (lf 10773348921001831055364) (lf 12214730806) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1089990970954113170) (lf 91264834125832) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 139104127525053) (lf 6420223621556246741008))) (node (node (node (lf 10000375941) (lf 963865983540641816) (lf 10000375941) (lf 10000375941)) (node (lf 62125695688721) (lf 8043735292514105196622) (lf 62125695688721) (lf 62125695688721)) (node (lf 138553499295956) (lf 6936804515414115024916) (lf 138553499295956) (lf 138553499295956)) (lf 3178789)) (node (node (lf 9731948684) (lf 12214255644) (lf 9731948684) (lf 9731948684)) (node (lf 94905178124558541550665754) (lf 1004403881369075724) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16913375466) (lf 846770192460939306) (lf 16913375466) (lf 16913375466)) (lf 3440993)) (node (node (lf 85837127663780156267462668) (lf 7822347321140702724136) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 7315529803) (lf 111057050402890) (lf 7315529803) (lf 7315529803)) (node (lf 2039929) (lf 8117477222917199183932) (lf 2039929) (lf 2039929)) (lf 12483584058)) (node (node (lf 8486322021408760414342) (lf 12885819456) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14832803989) (lf 945859281344233480) (lf 14832803989) (lf 14832803989)) (lf 2105595) (lf 113259361976336))) (node (node (node (lf 9740061028098481635332) (lf 1008906378532012056) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1089973376620322978) (lf 1135020364117442638) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1153045214564941984) (lf 9002920916466635718676) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3506479)) (node (node (lf 15944596496403) (lf 105560632983580) (lf 15944596496403) (lf 15944596496403)) (node (lf 12953559227) (lf 945837291984273428) (lf 12953559227) (lf 12953559227)) (node (lf 111225898279995991998988336) (lf 101160438923312) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3309941)) (node (node (lf 1826971) (lf 9298167911833444024360) (lf 1826971) (lf 1826971)) (node (lf 130856783569098) (lf 134148203995216) (lf 130856783569098) (lf 130856783569098)) (node (lf 16980599019) (lf 1098999263142838352) (lf 16980599019) (lf 16980599019)) (lf 1008911880586788928)) (node (node (lf 12416524455) (lf 138552827412566) (lf 12416524455) (lf 12416524455)) (node (lf 8120967253) (lf 738667307924226060) (lf 8120967253) (lf 8120967253)) (lf 8658067569) (lf 7822347307946563190800))) (node (node (node (lf 15944059559947) (lf 113257214492696) (lf 15944059559947) (lf 15944059559947)) (node (lf 135801968418983) (lf 1008923971792142422) (lf 135801968418983) (lf 135801968418983)) (node (lf 7852630117) (lf 909817289648767012) (lf 7852630117) (lf 7852630117)) (lf 3375425)) (node (node (lf 3691192343) (lf 1008926169741606940) (lf 3691192343) (lf 3691192343)) (node (lf 96718788228421268288241696) (lf 860288695038050342) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9224480056519836713138) (lf 115454224498736) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3539327)) (node (node (lf 6510092321) (lf 9298023799943902789678) (lf 6510092321) (lf 6510092321)) (node (lf 50033618231379) (lf 846753699786227720) (lf 50033618231379) (lf 50033618231379)) (lf 114852675792889672121417788) (lf 756683904919994384)) (node (node (lf 15906201765) (lf 1116992771199991862) (lf 15906201765) (lf 15906201765)) (node (lf 9224371956933029675210) (lf 7453313345080875483148) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3162371) (lf 8265123208911926280208)))) (node (node (node (node (lf 1204359) (lf 837761893560287256) (lf 1204359) (lf 1204359)) (node (lf 131403384971431) (lf 8043744292016778559552) (lf 131403384971431) (lf 131403384971431)) (node (lf 68725987057693) (lf 9002758786880050085908) (lf 68725987057693) (lf 68725987057693)) (lf 3277077)) (node (node (lf 7600842263877932630150) (lf 864783491727163420) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 136902151184567) (lf 111063492804616) (lf 136902151184567) (lf 136902151184567)) (node (lf 15906726059) (lf 990883183661023270) (lf 15906726059) (lf 15906726059)) (lf 3195219)) (node (node (lf 14698111115) (lf 11275206696) (lf 14698111115) (lf 14698111115)) (node (lf 6107553867) (lf 1004418177973239864) (lf 6107553867) (lf 6107553867)) (node (lf 8121147447) (lf 8117477220718175928376) (lf 8121147447) (lf 8121147447)) (lf 123156241842204)) (node (node (lf 1368103) (lf 113262180548666) (lf 1368103) (lf 1368103)) (node (lf 5704933397) (lf 111055640854536) (lf 5704933397) (lf 5704933397)) (lf 9445872513899808129212) (lf 8264898028930557345808))) (node (node (node (lf 1220741) (lf 12214255640) (lf 1220741) (lf 1220741)) (node (lf 62126769446929) (lf 8265105228598277226574) (lf 62126769446929) (lf 62126769446929)) (node (lf 778327) (lf 7748461254658811691028) (lf 778327) (lf 778327)) (lf 3326245)) (node (node (lf 3422724115) (lf 14227767324) (lf 3422724115) (lf 3422724115)) (node (lf 138001394393267) (lf 1004423672578670604) (lf 138001394393267) (lf 138001394393267)) (node (lf 7584210991) (lf 828755795293700138) (lf 7584210991) (lf 7584210991)) (lf 3539297)) (node (node (lf 221199) (lf 9298086847040151207976) (lf 221199) (lf 221199)) (node (lf 7315480589) (lf 990902981514461258) (lf 7315480589) (lf 7315480589)) (node (lf 136905775554745) (lf 8707854098070271393852) (lf 136905775554745) (lf 136905775554745)) (lf 1335408)) (node (node (lf 31338833174565) (lf 123159127523406) (lf 31338833174565) (lf 31338833174565)) (node (lf 1761367) (lf 115454224498696) (lf 1761367) (lf 1761367)) (lf 2105535) (lf 123154966773776))) (node (node (node (lf 2885787659) (lf 102262098051096) (lf 2885787659) (lf 2885787659)) (node (lf 1499191) (lf 963886876006727764) (lf 1499191) (lf 1499191)) (node (lf 942181) (lf 1098959680724140052) (lf 942181) (lf 942181)) (lf 3227955)) (node (node (lf 10182981046451145187346) (lf 981897974504865820) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 138551351550138) (lf 1004423673115541524) (lf 138551351550138) (lf 138551351550138)) (node (lf 7852679251) (lf 1098979471933243440) (lf 7852679251) (lf 7852679251)) (lf 3539321)) (node (node (lf 1826959) (lf 105564793733166) (lf 1826959) (lf 1826959)) (node (lf 1071978770998050958) (lf 1062964968028889170) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 16846315707) (lf 1008919577168183374)) (node (node (lf 10994736881380318601250) (lf 138553095848026) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1549304248956272724) (lf 747674509326467084) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 8658034785) (lf 9150512881256066826256))) (node (node (node (lf 9731940485) (lf 1008922871206674456) (lf 9731940485) (lf 9731940485)) (node (lf 9076653869361651826838) (lf 1135024762163953750) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6912794663) (lf 1062939679261065252) (lf 6912794663) (lf 6912794663)) (lf 3506497)) (node (node (lf 12282159239) (lf 1117015860944044060) (lf 12282159239) (lf 12282159239)) (node (lf 141300197728441) (lf 111063492804656) (lf 141300197728441) (lf 141300197728441)) (node (lf 112434676557187077582389332) (lf 1062964968028782640) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 954852740864573456)) (node (node (lf 123158188531856) (lf 954858786031042606) (lf 123158188531856) (lf 123158188531856)) (node (lf 102158438020455122562727954) (lf 828743699054886920) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 139105067180253) (lf 864770297587499024)) (node (node (lf 12684927117) (lf 7896134307331279798330) (lf 12684927117) (lf 12684927117)) (node (lf 9224371956382669815962) (lf 8707691942095406694412) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3285391) (lf 1134986279256981520)))) (node (node (node (node (lf 1335443) (lf 963862685005709336) (lf 1335443) (lf 1335443)) (node (lf 1071961176664260750) (lf 8265123235300205346880) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8389369885) (lf 846758097833033748) (lf 8389369885) (lf 8389369885)) (lf 3391773)) (node (node (lf 44531361882121) (lf 981877083783626780) (lf 44531361882121) (lf 44531361882121)) (node (lf 136352328261814) (lf 120959097602056) (lf 136352328261814) (lf 136352328261814)) (node (lf 16846250155) (lf 6936804525309719674918) (lf 16846250155) (lf 16846250155)) (lf 3178841)) (node (node (lf 33537050976269) (lf 9150404808059149271080) (lf 33537050976269) (lf 33537050976269)) (node (lf 129206509461643) (lf 111063492804678) (lf 129206509461643) (lf 129206509461643)) (node (lf 16712130775) (lf 1062950674377605176) (lf 16712130775) (lf 16712130775)) (lf 864783498371137576)) (node (node (lf 96218610196615) (lf 12483166266) (lf 96218610196615) (lf 96218610196615)) (node (lf 7852433429) (lf 129749620228104) (lf 7852433429) (lf 7852433429)) (lf 1056863) (lf 7084333429808762830864))) (node (node (node (lf 4764803079) (lf 14227767320) (lf 4764803079) (lf 4764803079)) (node (lf 1466419) (lf 8265123242996786741326) (lf 1466419) (lf 1466419)) (node (lf 1827031) (lf 846758098504220692) (lf 1827031) (lf 1827031)) (lf 3506473)) (node (node (lf 10403094675) (lf 917532) (lf 10403094675) (lf 10403094675)) (node (lf 9224227824150620029082) (lf 105013292957716) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16040911055) (lf 1062942977796210730) (lf 16040911055) (lf 16040911055)) (lf 3375473)) (node (node (lf 1319067) (lf 9298113868637915480104) (lf 1319067) (lf 1319067)) (node (lf 7315628045) (lf 1098989372571549770) (lf 7315628045) (lf 7315628045)) (node (lf 16712114361) (lf 134148203872326) (lf 16712114361) (lf 16712114361)) (lf 927841589735833654)) (node (node (lf 31338833174537) (lf 117661971955796) (lf 31338833174537) (lf 31338833174537)) (node (lf 1108007568553951382) (lf 990907372917112840) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2056383) (lf 7084369458605781860368))) (node (node (node (lf 11476770955) (lf 981890277923356696) (lf 11476770955) (lf 11476770955)) (node (lf 93694038668630720082395158) (lf 9150593983432754987092) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 106994141370981130044981282) (lf 6789149506826970382372) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424567)) (node (node (lf 116558232961156) (lf 981901273039798300) (lf 116558232961156) (lf 116558232961156)) (node (lf 516143) (lf 1099000914557960212) (lf 516143) (lf 516143)) (node (lf 16846332147) (lf 945859281344233520) (lf 16846332147) (lf 16846332147)) (lf 3391869)) (node (node (lf 2214830097) (lf 11677859886) (lf 2214830097) (lf 2214830097)) (node (lf 62128917192783) (lf 1062970465587028060) (lf 62128917192783) (lf 62128917192783)) (lf 2072701) (lf 117658683834454)) (node (node (lf 15772016811) (lf 16643981424) (lf 15772016811) (lf 15772016811)) (node (lf 51133398278219) (lf 909804095509233676) (lf 51133398278219) (lf 51133398278219)) (lf 8657838145) (lf 954842293356625936))) (node (node (node (lf 3154255887) (lf 981902372551442456) (lf 3154255887) (lf 3154255887)) (node (lf 35737953558553) (lf 9298167939321234718810) (lf 35737953558553) (lf 35737953558553)) (node (lf 16040911015) (lf 846766895268331556) (lf 16040911015) (lf 16040911015)) (lf 3211591)) (node (node (lf 31337759285257) (lf 7084333443002902364200) (lf 31337759285257) (lf 31337759285257)) (node (lf 1153027620231151776) (lf 115461539381296) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 13724936101522781798484) (lf 828760193340211250) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 548888)) (node (node (lf 417827) (lf 1008901981559586862) (lf 417827) (lf 417827)) (node (lf 133605361361107) (lf 747687700647411720) (lf 133605361361107) (lf 133605361361107)) (lf 141304224719069) (lf 1008885487810838544)) (node (node (lf 103365502861452) (lf 1116994970223247418) (lf 103365502861452) (lf 103365502861452)) (node (lf 53332555816989) (lf 990868890010124300) (lf 53332555816989) (lf 53332555816989)) (lf 3178761) (lf 102258473926680))))) (node (node (node (node (node (lf 155655) (lf 123151744991256) (lf 155655) (lf 155655)) (node (lf 1433647) (lf 927847083871420480) (lf 1433647) (lf 1433647)) (node (lf 6241869853) (lf 6789140490831622602772) (lf 6241869853) (lf 6241869853)) (lf 3326217)) (node (node (lf 11745239183) (lf 123152819290136) (lf 11745239183) (lf 11745239183)) (node (lf 35737953443865) (lf 122605478772744) (lf 35737953443865) (lf 35737953443865)) (node (lf 2039977) (lf 1062939679261327396) (lf 2039977) (lf 2039977)) (lf 3391821)) (node (node (lf 1269787) (lf 100066832859176) (lf 1269787) (lf 1269787)) (node (lf 1745029) (lf 105015709057080) (lf 1745029) (lf 1745029)) (node (lf 139104933028053) (lf 846777890384609336) (lf 139104933028053) (lf 139104933028053)) (lf 136350381572120)) (node (node (lf 1351717) (lf 113261912113206) (lf 1351717) (lf 1351717)) (node (lf 981902380739747986) (lf 990882084149297160) (lf 981902380739747986) (lf 981902380739747986)) (lf 139104664527069) (lf 864770297587531792))) (node (node (node (lf 1409392645) (lf 11677319192) (lf 1409392645) (lf 1409392645)) (node (lf 62125695688745) (lf 1116998268758130752) (lf 62125695688745) (lf 62125695688745)) (node (lf 123160135155924) (lf 1062930883168043028) (lf 123160135155924) (lf 123160135155924)) (lf 3440927)) (node (node (lf 82209907429036952849072136) (lf 11677319196) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 32439015923739) (lf 134155384815624) (lf 32439015923739) (lf 32439015923739)) (node (lf 7584194661) (lf 990883183661285414) (lf 7584194661) (lf 7584194661)) (lf 3318163)) (node (node (lf 85837127537679366701088780) (lf 864783494948585512) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 128657491845258) (lf 134153237332038) (lf 128657491845258) (lf 128657491845258)) (node (lf 16577781943) (lf 8707854095871248138296) (lf 16577781943) (lf 16577781943)) (lf 1116988376039227438)) (node (node (lf 6715398561535624495238) (lf 117660629778496) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 16443416787) (lf 1062950674377408520) (lf 16443416787) (lf 16443416787)) (lf 974943) (lf 100065222246416))) (node (node (node (lf 22541666230281) (lf 16643981336) (lf 22541666230281) (lf 22541666230281)) (node (lf 133602945163411) (lf 9150593980134220103758) (lf 133602945163411) (lf 133602945163411)) (node (lf 141302345474209) (lf 9002857866071852417044) (lf 141302345474209) (lf 141302345474209)) (lf 3326251)) (node (node (lf 14161436819) (lf 954865381221548060) (lf 14161436819) (lf 14161436819)) (node (lf 68723839311931) (lf 1004413777510744084) (lf 68723839311931) (lf 68723839311931)) (node (lf 13577380161132323242064) (lf 846777889042399280) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3539313)) (node (node (lf 1269911) (lf 9298140890235679752232) (lf 1269911) (lf 1269911)) (node (lf 100949364644900102929465358) (lf 122610311200848) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389615675) (lf 1062964968028782672) (lf 8389615675) (lf 8389615675)) (lf 1008908582051905594)) (node (node (lf 10920724719606218145828) (lf 119861129461846) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 8120967255) (lf 666609716033650700) (lf 8120967255) (lf 8120967255)) (lf 1958079) (lf 864770300809052176))) (node (node (node (lf 13624500363) (lf 963883575726948376) (lf 13624500363) (lf 13624500363)) (node (lf 135802102669491) (lf 981902374027870294) (lf 135802102669491) (lf 135802102669491)) (node (lf 1925283) (lf 828752495148138532) (lf 1925283) (lf 1925283)) (lf 3506491)) (node (node (lf 1237015) (lf 981902372551442460) (lf 1237015) (lf 1237015)) (node (lf 1581121) (lf 122606553006116) (lf 1581121) (lf 1581121)) (node (lf 16846315731) (lf 111056043720752) (lf 16846315731) (lf 16846315731)) (lf 3383707)) (node (node (lf 6509830169) (lf 8265006131814288850990) (lf 6509830169) (lf 6509830169)) (node (lf 7583965201) (lf 738667307118723080) (lf 7583965201) (lf 7583965201)) (lf 114852675792889672658419804) (lf 1117015863829921888)) (node (node (lf 8633913991695749628042) (lf 9150449851752004452406) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 121510733439179) (lf 1098955282677366796) (lf 121510733439179) (lf 121510733439179)) (lf 17249018049) (lf 963849492611383312)))) (node (node (node (node (lf 1204357) (lf 783718697226534936) (lf 1204357) (lf 1204357)) (node (lf 61026049810471) (lf 954868681635692608) (lf 61026049810471) (lf 61026049810471)) (node (lf 53332555767837) (lf 747678905225494548) (lf 53332555767837) (lf 53332555767837)) (lf 3522833)) (node (node (lf 11745222791) (lf 1135043453861691416) (lf 11745222791) (lf 11745222791)) (node (lf 11511308765289750265880) (lf 105015708942344) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 16040960235) (lf 91264163119142) (lf 16040960235) (lf 16040960235)) (lf 3490127)) (node (node (lf 12550627475) (lf 116559507521576) (lf 12550627475) (lf 12550627475)) (node (lf 12027736546106338197510) (lf 101161445752888) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 138554908754132) (lf 101160439038008) (lf 138554908754132) (lf 138554908754132)) (lf 102265520603164)) (node (node (lf 1315106069256880132) (lf 136351656640566) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1744981) (lf 990883183660941320) (lf 1744981) (lf 1744981)) (lf 9445872513900345131228) (lf 92368640737296))) (node (node (node (lf 11074117765) (lf 1008901980485435416) (lf 11074117765) (lf 11074117765)) (node (lf 35737416572945) (lf 954876378217087054) (lf 35737416572945) (lf 35737416572945)) (node (lf 1826911) (lf 828743699994705940) (lf 1826911) (lf 1826911)) (lf 3195173)) (node (node (lf 10738606222) (lf 12482723868) (lf 10738606222) (lf 10738606222)) (node (lf 94905178124558541550600218) (lf 909832137485139980) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1957999) (lf 93463857463338) (lf 1957999) (lf 1957999)) (lf 3473761)) (node (node (lf 85837127663781805736230924) (lf 8043708250025619996712) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 5436432397) (lf 122609103142986) (lf 5436432397) (lf 5436432397)) (node (lf 8121131065) (lf 990895278289190972) (lf 8121131065) (lf 8121131065)) (lf 12886237248)) (node (node (lf 8486322024707295297670) (lf 136352327729216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 134705007206549) (lf 990895278289027080) (lf 134705007206549) (lf 134705007206549)) (lf 2105591) (lf 116557896908816))) (node (node (node (lf 9740061028098951421958) (lf 100063074762776) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1089971177395601554) (lf 9298276019115222040654) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1153045214564941984) (lf 945837291111841812) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3178801)) (node (node (lf 15944596496389) (lf 1116998268757737500) (lf 15944596496389) (lf 15944596496389)) (node (lf 139101174472891) (lf 1004418175557320724) (lf 139101174472891) (lf 139101174472891)) (node (lf 13577380161132323012656) (lf 945857082320945200) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3342709)) (node (node (lf 1237135) (lf 1134999473396514856) (lf 1237135) (lf 1237135)) (node (lf 122059683872910) (lf 134155384815696) (lf 122059683872910) (lf 122059683872910)) (node (lf 16980599003) (lf 1099008059235991632) (lf 16980599003) (lf 16980599003)) (lf 105564055928896)) (node (node (lf 12416524453) (lf 123159932829786) (lf 12416524453) (lf 12416524453)) (node (lf 6510256153) (lf 6789140486433576091660) (lf 6510256153) (lf 6510256153)) (lf 8658067553) (lf 7896134284241535614992))) (node (node (node (lf 15944059559941) (lf 1117005965339246616) (lf 15944059559941) (lf 15944059559941)) (node (lf 7010591510958326464662) (lf 9150593984532266614870) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7315693605) (lf 90165322580004) (lf 7315693605) (lf 7315693605)) (lf 3408193)) (node (node (lf 5838921751) (lf 1117012562409111580) (lf 5838921751) (lf 5838921751)) (node (lf 96718788228421268288176160) (lf 93464864358442) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 2007157) (lf 120952453726256) (lf 2007157) (lf 2007157)) (lf 89619861569552)) (node (node (lf 12953329809) (lf 7822347324439237607470) (lf 12953329809) (lf 12953329809)) (node (lf 102158438020456222141603906) (lf 76971182751752) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 139105067245805) (lf 783705503086870544)) (node (node (lf 12684976269) (lf 8265006138411358617658) (lf 12684976269) (lf 12684976269)) (node (lf 8191345281055680184474) (lf 828739302619283468) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3187075) (lf 1008885488885170192)))) (node (node (node (node (lf 1335431) (lf 864783491727163416) (lf 1335431) (lf 1335431)) (node (lf 131403384938639) (lf 8265105220901695832128) (lf 131403384938639) (lf 131403384938639)) (node (lf 8389369941) (lf 6936741465019331723284) (lf 8389369941) (lf 8389369941)) (lf 3293461)) (node (node (lf 1187857) (lf 927833887449874460) (lf 1187857) (lf 1187857)) (node (lf 136901614297257) (lf 122609103093768) (lf 136901614297257) (lf 136901614297257)) (node (lf 16040943819) (lf 1062940778772693030) (lf 16040943819) (lf 16040943819)) (lf 3277139)) (node (node (lf 14698373275) (lf 136350717116456) (lf 14698373275) (lf 14698373275)) (node (lf 99740291233317385788735498) (lf 1062954527768805432) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986667575) (lf 8707773031077955321912) (lf 7986667575) (lf 7986667575)) (lf 10939662364)) (node (node (lf 88859811084653856798556166) (lf 116560715481146) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 64327135158293) (lf 5369102344) (lf 64327135158293) (lf 64327135158293)) (lf 9335178535360133824700) (lf 756683909751963664))) (node (node (node (lf 1351813) (lf 12482723864) (lf 1351813) (lf 1351813)) (node (lf 11215908654132681310224) (lf 963883577471844430) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 778319) (lf 8117396136133673811988) (lf 778319) (lf 778319)) (lf 3162407)) (node (node (lf 5570207763) (lf 14362001436) (lf 5570207763) (lf 5570207763)) (node (lf 138001260109979) (lf 1062972117002059788) (lf 138001260109979) (lf 138001260109979)) (node (lf 7449731119) (lf 846770193803214890) (lf 7449731119) (lf 7449731119)) (lf 3309923)) (node (node (lf 778267) (lf 7896161319033439420456) (lf 778267) (lf 778267)) (node (lf 7315628113) (lf 1004423676739420234) (lf 7315628113) (lf 7315628113)) (node (lf 16712130745) (lf 115454224498758) (lf 16712130745) (lf 16712130745)) (lf 16644333688)) (node (node (lf 22542605918217) (lf 13825343566) (lf 22542605918217) (lf 22542605918217)) (node (lf 5839151175) (lf 120952453726216) (lf 5839151175) (lf 5839151175)) (lf 2056439) (lf 9664593936))) (node (node (node (lf 5033517067) (lf 1135009369000722456) (lf 5033517067) (lf 5033517067)) (node (lf 31339772796967) (lf 9150548947436481200212) (lf 31339772796967) (lf 31339772796967)) (node (lf 876647) (lf 8707854076080038838292) (lf 876647) (lf 876647)) (lf 3277107)) (node (node (lf 10182981044251920580612) (lf 1008919572671741980) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 532543) (lf 1062930883168428052) (lf 532543) (lf 532543)) (node (lf 7852679219) (lf 103358791122992) (lf 7852679219) (lf 7852679219)) (lf 3187075)) (node (node (lf 8191210140627507527822) (lf 116559910174766) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 6510223439) (lf 1098993770618060882) (lf 6510223439) (lf 6510223439)) (lf 16846250203) (lf 113260637323342)) (node (node (lf 10994736874783047434250) (lf 15033303136) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1549291054145634328) (lf 828739301008605196) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 8658034753) (lf 9298086833846011674640))) (node (node (node (lf 79174300680324) (lf 116555749425176) (lf 79174300680324) (lf 79174300680324)) (node (lf 9076653868811560468630) (lf 9298276023513268551766) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1958119) (lf 1098968476816900132) (lf 1958119) (lf 1958119)) (lf 3522881)) (node (node (lf 14429642887) (lf 1135030259721961500) (lf 14429642887) (lf 14429642887)) (node (lf 869299194305118368) (lf 12818448432) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 13724936103172250681444) (lf 1062970465587003440) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 1008895936393117712)) (node (node (lf 303139) (lf 8265105211006091182126) (lf 303139) (lf 303139)) (node (lf 120410953392339) (lf 846758097832804360) (lf 120410953392339) (lf 120410953392339)) (lf 139105067180221) (lf 927820693310210064)) (node (node (lf 15906349221) (lf 9298113878533520130106) (lf 15906349221) (lf 15906349221)) (node (lf 1810525) (lf 846753701128798220) (lf 1810525) (lf 1810525)) (lf 3293443) (lf 92361661317144)))) (node (node (node (node (lf 729663413244969092) (lf 1008898681950502936) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 1071961176664227982) (lf 9150566950839874437184) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 123709890978005) (lf 81368558469140) (lf 123709890978005) (lf 123709890978005)) (lf 3473693)) (node (node (lf 44533509398541) (lf 1008898681950502940) (lf 44533509398541) (lf 44533509398541)) (node (lf 136351858475176) (lf 122610311200776) (lf 136351858475176) (lf 136351858475176)) (node (lf 15772246187) (lf 828753596270444582) (lf 15772246187) (lf 15772246187)) (lf 3277145)) (node (node (lf 51129237020685) (lf 7084387486198430908456) (lf 51129237020685) (lf 51129237020685)) (node (lf 129207314768011) (lf 122609103093830) (lf 129207314768011) (lf 129207314768011)) (node (lf 16712130743) (lf 1098979471933440056) (lf 16712130743) (lf 16712130743)) (lf 92369916395560)) (node (node (lf 127005338443943) (lf 136351925076026) (lf 127005338443943) (lf 127005338443943)) (node (lf 64327672045589) (lf 134148203610120) (lf 64327672045589) (lf 64327672045589)) (lf 1007735) (lf 7895990169053459496976))) (node (node (node (lf 4765048839) (lf 14362001432) (lf 4765048839) (lf 4765048839)) (node (lf 63225878470707) (lf 981897975981359182) (lf 63225878470707) (lf 63225878470707)) (node (lf 1827023) (lf 7453331363877431509012) (lf 1827023) (lf 1827023)) (lf 3162411)) (node (node (lf 12013707411) (lf 16643981340) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150619963546) (lf 860288693830090772) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16040911023) (lf 846774590507466800) (lf 16040911023) (lf 16040911023)) (lf 3441009)) (node (node (lf 1319063) (lf 8265105207707556298792) (lf 1319063) (lf 1319063)) (node (lf 12249124504285802479628) (lf 1098989367538212938) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 17249018041) (lf 990902974870585418) (lf 17249018041) (lf 17249018041)) (lf 1008906383028650038)) (node (node (lf 31339370061861) (lf 123159530176596) (lf 31339370061861) (lf 31339370061861)) (node (lf 135254830145686) (lf 6051198665889813790732) (lf 135254830145686) (lf 135254830145686)) (lf 2023663) (lf 9150404794865009737744))) (node (node (node (lf 13624254603) (lf 1008911876090232856) (lf 13624254603) (lf 13624254603)) (node (lf 93696104730989123407855638) (lf 9298167936022699835476) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925351) (lf 747687703466000420) (lf 1925351) (lf 1925351)) (lf 3506487)) (node (node (lf 14228299922) (lf 1008922871206674460) (lf 14228299922) (lf 14228299922)) (node (lf 1581247) (lf 105014366699556) (lf 1581247) (lf 1581247)) (node (lf 16443662547) (lf 990895278289027120) (lf 16443662547) (lf 16443662547)) (lf 3416479)) (node (node (lf 4362346525) (lf 136351119769646) (lf 4362346525) (lf 4362346525)) (node (lf 53331750412305) (lf 1062972122370768988) (lf 53331750412305) (lf 53331750412305)) (lf 68727329366109) (lf 1117010366271782998)) (node (node (lf 12550758539) (lf 16912449648) (lf 12550758539) (lf 12550758539)) (node (lf 67626206978123) (lf 76971183046668) (lf 67626206978123) (lf 67626206978123)) (lf 17249050873) (lf 9150539902853831098384))) (node (node (node (lf 5301739535) (lf 1008923970718318616) (lf 5301739535) (lf 5301739535)) (node (lf 66524816023607) (lf 1117015860944175200) (lf 66524816023607) (lf 66524816023607)) (node (lf 16577781927) (lf 90165322760228) (lf 16577781927) (lf 16577781927)) (lf 3260743)) (node (node (lf 1677893641) (lf 7822203205952626606120) (lf 1677893641) (lf 1677893641)) (node (lf 1153027620231119008) (lf 120959097602096) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13724936103172250566740) (lf 945853783786258482) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 105564055535640)) (node (node (lf 1351843) (lf 9150593962542034059310) (lf 1351843) (lf 1351843)) (node (lf 120410819158163) (lf 90163174998024) (lf 120410819158163) (lf 120410819158163)) (lf 141304224719037) (lf 79172353589264)) (node (node (lf 129754989936804) (lf 7822347334334842257472) (lf 129754989936804) (lf 129754989936804)) (node (lf 6241869909) (lf 1062926485121794060) (lf 6241869909) (lf 6241869909)) (lf 3211529) (lf 105557411463192))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7516422168) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941189349415) (lf 9150512907644345892928) (lf 26941189349415) (lf 26941189349415)) (node (lf 68725718605853) (lf 6936714443421567451156) (lf 68725718605853) (lf 68725718605853)) (lf 3408145)) (node (node (lf 13892722831) (lf 1117015860944044056) (lf 13892722831) (lf 13892722831)) (node (lf 66524816023593) (lf 105014366601224) (lf 66524816023593) (lf 66524816023593)) (node (lf 16644882600) (lf 1098968476817162276) (lf 16644882600) (lf 16644882600)) (lf 3359055)) (node (node (lf 3959660571) (lf 102265856147496) (lf 3959660571) (lf 3959660571)) (node (lf 1736836) (lf 122607895101496) (lf 1736836) (lf 1736836)) (node (lf 1135043461982863572) (lf 7748479288848530505784) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 92369915805724)) (node (node (lf 1315073083908046852) (lf 116560447045686) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1089988771796639890) (lf 91262686642184) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 139104664527037) (lf 954842291477118992))) (node (node (node (lf 2483134469) (lf 864786790262095896) (lf 2483134469) (lf 2483134469)) (node (lf 35737416622097) (lf 1135012667536048192) (lf 35737416622097) (lf 35737416622097)) (node (lf 138553499295962) (lf 1098959680723877908) (lf 138553499295962) (lf 138553499295962)) (lf 3490079)) (node (node (lf 82209907429036952849055752) (lf 864786790262095900) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 67623924949035) (lf 666609717040283660) (lf 67623924949035) (lf 67623924949035)) (node (lf 8389533805) (lf 1062940778772955174) (lf 8389533805) (lf 8389533805)) (lf 3375457)) (node (node (lf 85837127663781805736280084) (lf 9150449844055423057960) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1053962173398212746) (lf 134148203995206) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16577650871) (lf 103359462293564) (lf 16577650871) (lf 16577650871)) (lf 12214255651)) (node (node (lf 8486322024707362447522) (lf 119859653066816) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14295916693) (lf 909830483788398600) (lf 14295916693) (lf 14295916693)) (lf 909407) (lf 102264245534736))) (node (node (node (lf 9739988966106397196292) (lf 16912449560) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 133603213598867) (lf 9298167932724164952142) (lf 133603213598867) (lf 133603213598867)) (node (lf 140752589668572) (lf 81369229738004) (lf 140752589668572) (lf 140752589668572)) (lf 3359023)) (node (node (lf 7748434236364146507923) (lf 954868679756480540) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723570860061) (lf 81370236452884) (lf 68723570860061) (lf 68723570860061)) (node (lf 13577380161132323242032) (lf 101159767834672) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3178869)) (node (node (lf 1269903) (lf 1008898683024703528) (lf 1269903) (lf 1269903)) (node (lf 100949364644900102929432590) (lf 129749620613200) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8255135803) (lf 1098993765584617552) (lf 8255135803) (lf 8255135803)) (lf 102265521045562)) (node (node (lf 101716168335525) (lf 123159664394326) (lf 101716168335525) (lf 101716168335525)) (node (lf 6510272537) (lf 8117234002149041668108) (lf 6510272537) (lf 6510272537)) (lf 9445859000902036996286) (lf 9150449830861283524624))) (node (node (node (lf 7453250302387237781643) (lf 981897974504865816) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101717107859607) (lf 9150566962934502342742) (lf 101717107859607) (lf 101717107859607)) (node (lf 1990819) (lf 846766893926055972) (lf 1990819) (lf 1990819)) (lf 3522875)) (node (node (lf 1677910035) (lf 1008923970718318620) (lf 1677910035) (lf 1677910035)) (node (lf 35738222010417) (lf 1098968476817285156) (lf 35738222010417) (lf 35738222010417)) (node (lf 16846315699) (lf 990902974870536240) (lf 16846315699) (lf 16846315699)) (lf 3408255)) (node (node (lf 4362346513) (lf 864786793483468846) (lf 4362346513) (lf 4362346513)) (node (lf 62128917192721) (lf 76969035268104) (lf 62128917192721) (lf 62128917192721)) (lf 114852675792889672658419772) (lf 136350381572208)) (node (node (lf 12684976293) (lf 8265096208204882935862) (lf 12684976293) (lf 12684976293)) (node (lf 138003407855819) (lf 6936804511016068513804) (lf 138003407855819) (lf 138003407855819)) (lf 17248821441) (lf 9150548910053085855760)))) (node (node (node (node (lf 1335429) (lf 11274616856) (lf 1335429) (lf 1335429)) (node (lf 91277957943850287122169870) (lf 9150539929242110165056) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8389402717) (lf 6789149498030877360148) (lf 8389402717) (lf 8389402717)) (lf 3178773)) (node (node (lf 13892706439) (lf 783718697226534940) (lf 13892706439) (lf 13892706439)) (node (lf 11511308769138242289688) (lf 122607894986760) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 16846266603) (lf 91264834207782) (lf 16846266603) (lf 16846266603)) (lf 3539279)) (node (node (lf 14698111123) (lf 117659019165736) (lf 14698111123) (lf 14698111123)) (node (lf 12027736550504384708614) (lf 122607895183416) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 138555110105300) (lf 1062950674377523256) (lf 138555110105300) (lf 138555110105300)) (lf 105564055535644)) (node (node (lf 11342749829) (lf 138550679928886) (lf 11342749829) (lf 11342749829)) (node (lf 6241820755) (lf 101158828245000) (lf 6241820755) (lf 6241820755)) (lf 9445872513900345131196) (lf 7084306408210998558736))) (node (node (node (lf 1155205) (lf 95665028186136) (lf 1155205) (lf 1155205)) (node (lf 62126769446953) (lf 9298113889528636407886) (lf 62126769446953) (lf 62126769446953)) (node (lf 794719) (lf 7453313349478921994260) (lf 794719) (lf 794719)) (lf 3260709)) (node (node (lf 10738606220) (lf 12885426204) (lf 10738606220) (lf 10738606220)) (node (lf 103916399648939) (lf 76972189941772) (lf 103916399648939) (lf 103916399648939)) (node (lf 7584211047) (lf 1062942977795948586) (lf 7584211047) (lf 7584211047)) (lf 3490145)) (node (node (lf 270363) (lf 8265069178910537269288) (lf 270363) (lf 270363)) (node (lf 7315628107) (lf 945866985240674378) (lf 7315628107) (lf 7315628107)) (node (lf 13872528070710259515448) (lf 1062952873400860732) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 14227767363)) (node (node (lf 1384489) (lf 138551351017536) (lf 1384489) (lf 1384489)) (node (lf 16443416725) (lf 1062952873400696840) (lf 16443416725) (lf 16443416725)) (lf 2105583) (lf 117657408552976))) (node (node (node (lf 9740061028098951421956) (lf 1116992771199516696) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1089973376418857106) (lf 8043744303011894837332) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 140752589668512) (lf 990873288056635412) (lf 140752589668512) (lf 140752589668512)) (lf 3244337)) (node (node (lf 46731190542357) (lf 954876376337989660) (lf 46731190542357) (lf 46731190542357)) (node (lf 16980091067) (lf 990896931314827284) (lf 16980091067) (lf 16980091067)) (node (lf 13577380161132188794928) (lf 990893079265738800) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3252619)) (node (node (lf 1564823) (lf 100067235512366) (lf 1564823) (lf 1564823)) (node (lf 1071978770998050958) (lf 990907379560972370) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16980598971) (lf 9003074078436385194076) (lf 16980598971) (lf 16980598971)) (lf 1116998271643877440)) (node (node (lf 101166412513444) (lf 14630649946) (lf 101166412513444) (lf 101166412513444)) (node (lf 8120868889) (lf 738667310071709708) (lf 8120868889) (lf 8120868889)) (lf 8658067521) (lf 8043708236831480463376))) (node (node (node (lf 1946296333) (lf 1135020364117164056) (lf 1946296333) (lf 1946296333)) (node (lf 9076653869361651925158) (lf 9298167937122211463254) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7852564517) (lf 945846087204601892) (lf 7852564517) (lf 7852564517)) (lf 3440961)) (node (node (lf 12282159251) (lf 1135026961187029020) (lf 12282159251) (lf 12282159251)) (node (lf 96718788228421268019740704) (lf 105015306240048) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 68727597867109) (lf 129749620490288) (lf 68727597867109) (lf 68727597867109)) (lf 10939924496)) (node (node (lf 15100813457) (lf 9150512897748741242926) (lf 15100813457) (lf 15100813457)) (node (lf 102157552558725185994768402) (lf 738671705165299720) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 139105067245789) (lf 9663873040)) (node (node (lf 15906349227) (lf 864793390553235514) (lf 15906349227) (lf 15906349227)) (node (lf 9224371956933029675162) (lf 7748461250260765179916) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3219847) (lf 9150593946049359642640)))) (node (node (node (node (lf 1204363) (lf 927833887449874456) (lf 1204363) (lf 1204363)) (node (lf 855780147877691534) (lf 963875880890449984) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6241820701) (lf 9002776801278559600660) (lf 6241820701) (lf 6241820701)) (lf 3326229)) (node (node (lf 26939175854089) (lf 954855485616750620) (lf 26939175854089) (lf 26939175854089)) (node (lf 136902151184553) (lf 6375997448) (lf 136902151184553) (lf 136902151184553)) (node (lf 16040943787) (lf 1098969576328527910) (lf 16040943787) (lf 16040943787)) (lf 3293523)) (node (node (lf 981886983751221386) (lf 138549740404776) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 129207314800843) (lf 103360469008444) (lf 129207314800843) (lf 129207314800843)) (node (lf 16712130803) (lf 945857082321141816) (lf 16712130803) (lf 16712130803)) (lf 783718705078321192)) (node (node (lf 88859811120682653817520134) (lf 119859250413626) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7852499029) (lf 115454224236552) (lf 7852499029) (lf 7852499029)) (lf 9445872510601273245884) (lf 9297915697060171284496))) (node (node (node (lf 1105927) (lf 12885426200) (lf 1105927) (lf 1105927)) (node (lf 11216124826914795094032) (lf 9150548944137946316878) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1843423) (lf 8707691946493453205524) (lf 1843423) (lf 1843423)) (lf 3227943)) (node (node (lf 5570453523) (lf 14630469660) (lf 5570453523) (lf 5570453523)) (node (lf 7010609527555859234970) (lf 1098955282677751820) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16040943823) (lf 8117414162626811232298) (lf 16040943823) (lf 16040943823)) (lf 3342691)) (node (node (lf 188431) (lf 8265096200508301541416) (lf 188431) (lf 188431)) (node (lf 6241787917) (lf 1062960575552520266) (lf 6241787917) (lf 6241787917)) (node (lf 17249018101) (lf 120952453726278) (lf 17249018101) (lf 17249018101)) (lf 16912769148)) (node (node (lf 31339370061863) (lf 136353267253326) (lf 31339370061863) (lf 31339370061863)) (node (lf 135254830145746) (lf 129749620490248) (lf 135254830145746) (lf 135254830145746)) (lf 2056431) (lf 136349106503696))) (node (node (node (lf 9597722763) (lf 927847081589604376) (lf 9597722763) (lf 9597722763)) (node (lf 30239992635415) (lf 8265123246295321624660) (lf 30239992635415) (lf 30239992635415)) (node (lf 942183) (lf 9003074038853966594068) (lf 942183) (lf 942183)) (lf 3309875)) (node (node (lf 10182981046451145187332) (lf 1117005965339246620) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 516155) (lf 1098983322371915796) (lf 516155) (lf 516155)) (node (lf 7718199347) (lf 909830483788398640) (lf 7718199347) (lf 7718199347)) (lf 3219847)) (node (node (lf 1318945) (lf 117659421818926) (lf 1318945) (lf 1318945)) (node (lf 7583965263) (lf 1098993765584724050) (lf 7583965263) (lf 7583965263)) (lf 16846250171) (lf 1008922875703066708)) (node (node (lf 12550791339) (lf 136354475212896) (lf 12550791339) (lf 12550791339)) (node (lf 1549304248956256280) (lf 846753699786522636) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 8657969249) (lf 7896161305839299887120))) (node (node (node (lf 1171471) (lf 1117009263874179096) (lf 1171471) (lf 1171471)) (node (lf 1515577) (lf 1008926170815397978) (lf 1515577) (lf 1515577)) (node (lf 2023655) (lf 801730898994544676) (lf 2023655) (lf 2023655)) (lf 3547567)) (node (node (lf 14429905047) (lf 136347495825436) (lf 14429905047) (lf 14429905047)) (node (lf 1153027620231151800) (lf 6375997488) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 13724936103172250681428) (lf 1098999263142838320) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 89619862257680)) (node (node (lf 319523) (lf 963865985285799982) (lf 319523) (lf 319523)) (node (lf 133605092925651) (lf 81369229328392) (lf 133605092925651) (lf 133605092925651)) (lf 139105067049149) (lf 954842291477086224)) (node (node (lf 15906152589) (lf 963872582355566650) (lf 15906152589) (lf 15906152589)) (node (lf 53332555817045) (lf 76971183226892) (lf 53332555817045) (lf 53332555817045)) (lf 3326211) (lf 229400)))) (node (node (node (node (lf 872488965) (lf 92366493253656) (lf 872488965) (lf 872488965)) (node (lf 8781505959233624260750) (lf 1008911877164236864) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 139103322218715) (lf 81369229557780) (lf 139103322218715) (lf 139103322218715)) (lf 3490077)) (node (node (lf 44533509398537) (lf 92366493253660) (lf 44533509398537) (lf 44533509398537)) (node (lf 136352328261800) (lf 129749620613128) (lf 136352328261800) (lf 136352328261800)) (node (lf 9224444023324234301610) (lf 846767994779959334) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3293529)) (node (node (lf 51131384569877) (lf 7600923341861002149928) (lf 51131384569877) (lf 51131384569877)) (node (lf 128657491869899) (lf 6375997510) (lf 128657491869899) (lf 128657491869899)) (node (lf 16577880279) (lf 8117513249515194957880) (lf 16577880279) (lf 16577880279)) (lf 11677319203)) (node (node (lf 100616656707719) (lf 138550948364346) (lf 100616656707719) (lf 100616656707719)) (node (lf 14832804051) (lf 846777889042399240) (lf 14832804051) (lf 14832804051)) (lf 1007727) (lf 8264925050528321617936))) (node (node (node (lf 11208351879) (lf 14630469656) (lf 11208351879) (lf 11208351879)) (node (lf 11289920813158002606098) (lf 9150566958536455831630) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1843297) (lf 846758099175309332) (lf 1843297) (lf 1843297)) (lf 3244331)) (node (node (lf 14161191059) (lf 16912449564) (lf 14161191059) (lf 14161191059)) (node (lf 9224227823600260169882) (lf 1004403881905946644) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040714415) (lf 97861903990832) (lf 16040714415) (lf 16040714415)) (lf 3457393)) (node (node (lf 1319055) (lf 9150548923247225389096) (lf 1319055) (lf 1319055)) (node (lf 1495254456089575436) (lf 115455096930384) (lf 1495254456089575436) (lf 1495254456089575436)) (node (lf 1153058410315284664) (lf 1062960569982255178) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 100066497790006)) (node (node (lf 26940786647049) (lf 14227996756) (lf 26940786647049) (lf 26940786647049)) (node (lf 6510272597) (lf 666609713886167052) (lf 6510272597) (lf 6510272597)) (lf 2023647) (lf 7822284257551779889168))) (node (node (node (lf 11476787339) (lf 105560632983576) (lf 11476787339) (lf 11476787339)) (node (lf 93696104730989123407757334) (lf 1117009263874408532) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990887) (lf 8117315080136474017828) (lf 1990887) (lf 1990887)) (lf 3277113)) (node (node (lf 116558232961156) (lf 116555749425180) (lf 116558232961156) (lf 116558232961156)) (node (lf 1564859) (lf 860288694903832612) (lf 1564859) (lf 1564859)) (node (lf 16443662515) (lf 1098981670956531760) (lf 16443662515) (lf 16443662515)) (lf 3506557)) (node (node (lf 6509830173) (lf 138550143057966) (lf 6509830173) (lf 6509830173)) (node (lf 62127843434513) (lf 1098999263142862940) (lf 62127843434513) (lf 62127843434513)) (lf 68727329366077) (lf 1008926174237950042)) (node (node (lf 15772115115) (lf 138555109113976) (lf 15772115115) (lf 15772115115)) (node (lf 51133398212635) (lf 945832893065068556) (lf 51133398212635) (lf 51133398212635)) (lf 17249050849) (lf 9298113855443775946768))) (node (node (node (lf 5301985295) (lf 117655261069336) (lf 5301985295) (lf 5301985295)) (node (lf 31339772715033) (lf 9298276029010826690656) (lf 31339772715033) (lf 31339772715033)) (node (lf 2040039) (lf 909817290051633188) (lf 2040039) (lf 2040039)) (lf 3293511)) (node (node (lf 3825410069) (lf 8264925063722461151272) (lf 3825410069) (lf 3825410069)) (node (lf 581699) (lf 120952655151152) (lf 581699) (lf 581699)) (node (lf 139104933028083) (lf 990889780731052082) (lf 139104933028083) (lf 139104933028083)) (lf 117658683621400)) (node (node (lf 1368227) (lf 1116988373153480750) (lf 1368227) (lf 1368227)) (node (lf 133604958691475) (lf 828752495148040200) (lf 133604958691475) (lf 133604958691475)) (lf 141304224653533) (lf 1116971880478343184)) (node (node (lf 129753781928076) (lf 7896134310629814681664) (lf 129753781928076) (lf 129753781928076)) (node (lf 68725718605909) (lf 1098955282677628940) (lf 68725718605909) (lf 68725718605909)) (lf 3227913) (lf 113254932381720))))))
set_option maxRecDepth 524288 in
private def p22487 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbfc186436d86060db21b7c30306dd0f8e21883e2868b10d41a246258cee189233ac6770ce9199e33b86668c1b19dc30641398d6204e230fc6b10c3d1a36358868c8cd31ac4351460b8d62182a003c669000d18ce33486328c0b19a430245f58d4a17d234fc6a50d3d1a5e35286968d7f1b0435f468b8d821a2a364c6dd0db51a8636e86a08d0b1b7434246278dca189a2fbc6e50bed1a1e37286868cc71b9433146598dca196235cc6b90d911a7635c869c8cbf1ae432f464f8d9e193a2f5c6d50bd51a4636a86908b531bac2d446b58dce16a2314c6e90b51189e37185a888b71ad422d41398c4e04e2312c6290271188e31281388bef188c09c40078bee001a2fac5f5000d17c62f880068bd717ac0034e1980660eac18342a985ae0aa2155c2d705550ab616b82ac87c310c41f04347886a0d1a1b9c30306e5212616f884881c710e407142fd82e20bf26fdc2df1bf537260b48dc89b17176c6c5438b89d20e2a6c1c2ff1b05365621c8d949acb0b7c6b2421985c6086210fc2e3043d0fae21c83ea9aab060c6aa434d887a0d321a5c43d06950d4621e835084df0b84137427385c209ca13ac2e104e90afe16f82be85730b7c15c42b785be0ada0d5c17f0355069e0bf81a6835b05fc0d6424983060922126c183049906960bf81a4877b10ec1de43bb88760eea136c2e104d909c6170827084a3060c128424b8306092a127c183049d07960c081e4876f10ec1db43b988760ee217bc2dd05ed0be616e82f885eb0b7417a43f388720fca1f7c43907dd0fb621c83ec87e310e41f84449886e1122223c437088d113621b844c9b1305f46c44d73887635ca6c2c1831b0935de1708d7684cf05fc1334e178066358a70ac0cf1381384e056803f0351384623c81aa9c1f02fc0704e0d88f206a2368c48708be142232dc6d10cb5382e30a86ca9c1300fc70381a8842b171c10a81549c0f0234044801c8897108c2254cdd9846337408d8be09c0b041c093491982be1acc09386218cee1882424c54f057120461e783cb078221f2140c2811092205413e881090930a24141891885030a2c14082871091279623c8486923716b42da858c8d6f13a435b484f9236213a493c43b0a460ef235bc0c5070d0aee16f82ba8c8b1224029845b03aa1adc33486449237249c142827b1235249e493827f13c9380e01a8306909f213c410827910c10e0e21c843b0705380623e847b0b8d37fe0eb82b8847f05ec11f4dfd845625a26fdc54f05752eee1cc83931775180e35286028d0705fc23c81a68c8f1a0c3234df980f6084215ec2df057937de16f854f05790876171821c9beb08646f9c4bd097211a26f8c10301fa2f0217ec5e705f937be6f78b8f01362f526f7c09d013e2da26f6cc1901fa2e3a6f5cdeb1bda260c144898c9bdb09ec14189ac9bd72114419827d106d37a601880d89bcf172c2b44de585be136c26f82b89bc702d401483951aea37866b880d48c2b1a9430a4ddf8b0e142230bc6690c2d377623c8daa869f10dc043834e9bb70b742f3817105f137662f085929baf1ab46eac6c10d7e13326e9c5e71ba305c417d4dcf89660b6c115807b041d37362f082fa9b97173c1754dc9885e175c1b384429b8f05b417d4dc58c7a18aa6e1c4d5073602cc06a823f015e183a6e0cdab0bba171a6dfc16f1b4d113e2f3844e9b7b14d429e85c69b7703f41cd80d49b7301540ea465183b2076c19240af8daa1942055c0af027e02aa0c8c17d006206423cdc225045e1e6a227c43702e2113a1c5c0c50715097616c825c9b170b546c54db7803a356c12282709b6b01741904db38dca191a6d8cc03036a30326d7c42f088604946d6c6a90c371b7430d4dab8a9615242344da982da369e04280ac9b4b31b464781b5172906a60bf81a89b4701741914da185ba179414982fc9b3f1264191831f003215442344d9d85ba0bf26cdc53b090d366609980a286a710f404883529b2f01741924d958aa20dec1f74d93885e05ac6c584431b2319cc357c6b10d5d363e0b680ac9b1b0b442c74d8b82d60bba6c4c0350321361e28285909b0b13a4062824c9b0711cc01e830e9b03062c36bc0490c5b18b42fec6d70bf935fe05e8d7a9afb05bc2f38d6a9af700ac06c418d82ea06326bcc55f09f517ce2f986c909f535de29380f704e135d6237818c9ae7149c07b83ba9ae318bc309c6b90c2535be29885370b8d35b609f813d043a16f413940e38a9a0fba06ec0e3001a03726b5c437089d099e23c81cb04ce01040d54d698b2e03626b3c49d00ca0c8a6b2c5570571165e05d80b902a9086e171821a86a712fc1a945958b2a16ac2cb4d538306354a34ac43d069d19fe352867e8d071b9435d46798daa1a0a2f6c5ed0cf119860be81908c7b1b5431e45f98bf2198233dc5f30d2919562f986548bdf17bc33d4d63875e0c1a10bc2e3042d18d636a86348c7f1b3c31f4d61814e357e35686098d8218226aec0f101ea00726adc0f301de00726acc439010e020c00e837d07de0fb424c832285f70b7417d4d5780f6089c05242ed85aa0bb26aac0bd049922061e683cb077e22026a9c0bd09be09325dec2610535062e0ba818a96df00fc02081548f4708a411987a296cb00bc1834b638056038200fcb6516c6007c0118bbc96c72d945b7802716c52d96010802500522d926a8c16b05d5) (q (ReplayFast.packedGroup 6 0x39e07480e7047e19542f84ea783a239be0838e6e8233263435486c90d0a1aac32d80a7020a042408389d1133a0aec11d8d8504ba0fcc2ce83110ad6046419e4ea58966175c6eb84429d4712cc2664e7b8bae104422186a90d5a1b2435f816d014e3a8417d89df0b5e129c265859f096212cc2b589b712ba0b1c0438e7a9cdf0b1c7374ea182da373274fc6a10d113a762d685b50b253a6e2ef854f0b2533261898cc89d3307240c84e978a3e171a25ac313096a0d12271c4e30b8d083e25a820e9d2b16bc10e4e93814e059c0b48e91935a374c4eb4e8f89360792746c557057937766ee80a29d17129c7424e8989661a9c3568db30d7e373c26581d109420802743c54d083e164a742c07b096636ea741c4d90a153a0608382c3025139fe16485cf05d939f60538dd3135a08cc2ec815b0966377473c4e5982b639dc1638e589cf7391c4ce4e7980f6089c05145a39b96277c05385e105f60bdc422813f04ee0a444c685a30456257425f81cb0439168e07584111b921ab435f86090d56196c2eb806f02b6028c03d895d097e08740c9825f0b4613326e5c4111b921ab435f86090d52186c35386631b66175c03784a71cf208ac4ae8091097e391c4ce82c71b9539e60ad8d990146132c163807700f612b44ce8e4712b939de20985cd088539d60eb85ab0b5e0af40a38e469ce7029c1fa83fb0b2615344e84e719c8e16dc15e4dcb8826041c2a28e271b9601a425080a7040207446e7895d03ae26740838e6f8a8a0ab2736c5cf1cd70bb4734c56b1ccf1b243364dcb8bae372c6e44e6584e637aa721c5d91c85398e0998e4e9c83151c18983e29c13076c24f40a79c12029c4eb8e411cc3177c6ff4e5f80e602aa72ac08504ee37ac72a8199031e073a72ac2771bd6066410b821d03b216f4154cd5b04e5029e4ed83611c12276c72082cf133a0b4445e8411135a1764083815d014e0b042218e250d4e1acc11486630cea257433b808504ee37ac0cc8217043a07442de82a9047609ba704c9db117a3904167899d020e0b444d6815d05821edc11986070ce6187c70485df088e0fd472a4e0993b622f472082d1135a1edc11989d706ce3822720ce4113b539760fc80aa9cb701cc038801c9cb3041c209815f0d52186c72ac06f0251390645e89df1c8239544eb4e5786ce08cc7124e55882617340af80a705820d8425384430d521ab435986c90d7e19d42b5859f0a8a132c4ce82cb135a392c36d823312ba1edc0eb8085042e06646f54e238962388a729c22700f6393a728c02b00e9393e1768e2d014539162a98e449c9b020c0564e45821a091c15f4e419c82277c45e82c113b6172c2538e450b5e179c4d682d31c9625740eb8e4904361edc0488233136e12c47214e4b896608a47214e49810a391e0eb821a9c8b276c4ef84a71c8222f422789ad1bfe1edc037823317ba07e46774e438c0e38742654e37894e172c20d81090a860c4c2b58e3707c51b862b586218c421b82720c9db06ca0d5c3db8e3f936e38f60b78e3b810e02b271cc10b07c538d66e584429b3336640944e33935a38cc48a4e118212101c4e0c54307c5029e05389db122a38d44eb83611c22276c4eb83610b92277c2f484a7081e270416086a90d9215ac2a282cb133938d605385c913b624542ef85e71c6938de33486de9c6b26b411789df094e0b0445e841b0c0e19b433886c90d7e15ac2cf84c69c4f057c7134e33908a0a7c1428cca9c631b0c2664e2f822a15641f84e21819e049a2ccc351099f16f41de44c9899e1664264460782ba364a053c9db122a029c4eb83610c0e277c708ce11117a3826160815f08223894704460786c2175c16084a7081e181c4e0c44302ca2112303c6a90d5a1b2435f856b0b3e1312053c9db122a38bc71888bd058237fc3db815b00de0d9405386070c12186c3388d93135a0b340b8899d138238826c9c5d905d9029e6c980a69c63276c4ef84a70b9638bc48a82c1117a106c42281591bfe1edc0378365008a029c303860b0d921b0c2b5859f099538be48a82311bfe1eda716c60b0ce538ae042821a9c53176c1764e279b9236b40944e258bb60bb46c8cd910885388e03e83449c43041c0944e1f825236b42214e1d8cea1b124e0c44b082e270270dc16f089938461178e0985a226b26ffc16f1ad537e625884cc9beb110c35786c29bc712fc10d4ddd9b72133230ec6090c39372e2b586c90d51370e6e48d5f01490bf616e82fc88b717d422d4d6186ce35846e44629827218a26ddc0a3099636e630686c49b6f01f405246678cce1aca6d7c0c509d2093a6c9c0451089361e2b4846b0ad535660408d58842b0b8c10a464582f219126bac2e11b6d35b60bf8e109aaf0b8c6fa4d5182f6370a427c15f1b5d1e6e0bf8e088dd700846dd46e985aa364a225c43708951b9e16d8df88dcb0b8c6ff42818502213a371c2310f351b760bf8ddc8db70b546e546d582ea378a367c48b1b711b060a08d6c8d6300a46ba46a588de063218ac5dd1b0d061e0ba818685df0b54177420f85b6083a0e9c17903a507560bc81d486030c0418a46a382ce355a221c42f08850c2617f8308861f0bfc187425f85b2097a0cbc177032d06560bb819484230b6c108425b85b2096a0c4c175031119de16a8d5085d70b5417542e985aa0ba21b8c30306e10c2e17f830a861b) (ReplayFast.packedGroup 6 0xea41cf8d6b07761a0c0e58485015a3ac4550852d16222a345848b05157a0ed407e834310c92a860a08151015a2c045aa8b3b164a2a8404f83b506861f3254dcb33159e2cbc0a8814115362c840568afd01fa0d0c04f8774955b2cbc0a785bb0b6605040a485c11c320e9c22683ef07763c0c5568b4f16422ccc1da8343163728cc1b08a34955b0cdc1948b3716362ab259bc33506522cda781c2e105c60c7c190845d002206b2597c5c502a20d4258dc329029e17041dd81490b760fbc2d98141089a3c04597844116360ed4531840511cd3c062488d969dff004403a4efd8206012a77dc2df05c6124c183800b03c93be631786b909e93bde1d48b6484a30b7c17080c509d2094277ac4910955278e512828313c5382e06a8e0b09f13bce4d5822712b53bc626f824a9ddf0b0c4cf4aeb85c20b7414d4ae995d62ba417082dd090a0a6a456c8af115a0b1445f4eed80760c3a6b8c02901aa35c40c544d78a5a025a05bc4d7016e0dc2575caeb15d23bae17082dd090a37aa774c5b30b8214fa773c18d1dcb13e4770c6b90c5d2ba677082e105c60b744c1890515d2253a770c2e105ba0a647704ee389aa13e2770c2dd15d63b7e76f827904fe20da76fc80f04f6242276ec2e105ba0a62574c22115d1391e2598e469db70b5c2a286269db319643354e4f8bb2059c1198e4e89cf06040bf821889c7139c271456b8a8a15aa4d6c01d1c0e26b276bc029030d3b56037815b02513b4e2818df29da3086c10e81db033a11a2767c5ad07793b366b5813f0d293b2e0a283f29d93008c0e0846f1d8f012c762c62d03153b0e08a855907dd3b062f1853e81030204041801c9c5b38b417742ab820e15141554df7859e37da75fc3f906260d5469e4eb3852e3aca75ec41b0dc13ace2f28d9c8dc30b1c3704e3f858e38fa332c15f0cc929fe14180eb0a26097a4fcc9f914fe23cc1638eb29d770f241e78a509d73103c20883f911dd3ade1ba83b69d6b103c208840911c53ace5228a7d14fe29e471b88f29d633ac43f783550fa53ac61b1835914893aae7558a7c9d5f12fc04883509c5305ac7144ead8a8e38e2755c35514913aa626f850a9d47059c6e785d91b6619ac1774665820e151c1fd82ad0cca04a2749c15b0b9601bc7454d9982b6182c30f8d989abf357c0514dcb8bae05a46e54e9186ea0eea744c039032d378e25f8de29cfb085c73dc14d04e939e62f3844c9ceb1afc2624e558a8615aa723c22b099538fe25386e09c6b129c712468b8d161ab2719c0f7077938962e68e3494cf0f1c5334de3812208724efc3f113b7051c34a49d7852236742d685af1319188631081288ccb187c33249d18966064c37346e1820e15143708128936f18842b449ad83b2086a4cec14707e125760cc8219042e16f44ae498d833208744aec14d04e524561ba8d72917b0b2c723484583ae1ede0488de28beb17d432145f18aae077c15e45a3828e02b204bc9db0b46025c1b083571c7e275a2d1c7b713b60d9404b411982d63892053c0bd01bd025e4ed8097014e04642d18ea1135a08a44ae8e7b0b46029c04b81191d4226b4114895d045e24542ec8e75117a395420884431b5a17c22d1c119012e39d442289d702de177c226841f1c76168c4e84845812e04640538ea11c66029c04b81191d4226b42ed88bd1caa104422186ad0d7e1aa430d8e750be2257475189da8e6b177c6b54119917a277c73c8e550836025c053873505920b1c4d6899d1ba605b46e382f51c8e275c2e485ab13b609dc4ae842f0886129c16d82250d4e2454148898d108a03ac08c8d8f00ee17da39ac8bd13be1cd44ed465583ba195239ac9b7135a173c73c8e55012e08a44ae87351cee39ee6df89d68e6b26b472a86b30cea1cd417549b79caa106c04b80a71ba6371c73a89d70b9216ac4ed80690886129c3548d2f0c3607c40948105020e26da73cce55012e029c66c82c9135a374c4eb8e7b13b53956053815f02ba3a4239ac9ad0e6a08bc11489151caa257273ac0ab012d049606781249ce701140524e4985da04a4713c61f0ce5377603e80a29b9712c403e8dba936f0af44ce45a3936e36d41898ce4812f025c4d687b70b4608cc4ed4651827e35aa2d1c8bd012e26b43db8e93014e336416482c313be267473980690b4625740eb8df7028e086c25684bf13b626dc2ec807d1bb9168e3db88bd012e26b473980691d2639e430486ad0b46275c73e89da8b47176c2088442812f276c3db80a71ba6275c45e8e931c9225743288231122a025c0348e47133a041c2088dc91c4e1a9c6e5807d0b4626da723ce7503ae0bec09d813f1ce1213e2db8e46812f08c448a8e4912ba029c6e989d71d26213c4ce810700de10447138dc90d4e372c04b8b6c909f39d44278e15827e0bea6e5c0a71ba6275c21782d7020e0b1c2fb89df0bc2211417b80eb05222632427ce7503ae0bdc0fd81c7042d194645e8e4912ba029c6e989d70bae3a4c73980690822372467686ad0c12028c03b813300fa213c4db83531b9612fc4ef821b0ca221142108e149ce722f40378bdc9c93029c6e989d70bae3a4c03d822b1c9201a40518e850c1212843568dc91cee277c2f08e729c9308ac66c85d717ba3a240908dc88343068432ac241003917c604280a70e6a01a4740899d1c92075c2db8217057a066c074c10d1cb5))) (q (ReplayFast.packedGroup 6 0x22ec161899a9fe712541914ff194fa2884114897c9fdf29ac1148a149fdb016402b815490e30f1443846ff878a1bfa7f5c3c51055168e09d85a29fd305141384fe7828e0afa7f2c50309d53f8e141894e9fc3033c4864fdf878a21fa73ec18102fe060c73e4fdd971606fc62e4fdb82fe05f40e74fd9870213aa35ac45f08c61302085c4350216151c35a4fd7827a0eea7eac27104de03cc0d44fd3829a02b27e8c14501c53f3e0bf818304dd3f366d78d728d6b1a8435a4fcb88ea121a7b6c4bb1ed93f260cc82951f513f1e0c184e908d13f1609e84ce93af0a444eb86c183321b027e1c18102fe3e2a7e0c4dd0a153efe2c4850e9f7b0ddc1db4fbb801206b274fc10b1d3e01fa7dcc0cf11493ede067812a81ef03dc13a4fb59176033c4df49199232110a49fc3c7127d3ece31c8f229f6304ec1f749eb851209ec4f54faf828a09d212ec0eb04b936462ed8d910ced3eb61e38a529d8b008c7624fab822a04341c44fa981ee09ca786cf0d0c553c8e2398f228563030c15846db82ba0b2436d412f8d4219b2096c1090c423952095c12b025e04b27d3c4131cee36b40964fa594fa22247d1c3c714e13e864da87b506ba27527cfc0970ede0a0c3d24f9d812e262c1418842926324c41aa894696f701040d541b7838606dc5bd4f999f32222452f83cd14f9281650f835514093e6e08a82be9db317540b18ed89f333e6444283cb10e93e661e883cf14b13e5e1e8884285630ac41274f958ede1ecc7c9c3d1012d18e631c867f1b053b6653f8ed905d53e462f6830e9f1f05340544f8d82da36727c5c085042d39d673a86ac9f1326ac04b8f878512210a7c2c21309813dee09d8147015108fe059823e9ab3051c6ac49ad89ce26b2768cdf31da106860c181a09d0b08ac74244f388d613ca6e5c35f1b953a4e1b28e929c9717647254e5382ce394a7b5c4751ef5220640888809d4705a47b54e418052062a25ac2331d4501fe03f84b48217042c7204e5782d2395a7bcc0f31ef10aae16382aa9cff057473f4e7782be39da225c5df08951b3e0bc86ce8cef176c33b4f8380a612240ea459787ca0c9206dc03101b503862cb80e09c67149c7194f8188ea11dc2e3425d8a2609727bfc1d71e4d3df602d805704353dee24684689ef3067c1394f77952606d40d88a8a9eeb138c1274f73887a021c0aa46ff8dfe11a27b8c15d02ce058c3b4475d8eba0f1c3b24a6d915e268c0678836910f0b0c45c48819102221c44083c314d93dbe1688ea09edb12dc2344f6b845601ec1b38d5f1b911ba62ed86e8868f01f41af84b1068d39e60b88e789ed316bc2db858c9baf12c46eb4e8182ba3a027b3c27d04f6221a7b2cabd070908fe26a823e9ec73d4c0234f618d220dc27afc3b5016d371611880a48d63137c284417582ea1ac46e286ce9ebb075c6fb492f86ae24ba781c0b507263c0a7adc39509f13d660e38d889dc33b840c54611937a0f1c4dd45fd8bfa18427abc02901a93d560bc82070d9d3d4e30286809ea300e47634f4f886e10ec795cf4d1e5621027a6c3c507a220f27a5c26104953d261c88a549ac305a46b04f47835e36221c1c3a1070513ce2ae84f2846f081c11b4f45817a03620cec19d04390f7e1d48f3887bb0f7c1ee86289e87137c05e824e9e83002c00b80d89e7f10e421e8db49d770f4475d4f3d879a28a279dc3d1146d3ce621b843908493cde26f824e9e6b156c2134f33887210f41908f3180160c1a796c86910d70d844354e6784663cb22b3ce670acd083e03f820e9e5f10dc21d843d1e5e1f8c1aa87cc9e5f0d8c21b843b087a0d645194f2d8bb212c40b3835f1bab37541774dd78bae0d9c6eb8dc89bab37543384ec59d8a013a0cac20703293cae1e489c69e5302f46f4438389ba0e0a731c439087a124418f4e4988360d94037815b0b960b241198e631c913c9e2ac811505793c9616482c710a139ae2e785431cd52ab655687ee9e0f185434b8f0701a93c8e01e81949e4311e478a4f1f86e200141874f1d8a9a0faa784c175072a134c05a86d51e121ac278dc49106453c26315862f0d221ae47844f1982ea1ac278bc45d0351127624e83249e2b09840d54f1384c2093211bc195046e193c31b4f1182ba3922369c6750da53c3e22b823e9e0b06dc7824f0d8c6a0652124c2491e17003400b80749af30e542698d789e1313e4783c3c906e13c1610382e7046936ee2538dba9e0703fc06a4edf845608cc413462d8c5a3b5a758c4dd070d2d56009800901b12d3e0818b0a9677080c0fd849303c9188e32d8622966f11742554b338a0e2cbe23184aa964b08cc1158960964312446d14b158b0a141a588cedf12092c2e01d804a961300a407d81c11d8d2c16231850895fb016c0f24af3893a01940f24ae980120c1a55ec00d060d2a4e5748a9315792b3e187845706e12b0e33d867c9107220c1fc8886957b0b84171868305c20b740e584851bd62c2a556c3c907a21f8a3f7c7e70efe0f1c3f747718ee209f43b94aa181fa012a54dc5fb00952a4e17082e315260c1c00481a5090606b2549c2e105c60b745978aad15261a0c23c81cb090a06b40088323092237ac5468af1157a2c5407e84c310852a4e55685b302822a842268a9b06522b0c0a88141152602b4579844101fa027c3bd4aa1955a2cbc0a781510b66050417085c105c6) (q (ReplayFast.packedGroup 6 0x27b644389ec92cb252c203889c91ff259447f4d7988d635e2749c22b1d25387624b8e1c8f0b05843c24ea78a3a3f2212ec28304b93a2e28f8fbc97d7178c6ff4a598a4e3ea21eec43107b9252605a8f0690ef0d9474540e781d6039a3aec9490b251c1619c832b17d51c0643b8a5a8dff1bfc3ae87048dff1bfc38083c90eb11bfe1e886fe92933bdc101431f892a0c7a49ec949127a0f2440e487590ea296273ac5b70b7a0eec737c14507dd24c6202841114ad24be4988361125d25ce110822f12e525ee1618852898f131c615487592f621d46fac3bf10fd25ee1e68fac92cb2594110822f12f5285650a8a20927f175c6fa84ca92470e7c70148ff91fe248a410c93f10420f1440d493f87a224fa53eca7d185538fe1e1893c9c4f175c73a84429c3b11ec7c24a4586ae2912263ce1d098d364e6c98a7d9c3a29f222dc03d08b5383e0c0817d03f923f647e8921045224e268ac1bf0dad2e1e0e08b86943f11bc67c41a988f606a21d1c02b0746383a27dc4d309f5259650f822512c923fe4a3822911fd32761618d14971732747138b8b1705389e0dd81c118b9327664e8c79036a2e8a710c4b71b2e40525c5c1b31715323601d80391919387e2748e26994311b40c549e9807600e4650496393d2258a68ac1071e2120265f9832d1a2901fe1ab807e8ff31fe44044963a022400a3fcc2890ff1212e7b389630512212a615c5d905dd285650a83c910b929f62ec84ca824b056409244c78bb2131a52ac0fd185521de52a83c710ed21c62ec84c70b3b38746c942ad8b3a0ab2408cebb102221c443949e9a022058c0ae8804918701a40fd43e18a86042420383e09013230c13d880892ff02fc27546679cee199c73749639ece27a24a7c3611d5501861bd842a80bf17142e1849703ca018402f8154905f10842c647ed82d201bc2088e1e8f772fb404c8ba28c3b06040be81fa832f00f40cb4083810616bc2de861d12fe0a4417b8d9d05fa0b2c09e82711b5e406c4b1809707a2407236cc4191c4119663318ea68c3b020c30e82c112fe0b2c16886d9012e258c32c898b0456253a32cc7ed1176256c4cd89dd020e196430c87ba8fdb08ac452822b0ba205841e8901d1cf20fd40378e3e8db31dbc3d287b5012e0f443d98e790f721e0c1fa85d10f321e9c32c86d90f87129c2b546598cb2198c53f82071cdd187630e8dd31bfa020c6e987f08f83108c2c8461d8c3a1f0404185af0fda1e7c17d813d0f851fb63e0896307a218763e080830b5e16f43d1882f05f604f430e47c1810616bc2de87c10f3e0bec09e87ec8f83020c53e87c10b5e0bec09e8083204929f604185af0f460bec09e90248f871f0c2de8a7d04560ef47d24a7d8b7a0ef44ba461d8c3a29f2812c5bd0fdb0ef43f6502387922692810c13d05f5407e2118592964b2c9480f8a0c8f0b058c0ac8784a03f089c4b94979891a12aa30ec3c7077a3e94115897881431874050501d92b208ac4ea501b9ae61fb280ccf0b1af5405e1e4879c9c4f03141c447c7812e1ea4144876e8f7b389c2ea47bb88363b523b8c7bd0ee20a2414187ba8f7b1f1c3bf827b0f79404e1688dd89de71ee416487829bfb37f47794a7d92fa08ac53e4feb8b6e16bc6c64edf840e05d271fc8a512a238fc4af497f92fe3bcc4bf8dfd845608cc4a9497f81061fc63da87a904521e623f7cfa50fda08ac80487c31fd620ba3f6caad0fde1f0c1e287788f830f443b6479d8fda1f043ce479f8fe21e7a3f6c7ed0456089c50b49778ede258e412822b10851fc63f88233202d1fb64b1823312ed1e7e3cf87ec8f831f0411487e48fe3287c113897a8f471fc43d18a25044e25fa3d1c7a31bf91fc680987f0905f2224418822b0efd1db64178edf0ee608a43b6501784562592417c85f0efa089c41747c3905a2214115877a8f3f1e7c11487c2a0271e8c3e3500992ea25f41e3897892eb0f441e489748033003c00c80749dff002477f47f98ffa09f43fc47678bb20baa030c061201d1c963b3874f04521c922eac5d505d527b646489ed058e288a7f8c3a507dd3fbe23a84c09e9b03ac12d40838b8a16dc2e185af0b7a37fc0558fd30b4601c47f78dc702da3dbc6c782c11ee6020c7f98f810982119472d9013077a3d347d24fef9fa616bc6ff85bd077a342a7efc3d1106d3e967d28fef1fbe22127a6c0971e9a38de1e883c91466239c5378e3714c53fbe1e883c914d53e8e79580969e9b3d344204d0b9fde3e8c6858fdf1ef13e8e7f78ff11f4640227f7cfef1a163de41e28859045220aa685c3d10792342a7f7cff120120f1c7f75013a0260fca80ac08706993fd67fa89aaa0270fc41be842a8087020c0214fe58b6e16f41bf8fe493d7008c6c0484d909a09f442f49e393d6278a36bc0230dae061a4f7cff513dd40460b5815f02ca1ff2807c49703c93e3e09e8f8ea01b020c0798042a0134024444500b802a0044004819f1ab6010a4f7ca2711960b1c4f7500990c208a441850078b6e16bc281858e9ef3221442e8229105935d67bc8d74a00b060c23482451cb53f4e09e8fd2910f221c4cc500390ba05644645001830205f40ff4fff83ee02aa7fec46d1d893fee2db85af0842164a7f7c97904522862685cfef12e928162618d0a940728141b0835714053e9e0af8fa69ff3277416488ba9fef2294164895e9feb) (ReplayFast.packedGroup 6 0x13c418c85a71ad6050409f813d0f7a111c20e8dff069e10b43e586f30fce1f4c2de8f6d07020eea3e9c5550b8e1a5428f831708d11f2e27883190b4e1ef4223841d083e0fd4227836511be283453081350b360b240378f111d5e2c92278c3190f7a169c223841d1bfe10d427887cb06ca28b2278c3190b4e35ac09e87bd088e107c6ff834f061210d402787d306ca13c23eac3650f95169e3de8319069e16b451b89db0bbe113c2d3843502621f544fe8a2f145a233c253836505921f2c4388dbf045225b23eac31913b6177c2f18309086a13c43ea84a713711f5621a83090632178c2ef89db0faa13c652584f114911f564ed83190bbe178c22783090b4e10d409883650fa636fc3ea8a09149a25c446b8229098d235e144886e8fab169c21a813109e2129c503896f11ae08a416488708fa71f5427887d2946f1074748813d0891276e1a787e98b5e16b47d447e788be1184534434f86321ef418484350866276c3f485af0bc6177c51b8a7514e20d9425387e702de0d3c22483e51dea10747a48b528fd30c6421a84331bfe3e1418c87bd088e10746ff843320660c646b5813f0f7a0c24180c30106990df61be87e893b70c643de8309086a10cc5b08e6909e2276c2238d6b083e04fc51c83010d29276e1848e6909e22d8418c87bd086a10cc2ef8a3913b60c041a74e6986321ef421a84331cd228a420e844902de3e1651a83650f9939a65b083190f7a39a420e84491d9704fc1a84e6996c210cc52983651e621f5a5b0c3190f7a0c2421985af088e37fc20f841d2066276e29584f116c20df61b28a7286332a0c3de89db1cd210cc2178ecb0eb229441be837b060a0e7c7b6899d06a20c642454ecb87023ade1ba875714d139a65418a31159710cc21789c693b7276c18487bd15060c041a59015069a16f4565814d077a10cc2179030959710cc21786f50fc60e0453449db86121ef45418301159638644ed4301871a0c1c019839706020f94565c39b07222b2a087c10f00392a0e217843513650c761ba8e8b1d6e0ee42da8523028a3574234831d07e529a67b6834b06a20c5c0a68a65924e11a2527cecb0775284e07e8a828f7b10d42188433085e1ef45098a63147628c61dc83b7029a16f41a84a139426293c3f0c433086229a47c28a6506ca1f840b78a3108912bfe73482ea949f293c3de83b6949f1ef4515c5ad1ad604f41dc4a1386122c9c2ef8dff145610c421987e106ca29923dec431086640dc3de8a1314d22c9c2ef8a4f070a23946ff800d002e02fc3f0887b00ea033c0378aa6942740dc227843308621ef450983090b4e04c453288e505922bfc1fa855d089221c40b782330fc12bfe21987bd086240dc7c28a65089e284c518844902de1f841198afe946310cc2188a65086a28c422283651c761f827c2c44f086610c450984471bfe0fd43f088e505923e1430d866d1cfe08cc5324f85826a3b523ded0370f7a0c22593c5df1f591ef651587bd073e11223dec44f086a10c409a8131027a04fc0b783bd009e16b42de84471f5a0d441fa8a41140228fc43388d30f9e0b2414487bd1da928ae21a8431164e04f409f83bd009e16f41a88a2b147e0f3c4334b2781ae35ac2d685af0bbe0ef47c28b26a07312ec1a84b27886a10c45938a2aa06f10bc2188435147610cc5318a7706ca1fac04383510b7a38847c783bca06b0d2c1a685bd029a0eea4cec34b069a16dc4ce49db87d60fb42db89daa0671f5c1b28a52964f10d42188b268aab15442aa8468a0630d945354f31810e0d425b0c7e909e21f9a5abc5bd07752cf623b851f08d12c9e51f84f114812b66017805d00e92b4601686608917023c00e430187362b4202ac435086201542458300956f177c2234aa3886210cc269836c86130c2456c8aa3164e2adc59e8b56964f2a8c21a8433085e00bc183838d01fa2c9c5afc3d500761a6c2f6830a96af2d5c1b7c433085e03f41c983d506de1a4434d4b3d86720cb419b8b61167a2d7c248839f1e62165a817c05700ba1a52581c69d07a90dbe2188433016a0dba573c03b06150c268188ab716062cf41848ae71c322d7c19a902e96070ca45814309a0620c2455b5031866e2c0e70c8b5e86132c9c02e8b03006610d4218843308a6114418483070cfa0e341d3867b06da2d5a581caa3006600ec6c081bf160540be0fb8b60a05b178417b4d81804601d404a8d80a057104c1648e56a053175c2214d9182d636426efcb2f1bbd409e0b68e3aa04b0b8428e85c6893b019424e4b6f96de06b280dc4e304953b9e2378ee6811b02340d544e189ca13842e350118a3e171c27283baa007022410d4fcd89b613642e34fc98a763efa28cc5190a2e11a27dec4a908d1132e258835f09953eb621184469f530ef47c2c14d06a137f61198c2a924b11fc6d549018bba163247dc3a5060d013e28d83bc809b013c000804c8f17178c22342278f1624043ca822712491fc66fe87f08f1723ec11982290f1523ee47d822b0f1d3d9e2f1844c843f05fc10f4f0782ce364a323c16705d9084625984cb0c8e0842716ce2d01453aee5cc832f1725227e7e68d7681af178c6b540d381ae000c06944c588ba123c6de848687c70c4c25885cb094e100c2a184c50d8619a434683e3112704cc1a2488f911e227c1148892824304740908c1a923b224c49482c71239)))) (q (q (ReplayFast.packedGroup 6 0x29067da88429413282440f4a3f8b5613aa51ec3d111991f461b0836506ae1f42514cde31fe628a251bc0f7018a35ca518c13f0b5e086a514cd670431284e1e48a529317262c421827b135528361e68a6a94131df4116885e94031dac40a8233103d146e1bc80f10a3527fe26e83888637022c18d49fd89fe11a24efc9d506c61ed24edc7a3202e1db24b9c22d122524e63ed8973127127166f18d6692e708b45064921846208cc49048a1913a22841e887f4927b208449e49619a7e3d5465d47c58a3a09d23d0c97312c20894506460588c61812371c6e30f8a1e824b3c13f04391f1611182210f891e863d0822d12cd26de101805b03f925261c9894886370c6c34a499d87a2203a4b8c0850439146e28d83ba92db0d84208893e87c70d5c1f149479fbe025a293c3651c8d03de29380f68c2f155c15f460583b6355a22cc03908b1001e1c9800688b306ec77e4457864a3c5c187c49d0f6e0c82181cb030cf903460d58683007e086a003c0fd016a0c0c012803b076a251c22c8457061e1a0430b8605000e03440358046928f03f405a802500760ed41b886990c2e1814068806f008d239e1f283888c4703ac311825c91af056c0378e848cb3106c37088710942186432c81fc8c0f0b0c303488984f608a453e4871820e0b1c094412d880e04b23e4c2330f591e5e3e48797046624a23e4c22f04621f22435c3a91f7d21a616882fa90cf10ec74b48038b9636ea3ffc23306be364a3f6c4d3016a382a3f3c3a9060d1f864f188888fa70b6407586248f9f0e641cb8c268acb1594442835710d115961aa886a89df2a4c54381b915b9128e27784a30ac91f2e2e78109080e3c423e1c3630fd91ef6168902c8da7172c3e1462188be14322f5c1b3036a2e3a2d2cb87191116862db85c30b5e3e046cd445d88ba118c1278fd48b371204234456788aa4002297c4ab0a0f1174243445b88c2121a22ac4650955087e0c0821e824304845df811f17ad05e60bc80530bd505de0bb845a888b2a742228b451e7e2cd421b843d16ca2c8c1a18455076a2d441d38ad301fa3cb222ac437087610f458d44459566111459a832d168911167318b5d06722d12216c46f1dc213ea1f3c36120510dce05a839509a60dca1d0c02f00e90df622a863d03a90c66786818a8613146c1db43018a0211a2098c2e3097a171a089c11306020f9c09881358b4e1124223813b0bc6169426e83a50a0d04c608983e70b4e0c0422783090b4210d409a81310b3610cc20e837d13fe0c64468437d8602044c1f3841d060e002c184837d1ad614bc2d685ab08c613741918a4e86fb0c0408983e7083a0c1c007800b1dee0fd470b85a7089e0c2427685a1086a10b409a81310b3604ec09e814102de111449383a106fa155478d83f309ba2c54234851b091a171a1d0c7ff0eea215c1d0886e87cf0c04184843508620f9c77b8e170ace16141be88668acf0c041f383a90b3604c409a8431086a168418481131c2e3bdc2278a0109da29042b380d710ce2ccc1be456791a605bc3e783f507430b2403783a087cf10d418484310226113c500830109da1684098859b0892111c0b7886711a6178c2ef87cf147e28f4520823305120b2417783e70acd0c6651c8a2909da0c622d3c5df083e111a18cc31910c916961f785ab088d14be6b5844901ae15ec20e850682270c24541410f8226043a278c4630a190df61be84f10672284a278c0fd153d0e86310856886130c243f48acb07420c242d5830109e21074224813b1fe113c618485df0bc613c225dc16d05e90e861848431086610bc1d087e914c50e861d083090bbe1f821f3c30109da1694098859b098612ea1d0c7e906110d260b7844886130c04369830909ba40d41d083490a5e1b4a184c6d30742169c184842f14d21d5c1ba8a3087430d2436985a706120c04218842f0742295a1a4c4310b4e10bc1a486d30612295c18083a514610d264ce86d30b4e0c24180842d085e1ef40a3815106923f341f385b51d6e0fba3dec7bd0b6e0d423dec6d32072169c1848301085a10bc3de83511cea0dd41f487570de51ef626e83ef028a05245ab8fcc8da7169c1848301086610bc3ac8a510f7a29bc2818f6d06a210bc21985a70eb20c2452883010f7a29bc281843114c61b4c2a68f6d13be0c5c234842d02a23e023dec5a70da610bc2198a6b06ca1f8c253855b0862298c80a831709562d6c20d88e68de71554234831707e11b6676b802901663782369c5a7086610bc1848a5107520c022d3c4470b4e1b4c20e8b270fc11b4e2d383090866294c1b28dff0fad169e6b5813d027e16621d0c3a1146114be1f28a3089e3143c180437d86022b5419c8ef7154d0d3e08a855905750c261848acb061210c4219844f088e37fc4e283f506120c0427685a1026a166c219841f06fa0d3c40188590ef20b244db8ed4869f0c2418085a1026a04c42cd8433069e22d21bec43306f90d3e276834f0592269218cc2c9069d0c2618c813f029a0c242788d6b086210bc0278a7889e30c640a6838d060214ac74183bc86130c6418483e70a36054421683011f9a0e34285830089770bbc369852e87cf05440a6842d0b8e0eec1f3834a87031e4c1b28946869f10644db86d886330d44184c3011462137425b84bb08d20e34007830686030c243de83190b4e35ac09f84f10602) (q (ReplayFast.packedGroup 6 0x177c74340e5827a09d2007ccbb0e5a1c240c1818106ba212400782c30e55003e0728209001e1c2c65d8739003204e439f400f8412060c0c0835d1092003c386820b19761d02105c18303020d7442480190e8e04e61148cdc801f060c0bf820b1932003c1528209041a0a9c371861d170e01a438781390e9a04a46d683e6841b082c644801904521cca105c00f04120a9c27380190416083421782db054a087c12b42a782d605a40af870f170e1bb210fc5d70e650826072800f030606041ae884900320b6c0be817f0e8a1c4c39e810709ce1b8c0fe8b8709421d2c3b18e4b02ba176425982290226322c105825681cb003c0c1818106ba212400c817d043e03943a587450e261d8c25982290bb2181c33a88c3030605fc07b8759086606041ae88490e8a006416d8c9d07ea105c20287570ebe153418a87650a2216a415384e681cb087c072800f04120a942734209830606041ae884905a90396007801902fe0394104820b19150b562ed870c81cb087c0c1817f01ee039470784a10e92145410f818302fe03dc16a8345003208143928229078a1d6a1a2c515030605fc07b8cdd1f490b560b580190e2a12cc114845a8273104438740e5843e0b54217821f030605fc00c82db1c1e12841a2822102d638a4339813901ca09b413a851d053d116e1b08d92868b0064387874d02be12cc112896c85ab0064102871b0e2e0b5210fc345043e116a007c35d001e3a8437142d58e0e337438e400f8de200640c0800f0e961c4c1618cab04521d8a007c6f10c3a1cb40348019001e0b0c38a822906c20b52007c35d003206040078cab04521c5433284110ec232dc21083068de3060c0c0835d10921c343a2818303020d7442485db8e82057c0c1818106ba212400c817d03fa12843a38411127d0ba633982e88a2b060c0bf82950255139e00c818302fe06046588cbd040e32621fdc113162d0f766af8442843f060c0bf821e86bb05f40c08a82868b060c0bf829105f309bc13685ad027a0be212cc2971635087e149812a822b16bc70a40ed894229f2048c2170b5e04fc6ce40198e4200640488fc30de2087c1ae86f681231c840488fc30ddd024637a87190e42006404880ed0dfa0f44242874e81db06040bf8217027e3acc7c986f8812300642178721012205fc0c085db022a03b411983451c521f0c27382170b7a12b403b8e7d04b21cea1a2c72100320454076823305ab060c0c08cbf054232b2076c21f01da0b0c38a40ed80fa05a40bf818109ce085c2de84ad0b6e051c0a68e7d0e7e03b413d870281db176c16a86771b2219cc1fa868d068a0c441de83f10eb61d8428a80ed07b904563908019022a060c0bf818109ce085c2db8fe70e8d087e0488754822b176c0488233043e046471487c30e8604543a883fb0e211f0e33886bf046637e210fc09102fa0604160821f0e8618740fe80690942372a00cc0190e61096616c818302fe060411985d902ce32fc6568c8f054a095e153825704b218a237ac72101223f0c37a87c30de21bdc1ae87548f871c840bf8fc302fa369439982310ddd1bd63908fc3003205f40bf87630dea08c43788da48ea7041c3e147498dfa0f1c3a446f180321c8404887530de21bd23a9c0190e4202441b3835f0ea51bc61ad86f09a7f104c08c421f8306060415b82b9028e16dc10f47ff8a8a100c1898e388acf059c3ff4091812212fc10f4019830205fc390821709ce04fc2d78fc30032113469f84230acd200e1b288029a7f1c847e1817f0302139c2d78217027e113400c8d3f083e159a69fc7211f8605fc0c084e70b5e085c09f844d003210a4800817d0302162c0fd4cdd86c2104408c4cbb82fa06045c3801903f532260bf8c8a970f05f40c08f6f150711540fe47bf856e04ec54182b8822b04543df4b6184820afa11bc03b08e606e411b4b5d8f9e308a49ccceb19e2307c36a8c6c82ef11cc0bb4401880210642068a7a8243048466e4921858e26ba3dfc1830302156415f46e380321872113c6e3044d1e4649c89210f7e1e42504c5d91ba928065008a088eeb0d941ab87748b4b17ac2d24b5b8b6e164230cc51d04e5048e2fb861902452b4e2da859082170b5c2e884b1021527061aa8ad291271a3433483570626224c4e04b5785121b6a5a9c2c71c0921a62f088688fff12c43ff4b518c363a025a2c0870d292cd62ec822909992b2e0af835b1595235e1b288d6927f12cc1148361127d2cce0378ea2964b147429f412782ba04240934b238a7614220a5c14b0b8d04ae28e826e814304ac0ad80a094a717946e34a5194a6294258dc5e505ed2c0e2da85ab0a7d065e239819695ab16d42c74ad387f23a7a565c4b11c4d2ace0b080451b892a9e1e48096953f16f410c4a9d85a2374a541c5ab05f5293e2a28a4e94eb0744333456b858e15aa538c06f1ac129be09d844c94d33cdc6d780c301c5298e14982f694af0d84253893e94a70b244564a519dde22b2270c57f0ae6171a1c4c4e10711236e1fc84110812236a527c41302be3892526ca4d12111c5e38e871704521c6a526c913045223e24b9c48d091e171a4b3c96705f51fce3f9897294032804118822f0ee5292e26e850c92e726ac4b987b4944f243411887ac8fe71fcc3d4823112111fce11782330f1908b63f9822d144d1efe11787be949337cc23484930435) (ReplayFast.packedGroup 6 0x22fa307c0b51e060ed47b0860e863308ac18c47e193c621343f048938ac615846a6488188de390243ec87d18660e7c61a487d87560e9c68f487b88da11bc62b48779aba0ee2432c30107592126117822512d520be21e824c90333214641856318f51fee2aa83f08ec736bc717838a8ebf1124223813d1d9d13a614a895c83c70f141e8887a8223078c0888e708083010401f8154818b03142748f12859b153c166859086470c8c190849907dd1d2e36e84aa8e37084c8074047808e1c6a39bc04720351a7e02389728713011c1c444e1808e1382098c0470261171e02390108b7f011c7ba45b9808e3fb22d8c0471f99138e0238b6e898b011c2624445808e4092070c04701c111060238f80887b011c2714215808e085221dc0471c0110e60238dbc886f011c6e043df808e35ba1e9c0470b8d05560238154877f0efc1e98937078e24d21e9c3cd1c7d0efe40c881b077e20721d6c5190a7d0e0e0238d68862b0b246c841438e6e2912023c143088a0f7c18a804704ee16c421b843b0b7e2a9429f84390e010c5602383ad086e10ec21e838302060c541e9887d10ca0d545a64315808e0c540e0838d028611142378ec9000a00ec6b883ab15810eb60a1844507520e0e4248046862b011c2dc8143088a2a24081831515720e0c1d6882e870716e418a8ab9008e09dc0a184450b6210dc21d85bf0a7e0eac38043158b720e0c5444047862a011c22081431e721112220c441087316e4544846f071a050c22283ab073e2a1454c84d3016a10e41b883b5152110e61c68143088a10dc21c86910d8e3cd427d4441954a14ec3fd43d3828611141cf83a916b20ed45944047862a1fec295853b0882011c5a6875f0ec62b6a023c143088a0f4c02384d30ebe1a7c1cf8b410ec62b3234fc437087626f44dd83c7105d0f4e0a18445071a0e6c7998e19071a10dc21d843d15822b24562882f06860f341e18a32808f11bc0118143088a10dc21d843d09f21b1c36586cd0bda1854301869f0c66062c0df875f07a6011c5648acd073e26f44df874b105d011e0a18437087a03f400088391082210c6eb804687a70f4c07e87ec87a710ec5608ac900760ed418583d306b62722220c5b908821d7c55c44418b720e0e21b843d01fa20e4420884306b62b9218ac877151e16e45708441004622043008613062a2c4c05a839301a90c560a184450b6210dc21d85bf07060e7c18a48818046050c2228b070076011c04a8b0f01362aac5b28f2f073e0ed458948778ebe2afa408c023036a3d422dccf4f0b7e1fe42d885b90a7e025a2dcc811086e10ec380882f0b7221b624281909093040c417c437087620ec42083bf107920460a183a908890c9e23183268ff710dc21d8fa28ff307346c4468180461a0431987cb836a062a3e2cf530eb51f0e0e58f208eff14ec14f47798ef61de41e2877e8ebf050c70c8444885b008c0e0842c816f0ed43ad8ac3016d1d6e1da8d828b87009c77345b9886e10ec380853b08822afc0818a84888303f407f8a8e862b14fc38041538452364a0a1c1430eb610dc21d843d163a2a5459684410ec62b1431c8b31076a28cc1ab8a6a82871d6c3af833106522ac43e183f50b86054c0a18af9015a086c18a832915f20cc455885b1086e050c21c84a903f20bec75c879e862b2d942dc85b1086e10ec0a184ab03f20bec18a8d0a8f870cc4194875b0ebe07c455847658c061c623adce630eb51d8e21b843d0ec303f42b243d580760f523afc75f066a0cbc596475f96720ca45a4475b887210f46da875b066a0cec558475b956a0cdc5a44759881e1ba2162cf250ff60b143fe474b878e0d6c79e4737887e253a34dc69b10da0f14432469b878e3cea1eac3b501fa02d41ea869b0bda1a44567473381f61fb228fc51f01e20ee2396c53b0d611c2620788b9080e2732377c6ef0eb21cdc399800f05a21cb43a587088eb31d6437745418a820afa3acc73300323a4c384474b8bb2003c160801906ca1d2a051c16901451d5e2eb84cc8eab129c53e47518bc63b323a7c41116651d361ba83b88e9701bc729470190222204380474988fe11a23a3c06f1b311d160b3823314111d0e2ee8b248e830dd474884211fa11cfe1b381691b851cf60e681908e7714ec285451f876e38cc28f824c8003000400280d48e7302ec06c47318ffa28f4464472b880612c444947258b96129c72a4721883a113409e8e908e3b103c52b46398066037e05f83a701bd065e31c8196870f13741d283868e3711e40bf85371ade3f3424d84688e33008455046ff9ace0c3c18f900288c3119c23284610dfd1c5e014871589aa3b9a0a5c0e305a505260a4814a8e27060c0bf87c482f7172c0bd471189662cd2387c2e514a11c3616487ca8bd706c42f545a18b8a1682385c54d105d0b5623382d48e0f04345b047038bca298a277cf7709dd1bf60b38dfc863712dc18d411382262b1a37cc11315ed1bde0898a968deb044c5a146f182262c32376c11315d91b8e0898ae28ccb044c557461d82262d1a2edc113165516a60898b3e8a2b044c5a5451182262c7a273c2050032381a22dc15f123105ee115887681cf05ec073435d9c423cc21a2c2e50ff10b562908d74854f105c498421f84f63b62106c5a518b231940dd8b7c8417119c59142098e660d84398400f8dc60d74730800e8273))) (q (ReplayFast.packedGroup 6 0x249a50ec885049d284e2de8e7a941f0d94528440b9eda0d2a1f4c3e907610fde200840b07ed065e1da819694171f5c3bb83c90fb927c65098a5e8fab0d5c3ea48dd8d3e12aa153c2a711b925a65038969143a3a7c4f84861941621841e083c91075218643083c3141d282e50c8859079e282a50bca17144a0f2442f4b7f86c20d5c4d94b6f8af215b45014b1d90b20f1443049ed86c227b2550c55507dd29362de8aa08b7f093c35a85be910b030458e417b82ce05ea11ac64f04690f8e45b88bf11620f8c45d42218442293243ac88510e92d863d9876f078e1eba56dc9d510860f1c4e44aad83fe2ab410148e785a2080a2cbc59708c6239a061c0c301822b6c1254b5d85162bc224cca630649089624a84990872141a110c221045e08944a94b59894e389a5a6caaf1f952d2e1b0898a950f17845434b4985962bca5a3c6b50b61298e24a8a6295f3237c3c3836711b909161228274914f3fcc453490b92260d5c4854a27960a12aa4daca27137d1e563ca836506ae1eaa3cac7b506b226d21c0c38106c60d843ca47d18fa23e82110c9ab0442256a565c9d506aa26d21adc9b1137a0d6c4df44f189e212aa145c28b101e2be44844a21888a2882556c1d705a5292e448890b12262b2c48847158e2a32fa21bc4371496003a548cf6f0955088e11189130f1a08ac47c42239522088c118895a95231ed4112879880bf0d341a58eaf027e053402f42af855e093a399c2e10a3a1a7a2e3c5390e65133e26785c6865b2a44556832d17c52ab619c832b17b52a465ee8ce5066633ba196c32d19d1167e2cf8e6c945317742c84a0d955a148a501c2e1152122a62ee83ac869f28a41a748a79b3e0f4a447c8a9114e08bc44741db8ba2235a0d1c1db034523f62b28a03050a24ba442c8fd1bea221247ec3c314191e863d088fc9687337c1cd8c1a8e2f307c6368cf1197e0e6c38b48cb983e0e74678434f893a0d3c57948a99152232a5a0c3510b7a16dc2758f6c9253117c243437b86f60faa481c9290452240a59fcb3103f51f3e3e78b5d073633da59ccf6d06a108766f9821c9153223c11088a8914f223c11288a68347068c2344b3595060aa2598c49309551cce299869f06010e561ca873294932ca4524488982c622223a5c48f0e951c962018724965b2ca476841119652355a044c08902210b362f082cc96570d7c7114b299f861bba21dc19308751fb61ca87ec8c470b64311488989662222262c2331e0d128e2e884a2891b123426246558306195252eceb514ba2372592c01d048f0434123438b9e4e0e2a591c9d913520b2445c4ac7935227864208285122127066768bb5037e320a42ec2711f9e356a42dcac702fe09b21f8c3f307e20e7c2154851974606fc63c42af83fe0abc101469b86aa1a6a154cfcf05511fee1f9839f0ff5209e42d885110ba209c4e088569097212c4f04b1f9352210413d8988848f003c12382bc963b030c0aa4b1797e20cb46894887910e26a252ec4170836297257fc5cf15fd2c4e2aa84ea848f077c12382ba924324844c84b0f9aba0eea586c97d1732324c0da8c70923b1c3c48e4b0780be07fa57cc289012d148e29183d295ef064c54985a3008117ae2d28c6516fe06e462d45a58b4a17ac0df81bd17112b7e2af8bb892fb25f45c681b117092aae66c8cb51a52327c63d8d311dbe30fa159c2b30b7d2a362d8850a850f0a1c04b4a878a9a0f4a0ddc5b5155506ce5498a8d037606cc5434a8d95262a340da8ade95db064c0d3843b952610ea572c10f07d9019e0a280671ab5226e1fc841111352276207889c9327265c4cc8ebf132520be15e810d105e0ae2571c2e11ab600740aa80c304e92b864a08823078e252a532c4110812225a44ec41b1139171e2e38a6485170a2c04b4ac181e22b02145c28b050e20da56dc2df02a923be5cc832917250fde1fb88ee8e67008439942ff81fa30220bbc2ff02ed20262318ace8e0b1c144044acf88ee14a2405c2c51015287e2368a1e959b03fc0818b70959305843c44ac7950609c2562ca8304e92b0e0f981ce956b2ad40e74ac186f20ee24bec1bf0372317a030c061084d155e2ab85530e9125d62208d9a905b20b44ba897c957f3ee44124a89857e154c5444ab98b62142255ac47909c52ac610981ce955f16f42d7853e955b17040a783bc9557127c59e4aa58aa60afa550c5b5093e2a0a2acc5591f352a6602081a4952f16d41598274952b10ec27145838aee160a548ca8307a529161718219043600fc51041ab807e06aa510c43b0355147e6c2851e90cf123c2a984688a47219c29184688fc71ea43b7827b0f491f663bd87d907861f8a1ffc3ff143527864f08a4514412a3e04b884714fe263a544c55708d12a162aa8fd88b07160c1e94a838a4a14842344779955a1de2535c5dd040a0064299813113f9298e24c83d294af025c41d83d113792956249846894a30d843d940c7818e139a525c5750b020f4a522c28310b926ee08189ba947b05040a880ac946704fc74a49e393c62fd2031c0631e35278e04e8099175126ee07f8b7492e729545cf496d8bba163a4b5c1cb13c9091e1238468929f146421b493f8bc2259a49bc5790b6124d605e801c92630e9452549198f5a1dbc0678782919317746d5858c9187025c7f18824909b0e941dc43eb8aaa0faa2b1c11f0ac6) (q (ReplayFast.packedGroup 6 0x33b23e6c78308221eca2b0cc1f19e233b4131839d11c506a61a981a884c733c42b08cec83b30a7c13181d90dde2cbc77a840b039a072c10a879507e51e763ce836506b228d23cec7e506ae1f322b3c5670eea214c403841b10be151444243f3983e33c45ca8c6d191e11bc07e881084c7076425581cb0dde18141f941d989061bbc7de81d9164e09167458fa283b3076437784831b563ef425481cd039608542508277060e002c006829b1c661c042ef85a7088e35ac5018385064a162c0ab813f095a090c1a68861048a1f542638ff51685091660f8b9501fa24e20ecc4830dde3ef425481cb11120c145938e8b05362a0c3ce817304c607646ad824511b5222614d8e33078222223afc94d073e1d7a4a6ca2b076d23e63e88af4804b23e40128029179d23e6604802717891e5e2ef8dab0f8108b63cb822d12991d2e69e8c831972352c0ba8c4e821723e40854215938a00cc70c8a850a7a14d43c58173053203647a282e1017202ec13a874b04292a164e2829e8b872f7467885c318d929ee2378810938b00cc183848509061cf43778a7b03de27142558f45150927162c08fbd138a03647a28fe494f729ec2558493203207ea53dc0330c7238643778f4514f52b8e34a87d119da33941988bdc832f065c6754a9f935a06b2542c0d905a602ec30b4a7b94c221ba53bc0bf10ed28ce2238a330891293e3778b2f1dea102c3e84a2d9e26117c78a40a180de02823b6c08b06a10d3e1a781fa87e70a6c3d1876d1c66405a1e0c3c1012d043e08783f292af07644b4488992ae2182032c8891175017e0fd8065069a017c123808a938b12a42ba89c49113229445787f7111222aa511c1111c8a25a2505c4511f2217ea4f8cc75192e06d45ce47db828211323eac7d50fb60d645164957941620ec11989f091b7402c57148d991b220023d2c7a5100d233624287330531045610b8115043120c62028a7a905b08c456d4527905a402446d8830813b0274466437f977206e465441b1837206c45c140c786fe031a15dc5570575133e29d8dde88870b442f082fb03e23a8409f813d02ae003c16e84a9052e072c10b84430ada11047de879309ba13645114443801e12a425089df012e076c1e284430906233a221c0970ba612841fa84430d5a1afc26789570f5e149c4e44a3b8ada25d2511c3bb0e0101960078af300ca2c9250dc46f1b012716501829a84cf38340048660842b099c10a8a5e84872a0c1218faf1bf525ee4e28af28f3b1e743cf47a592f6217a069c0d30095042e3d287ab0f4e1ed408587b093df22444888917149e241a1bfc11106fe25a24f6c7f707a222e24bfcc4f11f22462204c409144525a62738216924320d41e8899891f333b45fd80991769236e1e283d11055076e04b8959117227540ed87b2915b3f146b5488b935208cc4ea44b5922624243c684b511f11f263b78233106d171e4df87c913450ff65978b370b8e13c2153c8db07fa0a9a0d4c34d0696023c0d4486f9f7a36ac2754863950a221a3cec7a30f130f143ce4781960a2b1414d40c7842e051c0a680c684c72a7c131456790de1e04431856711150ffe10c8111042e16f42db84e7017a25fa15ac40107ee0ffc3c484c511e1098e0888217029a091612284e68293098c13282b5029205522e3c5c70a11042e289810a8e1f1c3c49088ac8fd7104c2038a77143628ec2b387ea904f27b44f7448b8dd225a41e888268117022c2454ad384c213aa542c3611fe929be2d78b5a94c316b45694a2f97ae0eea50eca850849237e2378ef9031920f6220848687830f041e7883c919f003c463cdab0b210ad60aa82b514391e1e46f88c70f0e159c4674a119ab609d23efca1114c228bc2b387de85730ae415b85ab14dd105620b84151145288e4de841111650a9e46d82a6900735cc38044e59e4e387c27244098812105c45c44e585720adc2728faa87fb0ff420b88ea87ff0ffc51145238b6a16f429146b58962200a2f5c5eb04961ad439b45eb857a20bc0a386b50bd5236646c88e098b712a47698b6e986712342554bd78b6a16f42e085228187030c1264a0f91762774163899a93bf283c4ef43f38aaa0fca5b1cf0b16c5278e04b89a304fa261a04ec9e3013a027c5b548cd97ae336404d8b9085030a0457848859ee239b2049c01301262212460c2dd16b90d3e032834e868b3bcc3d44283868a23043fe82831199019e0a68066954b025c4d4828910811dee0ad877a8ed305a40af87688f27140c234478f8f1e36443c945b98b7201d2095c12b04f10e26183800d0711127e55281ed0575078602e81e1093d2f6e0de81c317052c467be8074855f35ec157427984f22c425c9c33b17d921566888d1b065e3462405c09707970f2c1e78840858b0b144058863058621525c6c3331a212e265d180fd18612e1e4078acd959a37b246cc3c911b117ae442824c8b4b34dc1da8d42841b31b45ca81c1199506de10685eb0b4a06da3ddcdef0f76332a5c2c44108d12c5e1408a8304e5045e58b8d1881a311e406840418022045c0204b7b9faa1a0a2fec49709360f7a27ece3314a113de27e845309ed034e2fe80d284ff38cc7d1427984fe20dc13c883284ff0a1413f898294bf0104706445d9c1a004c22e4a5196f6013a512c4db0ade143223ecd73076e0ee423e8b7a834b38cc0d281a701ea) (ReplayFast.packedGroup 6 0x98c216408d8a561bbc04681210ab612a412185dd153a0a5c38182fb16ca03747018307027a007c00487491ada013c26883bf10ea0dfc1b283610fb10dfe1bf83f2824312145b28d89167d0236377808d095222a2046c08d16361c54242878b16ca1fcc090408d963612843778b2f166e10ac7608485155e147477a8751011a148c113871508522b347938567858a159c66c4715890a2cbc59b852303222d8c0fd46d58952253a30cc47f10c9183e1d48b148c0b180c002804a80cf019c30c43d587260f52166c4110599127e2a9849e8ba7177c3e0421d96520872159c5ab0565170e59486048ac3060c49a45238302295212bc2d704ad06ee2de81ba8a4315543fd42f78726183a159c5b7056504863e7812115f2158217ac2f714620bd2273c8c31f3a08ac7cf44e181fe040c5bb44939c32231a0b2c1650ed1076e04b81db0ba63e541e887f71086235c4124401833229621f8c80b14ad0c960cc82168637117c2908fd48543139c6f9821a849b212c1b1877083470a2c2008dea82172a941b187c6813b23cc2028a7880cb042c2978065013a0c943de410b8216073404e810b064a12ac2498065165e2cdc148848f049a1efc4bc8ef50346128437781fb1e163bfc5b2802f13be2a7c00e80c715560c6c02c81db07e20764213899319720a8467f410b80ca0bd409d82f70b56148c0f582bd205a3bd40fb84e1166e16bc2d6813f027a027425086ef012e277c0ed8e030ff61a5421381d9039209cc085452380ca40b459f84e100ca40b45978b3705ee16ac2d682f5027a04ec7858eff03e20af41278271035a073a270c065205a2cbc59b82f5027e2922204c9e5125204421bbc41114e10ae64f281b680cb019404e80250516277c3f98cca84db120c234419d88220fe4476411f90ce0af2032c09d004a019420084a106ee067208dcd771f45019604e80250942047c0fb81eb031e046c6f589df0fe2076c0328bd5082201bc37487a8823737ac3db87d117da37ac6828ccb012e09b4618811b0e621e0c11988ba84db32cc6828f451bd233ec05d82a1056e248208fcdeb013a009408f819d93be1fc4665411f813a37ac012811f13be06747ca81f10f75067610281fb0f6e2c846888c3118f232cc0ba8d1c823f37ac04e802520321eec7ca409d9ba60674297826d004a06745978b370dde047c0fb81eb031e12ac77a848f0572019c4ae81c904e616b46b5813b1d1a1c3c04e87c70fe2331215ccdeb049a35943878cc512e6148a08fc19d0956124c15c8409004a09b4250895d06ee1fc46628ccf18322b3408f87f68813067425584930572009413684a103f625741bb87f1183231946698acd16ca0e7c36a8ccc86ef0ddc3e342b9833a00945978b370dde12ac7b5849305710936126824704950ae60e781fb1e163bfc0178a9e84db06742978e19203200940ce86ef09563bd4249826d1dea40640128b2f1aaa37ac15c870f1a0634241988be684db07ec0c78f290392019c136419d8bbe37440ce40e1806203820cec0250bbe06743f98b5d107a15cc223419d812e102401286ef033a1384241818f0f2e0c1a0cec6ef0fe2170c2258797027e12f40ce45c38a460f3c2e345238f92210a270c1af19a631942378483171e331c3cb8ccb00762d946f789ea881300942508deb0f8e0a2c1bb840192ba06640f581ce86ef025c1bb85d10802235c4a982891049100645782890fed0dde7c389aa864b09fc14e802510d204f414885e109520b743778fa30a4628bc4938d8508d2233c1bb8a1c834700940d182f305ba0b44255869f165e2cdc06e803301b20c94148852e864b2b0429442cd883620c20d1c03303463c2c06c41a380663d1406c80170172068c25584930e7a07ea0d1c0251c3239e431c82dd0dde12a45308a6f0bc22a1c166886f064a28bc17d845f027e2b8c0d1821b0fdd068e17d813f03ca2cb44b381a30539085661f8ba901fa08521fbc7db0d3d0ad617082650d3d085663d8ba91a6229ec64f41d987f2104445b405f85820b4c71782050f6e1d2c02f83f7056a100447884b111a9017e3c387eb0fbd00960ec805f004a12ac247897905a60b7c21c408f879a20da012c05f03b2162c3c581d900be162c0fc81f5042a201c4ef84a90a5600940478715076211fc7e3408f881225fa02fc1d9011e017c3c5408f848612ac24989791dea017c0ec852b042a023c5b281f7005e0ec458887f109c2361471987628487017c0ec84a90bba233c22f86ef0e91017e0ec805f0956217c02f8b371dea090c5b2802f073e214a270c9df0e2d090e02f84ab0926023e3fc81fa80bf201c0ec82150dde12a428c87f900be108c20f8b65060e07ec0048efb093a035c2708749090a04f409f888905320ef41a683f304861e743d2405f8dde076425487f90a32201c10a805f16ca00bc1cf847f15b23bfc03a886f090a3c5402b888480bf07ec2b981d90952201c29586ef11960e34182842108fe127423484d10b861f441a9805f011e0d32465c1fb03b21bbc2548519100e08541838efb00121384242888913be0fca444c2131c1922161f9834d0fa1217e2f188cc90a71bbc77f810f084d201e0ec87e5890a1fca38acc6d19e21f9438a45618ac233623d2cb430fa91e763ce87d507861dd43d2437f83620dfc46f8c5c811b12ac59b8b2f0c0a023452447e59196))))) (q (q (q (ReplayFast.packedGroup 6 0x210a0aac1fd001e055432a849f08d110de1ab8857045220a213fc27f0792110c50b88f7150210dc4fd444386ae25bc1148a0684ff09fc1ab8a1711d229cc4fb843782c6196213fc8d113e628e40ac8658846b09fc0554195832a081c11a8636885305740ac883684ff12142148f6f1cc209fc14d442983963f4c02184850b4601cc18381f9039a06bc15f90271afa07bc04a8fa302420ee41cf82b0857f07b414d82d3152e0afc38381831cb50cc62b2846106623e9434d85211c6e27e2198c3311b450ac65da8c8313d20ac2098c1311f45102e1958ce688130e7c183419d84c2030a04ec19d01390ff64df84a713850fde2d785b70b1d0fae1c783971a8d06c60d88fdc875b153c1c0c5df0b1d050e0a18eaa869f00ec14043319012229a08fc00f023d0c6e260843685e3003c6d58a28844b2cf41dd412182420892166c92512d9052e761814a856327ac140846d1a9d0a0623789ea84d3223c20888fe8493257c4ee8229135d089645f841113b107be5bf8aca83b308946d141a383b2068a0edc6cb0c2a3d5a0d1c8b9080a2732054ce5b015105ee0ac877a82ab077c0fe4119921204644884131802e0de4587410b9c66147a072c6111075035e0cc8de280bf268c37489bc80833f5c17d402786460fb2012c5250261007e02f8485003e009407285750b02162c254858705a2156c02f81af03f207bc0fa86ef088e01043db84830fa23ef426881a31a3a31e45f68d1908de009c1cb818b0be618ba020c447035e01043f8810b01ad010622386ef00821e8c3cf8083141a1e22012c05f090a009208bc9cb078e2762033cf710ff9009651380248083332c5ea8337199d009600f81f503f2017c0d7802500ce035c37780410f29035e6368bdd19e2332c670846f004e062c3188603169e2e52033c6ef00821e5400f80251dea07e437780d700ce0bf426b8bff1a820cc46a5842b084e0c1418e8fa281af017c0d7801f03f207bc0fa8cb318f234745f68d1108de009c198818b022e18ac70c863d18621b3c102897701fa2e8a033c1a30fe101065978ef5081500965138025089e0fc4012844f003e0bcc178805f05220b2c16e84a10dde2cbc59b84ab12f21a7c29480410b86076a020c19315260c1418e8ac100822a7a02fc01f03de1bbc0bd805f05a2161c25485810aea0eb437784091f9620f41138a030501017e0bd801f00be0bf429781ef01ae04fc2f1878b00ce085c11381f5036e3bd40a0897911ba1d442988e1907e62b343ba881e80cf12ac4bc873301a1017e00f82c103f205ec124852f1dea0e04166831b03de1bbc13c805f14b2019c18283be80bf14bc4bc84ab091e007c0bd8249070211fc16682c103f23bd418d827905c20f7c28e8b2f03de07d4250827905c20e0416981730e0e0d3c158826902aa297c3cd83050856037402f434f9fd2185a18dc7bb1a222fb4198878e859b0b0425082cb13dd09260bd801f03ea06dc1068ef503521f42106c20d03672f6c428417b803e03940bd81a78a761b420bdc01f01ca009416e8c3281cb0b442c38024803f1bbc00f817b095215b42bc81a705c6039416682490366142c49b8e031562098a0d9c4a903650926377801f02f612a42b68579034e0924166c9fd0a3204c2124c17b034e0b8c00f85790ada20f2072c17b003e15b40d384a914d615e42c286ef01ca092414d8c5b03323aa407b84470e01092600f817b1c2e069c17185790ada16146e982fb027604fc596850309ba24dc5b283ef097e0a9c3e8897e81cb15b42548a6b0af209245b78a8318b63aa4131829f0426039417d42498ada12a4535829c834f007c0bd84a90dde069c166824902f612a400f86ef069e0fac18d8b65060e142c00584df1676216c0a28dfa87d709b42418503039e3eec183437f889a1c021a7c17b059a40b400f85790ada089c460883c859b007c29d817b003e09242bc8585059a0a6c18d8b65060e142c754800b09ba2cec6fd813b089a200a18dc17b003e0e946b98b271f450b36166817b0492007c2bc84a90dde0b746e982fb027e09b40e5844309be2d1c1a7834c859b05ec00f8579053a0b8451d4249803e05ec25486ef1b12380c0d9c4830f25069e23f89fc82f705ec00f8485144d05ee00f84f106fe1bbc00f817b0a0237cc17182cd095505ee6c48249003e05ec287850d0c422c6c26f831b044e069c13c81b7198a247425a81d11bc905ee00f83af1b12092400f8b2f166e25e42558a270a46123c58d81fb00d205ec0d983de86ff289c00f42cd891e0f7a131cb651c0607ea0bdc227159a208c40688150ed605ec40f4249803e1bbc27889311dea0ea459b84ab144e0ff41f585330a720b7416f83f70e1e090c58c408d913a02344514243859a3ae447a840311d50486207841b11710236208894a80c3109c0308b12803f019425086ef0a560234090855b0952177449285d30a321d2430c847f0b22009424284d109260fd421082dd0e060bec1cf84391b1204ec09f84eb048607c424e801f069a1f4470e837f1495090e0fd8df70491048623f848509422cbc25589791dea148c2478243004a0484760878b0bc6035c3a8851d148a04ec1138e8d1c322b342b34121890a36242428243149e0482121c2dd18662c6a090c08d090a009409087e5041a2e1a090c38d074e0eac3f98ccb19b233c45ca8c6d19d6) (q (ReplayFast.packedGroup 6 0xb845758af085c30b8416e8eeb04f119360e68edc8c6f11e45bd4621874a3f022d0c3af0a1d141e5688200866307340be853b0da216842838330834f073429d81a705a20a7a0d3c1cd034d185e0168db500ba38f403a46118a0a0b3204cc099181200845c14425801e109c21289250a0a0c6c4b644cd882223820c6c5d1099904c652184a71ede291a013cabb0c22300c5b88023040e00bc77b81f916ca1024024838d184211bc60e818d09a600ec3158ee7026217b42958c190eb60194606802713c9184630881f7177d184603482068b2f0e7c183800b001a165a302c029110235c430286308bff07046b845f3936e01d22e9c46d1e1117162f6869106160c4c1b645bb9d160edc6b9887707722b042d685b500b2016c09e82a1152913ee1c884fa8b670b9c41b45338c5e1ae4318802909a62524299459d9b4e384a18dc58506350bbe0b182ee802b00542ce437b88be0dea0bdc15f02f50ace2dd82b2854b1ac43c04257854a095a22ec45d0d050ae60d782b885bf0b7c417459d80121db2150cb2905410aee00782ba8b3727f448045918a0a24022c7c41d1ecd146e101827103f512d61658b0682b305640ad815d0ee50c36013829884e307c40554267896a245a0c0c1811d862bcc5724239810a08720fac0851659029605281c39b721d5a04cc02300522dda024c09903862de4624803b18a6309c04f81d91816008c28d804908a217ec2f6830d06820d0c6258b21040d07667ff801e813302640e18c4918a62de461381d90ff2302a0ecc03b10f6146a04ccc4916f20264605803b18a6309c04f8d1481332de461c81030386314c613809f009a17fc3278099015607dc62b84c3047207cc1738c448133314c5bc8c27013e30e408181c30ed61df404c84c318ad070e5bc81d91872070c61341d996f2076460581bf184d07660d78c5316f22b5c0fa8bc903d207dc6138c570372304c195826718961edc0ec41f580d207d41038c5683eb0ce462941eb807614920cac1af0cc104c608181c1026102660fb81eb039207d46138bc9182e304c622809900a6065204dc09b13d506ae0a682710355124e25c84928917078c245424d947a163c17182dd049a089c2e28e51205e23e22c7c5b3028235aa126c48515d6385c774814f0b6605042e08d6b049a0ef4380424d829e05042d98d6b05c2170417182dd074e0eec6858af1147a093457a42d5942209d40398f8e81c30b7c09d814701c10a0e1fc896484d3009c14f41ad863602ac0fc81ad08fe0bc20d6c31b015601c403981f90b2207c45378e2b001e07dc2548f6f164e09a40d7848304da073c16a81ad1d1600dc2c7884b0fc20a0c1b084111a962ed450d8c828b1f02546858c650dae2e3a134cfd30b1e0ae4798892f199609a468c4591801e12a47b78a3d004e16443a4829e8b23117c17889288b1f279458b431b8636163c0c98a930ae615fc21d858b001e072c41e853514a63ef414c839f15a5163e2c5857f063615cc21d800f084612a47de86190489160607e87ec887b3a8414f431b8b16003c2bf8573095210f418d8619147a20f218dc43d0afe10842b984a9015628f41ae81f1107a11047c58535063510f621e8575947a009a21ecfff039d030e21e80c28acf1c1468d8b8d17d915267f088908a73213c372453389a63d6a294c485012d14960df89ea8a470d5c40b428d84a60a3228fc46f004607040c5451b813e27aa1bec3b5007627ac5058048840f02ac00f419585ce070c01c8f05040e06541be864c89e3072413344d1805a13060e68660896b22441648908893f264475689a68927152c704444d9076025c14489a28117022c1a641e387f2078c5338882889316b456a4443801e0b3221bc01f04050cc62bd856f0b622e120a4c58d0a9615242cd40c38292030a05dc0bb06610e0e3e881b1836236921c0c31316550d4628e898c85df08bc14282ee86631fa43288350856312c41ab8754817716bc456401b81560cc41c0843f1c3200cc0b682dd012a35ec0f980dd0706006c05d80bf010a021c21b882105262a640fc8d59125e0ebc7b78eb9056110de28d8d7305390cc6019816d05ba0e0c0078381087e00cc0b68081017e0bec2f2833105390e0670c8e7912210cc66b9893c825704ac14542f38452167438842bf88de062431786b909f23b8c2698cfc84ff07fc4db81dd05a508d6168893e842b10741ba8721089a16d47d8415587a6099439b413180463b1a069c02101a5009e2428026817316b451f4027804e02aa015c4230b29009e0e58155004e003c0158d7b01ba02e40b68dd305f616b409840b980563d147e9829b04ea03dc2d68dff1f45009e0aa802b035e0b0406e8d7b1e8202fc05d80b903e607e410a816d05220bcc1658f6f1ee637fc0e584830756006c04a8027048621dc19882b0842b07e46bd80b9017603745aa8d7f0536072c15f82750756246a0aac485015608d40aa81cb1fa601cc00783070086396c5608fa282ab08d42d18dbf1c7a374c0b7843f090601a40e581cd035e0a6c0aa8b2103e22d943af811f1bfe112473085c9073e1c3c555827f19b62e4460d83d519a9055603985a302de39346e9809503fa055457e849b07021c3c10a8c8b1722319c66f8039050108566e981fd15fa126c1c0870f1c7a003c0b78e4d1cb601a46ff8a37042a172413fc27f086e) (ReplayFast.packedGroup 6 0x15f42b88183087609ac21c879286df0c1c0068eb08033081400c8df281f3285458e83c707a2286202ac05501f1095e02a825686d30154314435b80aa188a187c0550fa50c0e02a8eda85ab01542fb42ad80aa1892117c0550c4d087e2be85710561085615b84e2833f158442e41498bba05220b5c7b70dfd04c61b384c882270c3c234400180021c6202ac0550a21036e01187ca80ab036c1c6805481b704c408980db0ded01565b28054823b08542d6811c81c33d0c26f8d5303060644018850d01c23aa414a819f1bed04d629b850d144a07ec4fe411d8b560ab202ac1310cca044c0b586650dea047402a84350862087c117813511a508be33286f5023a01542188433017604d4472421f823a10bc40280fd0ded05ae02a83a902261f9c00686f706de16a42cb89ff0bb605ac2d3893082d70154215858506661872098ce1700a9036e219842f01fa0c0c0b540558a2a01541cd811301b6199402a81310a2a0e441d185a880ab04c406d866500aa187428a821f0b522a8c34c86910c661b1c5b283ab022635e41fd81f31e321b8a10fc13101b619940f8c02f081104c637a81f10262044c21a8433085e1bdc28880fd16bd04c606d86650dea07c402a861d0a2a10d42178b65074e16a42698aa3065e1a442ed86c700ba13cc295852d1ca21bc41a4857504d23f2c798813081b7015430e80db06761bd206dc51500aa187410f85a90b2e0ccc2ed40bf817e036a10fc33b0dea087c1d5811306de1bda10fc39115461a643198e030dc63c6406e811283e30e5c28a405580aa081a0d6c46f0a65015637c801f03f207dc0f8842f0dda1b8c1fd86f7037e008c0c3862b0cf201542ed849116423c045488e3d1e4e221a0ccc1ad16c905ae21a843315cd048e5d28ba306722da2076c1671c5900963d08791040a0092074c36907c100967578dbf06b636fc4de89bf0332048c0748dbf10760a140b580dd05aa0b9400c822f043e0fd4153854d159a0a7c14c85dd088a009425684b901da166a16acdbf137e26f452e8199024608bc10f887910020b2466e421f8332048c117828506c21ba20ccc0e9121905ae0b5816310e503a64aa812303320b0407488b3058626520ccc4850246255416a8199032636fc10f42d58032048c4aa82e512e209342de84cd05360b547548574899b2554701808512e22ac410b421f85ca278c4b18f990ece19cc35785bb099a279c10f8a5a899b0f4426683e68b7721cc400841107cd048e09189548b73172c75e41239b52268a07cc0f901f6048a186cb9519e2307c6368ceb08de0e5204dc09b06190cc604d83308b63026c2dd4269813609a21c4c09b0711055604d81548187026c061458381362ad22a4c09b0da914e604d85ea8a4b026c61944ef813625d2271c09b1519126604d8a5e891b026c46e448b813617f2220c09b093110e604d8a6287bf026c51043d38136160a1bec09b15710c9604d894e862b026c34f430f813616c2171c09b09c50b8604d848c85bb026c21c42b781360f7a158c09b07a50ab674883751cdd011e04d8213008d0a06209815f1cee36b44384093813616fc00b809284bf2124481424d8016093212dc2890ba90946337866b0cb6198c156825e83bf071c0c781de81d3021459480e8849b005c4ab423788260c52113c00d048221720fdc09b088107767d28d0b0a4e12cc504848b1429067e32a819f03b9068661f81a1188607ec1958c3c83f7089c0fd8ad8844f2f0c0d08c43067230fa107c1c913c907ee0fd8d89180e2dd40d08c4308da025461d81eb183507ee5ba80950342310c60d8c3f015630ec261803b03f6301c236852483f7306c5ba8095039207a460882371829068600f80ab003e2dd404a8c1b03ee301c0df81a100920a0401d8c3a8343007c04a8b7503ee2d9460d8c07037e0e946208c3b00460df20cdc0331e8901fe172808900fe0a1413382890a5101fe172807e8113211c16487f680ff3fe438782c100fe0b243fb819b1fee02147bf81d70a72022410d8217116e1edc11d85b7032622c415e872b034219747a681fa834302140eb8217034201cc7bd419b85921fdc0b18ff9045212cc158871d116238f4591407f9ff21c3c16088bf033605741078c2b0ce619ac357868d1b66089c03f80851efe075c29c8089042e274c18787b704c233244dc420f9ff21c3c117824904ce02140eb832483373fe438782c1001e083c117824904ce0214074c1d70436085c0cd85b7003a03a415e420f83f6211c07588bf02ba3fe438782c1185619bc339865b0d5e089c107808503ae14e410b823b0326096a107c8bf02ba3fe4615866b1b6619cc346870f058201fe7fb8e3d1372083c03f81d11e4e274a113cb2302420f9a0fdc8ab13060b244c741df83ae288a0eec1df03ba2cd20a3c1d7056e051c29c410d813600bc2dc401d801e075c04482bd03f604340c7801d033625a20accc73065631aa051c22b00f6028a0a8c549101d053e2378604828311b4408409b8282026c0a785c105c60b742428a3d077a276a0a0c09b02a2050417182dd015a089a033c1590f0a019a04dc2e115e2193404d852b0c9d026e1708af101362c0429d809681372b7404d8abb08de13bc44086310a66185457d825115de02cc3758a8a81372b7427782e115e209345548a930c9e14ec580846f15162bd401c809a8c9f))) (q (ReplayFast.packedGroup 6 0xc606d8031060e06440708c8f03b233bc05f8cf1071a0e9c1d58ceb19da134c27986c70bda065e3ad8ce0832302fc67880db0a5a1cf466540e19d32036a05fc0db1d32323c39e8ccb032206bc07083af197e02fc6708255032d07660ec80db8c7233ac06d838f05c1036e06d82e19c3233b206dc63919d631b406d8e1719e2134c2378b950642332c1708c8f19c21a043ad432188de14b4772851e85c311e40bf803303960c8417089e50dba14642348f4509d5036e01980db1ac633c206dcc6d19de11b431c8ceb09a615745ca842d19960c9c31886cb09e614ac4b580db191d0c9e31c8ceb18da33bc2ae8b95085a332c269867f0d2e338401d8f5f076a1d6c65f836d0616323c05e87c307b20f6c1a08f1300220c9c6724187972a0ca46368021035e0d0c3188186868700840d783318c062d3c6704329865207246474329997e02cc0d78255172a008407d8039015e2a6a191c4e1171104362b6810c8643007c70b84ab0aea0b8208fc0dd14da000a032c11f0b1616140328027023e0c6c1f8411f8afe15cc0fd858b001e1614242811e863b408c41b43179cb63e3a17dc9db05fa3e8a179c91914da08cc52042e3808e1404141c0190435047620e811c8493210c20089c9090a2a9a11cc5dd0e15012e014862d009500f601e87c50e3107361f783ed0b6e01747988322825b0a0c0e68944823f3ef45a685491251043e291881e804f0bcc21f85e30bce177c59b801f166214bc17d8e5f0156168c0fc811f1c3208e42048575021e1c3c0138cd517220f5466d410f85fa0bec00f82711bfe36fc730816f1c7a17242d68b370a5e02ac2d18e4d1cbe07e4038811f021e07dc17181ce821f01a422a8ef5166e0fd4250885d0e1e36bc08783e3049210a4370812d132d0bee1a4801e85e737fc00f42b5904e34cc1958d2a856300bc03a801f136d03e607c8fa504661de2135c3eb1a860e446a542658aba34b2057c635015e3c3c744424b9086129c42341839046129c40f40a582d20292024c2c91a7d00166b88631000a1d92001cc31185a2dcc01d800302fe05f43778c0f180a02540da86d6800709945e08003185e01240c1826b05620c5c61a8eaf16ca00bc18e824b066a30dc25587bd1a163062125c31708fe092c18083e88307012461a82651782000c6178f01066a30da024c2b1068209945e08003185e30b45b9803b16ca0e3401783f51dee21f402483b509a60c2c33e867b1ebe0db41b88c2907b202c40c18d97092a1db2158c2651782000c6178c2d16e600ec5b2838d00ba00bc5908da3064230dc23283d9063a0ac41fa8ef7083a21f402483b509a611ac1b686930d2217bc363830b056a0d5c7d242b58a5613e2158c2651782000c6178b21186e0cd461a426b86922b62001c26517820cac1948b65186e30d443e8b73071a3bdc616804900760d0c1da84d30616171433e862b0cf60dc400186a503ee3012132c069040e0ce461b410d8af20ac204fc1bf013e3b12005c00b04d609942f284bf035e0ad400f84bf069a04fc0a68d8905f6043425a42b5803e362456c81ff1692080a005c00b06960992005c47f04d61bbc13285e5056a14d416e8eaf003e06742ab8af3001640bc26081fe856b09942f28ecb1b3909ae813826588fe09945f58f47035e09ac0f781b084d705b42ce4265889e09947a3838284cb099414981af08fe29444168b6084cb3d1c2f28f8d05fa1f440d9424f9a92157c6a5424b9b2a11fc37940e1875e038211cc60f0b0a2cba114c4d305ed085635b8a591b0907d61388e2a837b06f476b41dd90fe08a442c41cd881e250a0dcc3ab075e16320cec2b10aaa11020c0c0fd0db105ce5dc855d176d055604b88b9078a22d209dc1bf03723002061c1d70fe1003604981550186137c2a78f4b0472093c00b8e8f03fa030c26f854f049e003426040c381263a840b985dd053e07340498ea102e61774061813b053e137c5de82390af616bc2d6815502de04f40ab8277030609b42f881fd1b5e29a457983bb168a07720b9c1550126164c19881fd01263a8426f81830a7613bc28581fb053608543c9849705610556061813b0126137c0c185790ada09c415e8f6b02a9030e04984df030205cc2bc856d04e2030c29c8265056a3fbc158417389be05cc0c0c239010a06720b9c0931d4207d40b98ef10536153c2ee875c82e705cc0498ea104ee09841258ef7005e2d942258505074a258c6b98e3b201a060432a81dd83de0772125c1f50126146a0fac17303d202aa0b9c7f9012607f2061c1831eda021c06141598bbe407a049c093059e3bc2049c2d102e614142c4857d02b236240fa82cf1b5e024c6b98e1b057224f20fac1730a0a0a7a0acc1730a0a137c2c4857d0b0e15c40c181af059e36bc1278a6901260c146b980171c3607d44b1824b04ee09941308155088212b47b68083015607cc07c8fa503ba131c252815911de32346c0424b89be024c0fa82cf1e8602ac2be85890b0e024c70d81730a0a07cc5618215072e087c80a8083159a15946778ced065e339210ac26504d6073a0b9c4df059e2af4127409389be0b3c2be8183042a37cc7b680930afa162422382d102e5085626f82cf049636bc6b985710afa07ec1608445043e055410a848704d62c9c0e781e702220b44033852701f23e943bc836505e50e8e242850a872f) (q (ReplayFast.packedGroup 6 0x2fb401c8d191c320e7c0c6c003000e345a0bdc07b04561cfa0bcc1dd1055051600183930736348a086c50703f903de12c801f1b1217946e382b1040502460488218819f22bc3fb827b11550296259807b06ce0292054c841019e22e2020c74705d1003600680a900823a843fc82b101b50106020853b01ee091428440f7801a02a46e940418a76143c29d850b001a1784054853b003e137426d84d91bb205e40208700801b02a4007853b001a3aa407b810d028a118c14f829b0686200c09e8734828b003439d410d8a7600347e040f78a76143c006c53b053602a43bf81cb01ee0034007853b003e3f4c13a82a507523a7207bc3050152007c077c4c10be6036a054c1a70a7602a416885090a1e113c12240a98a760a6c190829f039606340f6810d090603dc0ff8275028a04f40a680f301de082c54480a905a605ec2be808304aa16241bf425588961e4c25b825484171194377820b1c763fbc10f41ff8a760a7c0e5829b064203dc2d685bd06fa16240ff86ef069211820ffc53b0b5a16f41be858909b206340f6801f05be2b6431085a3007f073401f418d803e14ec14d829f039621ac0ff832101ee06342be82cf12f602ac196844701f1063680085090a1e09fc26c830514210036006872c82f33f246e9403f86ba36d2008c4b30319002634180090e862792004c17f08f236ac00f81cb1c1a1a0c0048011007e098426089e512da232416e82cf0e3607fc5b28eff08120cc411c8b41063e08841a54165859e3a6a072c44f01ca113c4de85e502ca408402741658f5a113c41d816505960b044df836702f2231416888e30a8a08520bcc9bf10760b040bc828105a227d2140c9bf0bae0b043a9417986ce175c29584131cee1a9c35486b30cc6186c3648383132a041c2a28b530cce0a041558d871bce1cbc4c380cd01963b8c18786c700f205e21c1c293113d0dee0b483dc86eb0374520800282f7087c169416582f60594564434f81ba2464001431b862a0d3c30586c306350d3e1b281030d450c6e1b28710862b0d94259874482e705cc5da43019b0a36bc52c838a800b11b407e800519410bc613b8e6485bf06ec5268ace84e312e455784bd060104be0978e7e84c7145c27541f59d5e020c79840a78066029a0d2cdab0bc236320cccf8906c22a9200fc027003d044e80e87b2821b085c509821880cb26ec4b94027804e01940868587099d043601385750a4a06640554065801e009c086853b144e01940068ea105363f4c2548342821b009c2ba8525004e15d4032847f05e20c6c138826280cb10f4013c271012a397425d80651ffe044c08685ad08ee009c243837d035e168c2558ef51d1a2d1438781a51bfe07ba0d2cd271a622ea41a78c7a804f044c08685b50b5a07d47ff80651cba12ec0078271090a009c28c851d092209e434182df168a07bc5c5891d1a09044e0328978821b01940868ef5168a07d47ff8e5d097609c425084ab091a009c2f48485084a3c9c22e8374821b07d4032810d09220c545a281131cba3ffc03284bb0942009c2f48485034a0dd45748e0c834b12146c4848506ea069470686370ec62d541d84375824207bc5c58a4a8227123c23182b70a11043625580659cba01942548375022604321bace5d040e01cc03284a9001e29bc23a8793060d0436103810d0331044e00785ad08ee044c530437181fa3ff20a9c4b302a5065e0ad806f032d0d3655f8954811b38f4495406391220d34031841b080a02344a2434d80c6105444b841b127502364488063011a0fd420d882307b20d341b7c3c906db1e2c04b406380c624441fa8ab685130a24733406387ea10fc208889b14ca153403185911141018e3fa801f0a9a0f1c44c83750e820fbc78e85bd1e62018a1a6c945023a2502097c12f1c210d2e014901503dd0d0e0e58ac4802f005c53b42558fa200a2057c0b304aa02ba198c423004e1642051c36701450ca60078610864f0e941b742398a0a08e2190c0930d61089e00b822684b7058c12d42ef8bb20bba186c4a909250056009801485c3119c1bd406188be01820f1c43f03c504ae13b812a827704ec6d842a988be2ce2146c59f1b2508562078e3481eb106c253859f1c8503c6043859901e203d418b41db890a36220ecc46f08da35320cbc4a70b7106464b08ca6830f081470640ff892e126c16e40e1890a0f7a06dc51b086d022e80a86ef0115031628e82a8817f0e34183404b87a220ea01ccb931a3500c607f8d7080532e540258031183e00e4665802919e23f6c0c384df017e073c23c8469018a33ac1d28621126236bc245809309c9031601c80bf199600c46368c1f004203fc1c980b50bfe114c17b8ce0817f00c460f804b0072332c0c3802919e2072464780bf0bf617b4062819719d503161d28214817f012c0e48c8f0062307c01c8ccb00421162025cd890062307c5ca80210072332c636820d1dae0cc43184039805233c429d803913ca2e54670803b0062307c07e87f918da06c402540398062307c5ca80fd0ff231b40d781cb191e00e40254029817e31b42378031183e13b45ca80fd0052332c1068e410a5a203c317830d030e197c1468d84805300c405f8b9509da0fcc0e580290a562792014c031183e03f405f8c6d08de00a41cd858119d6031465f80b303b63b8a05fc03509823624665852d0a51) (ReplayFast.packedGroup 6 0x134c01b40398122009400f8bfd08d61cf45e781890c5e1ae427d80378c722fe2019c02116d900c60378038804712bc322401b803602ac0188b8303e62ea401b80291c06008c77b83ab014e2e8c19185b28047006c0188b831c06010c0198bb500c6008c01f83b08087006c0558031170607cc5d48027176e380c49183a7074a2ed42ca856316ed00ce00d803100662e0a018c025006202ac7e9801b00e623ec02180df16ed010e5dc8027176e11b4720839b0c5e1ae41838409176a05cc1a481a309ee1d347954031804e006c5db846d176600c45dc802500862ddc0d68e408087006c012802300c638645da4031830a00c4006820c8063006c5d98027176e11b40558e171dee2ddc5da8bbb016a018c01881a7174500de0f98100806702ac03981948037006c0118033003600dc2ba84850086321c26b8c788087006c01b85751fb602ac2428fd3005201cc0f981e91c0612ec0e4804d1f16010c2048e5b06920de4685404d8156380c1d8801b0aea07cc25d81e9012a0094191804d0bf618f42428fd3005207241dc8f8b1a1602ac0f981e90052009c015841d0c2e092c0c840378066006c2d18fd3005202ac0398ef7060e0e9401b81f303d201fc62780fd034e21340e485a509763e2c0bc407f803602ac2d180331dee01cc18383a5006e00fe05581e903e63bdc1a48073060e0e9401485a31fa612140d38323109a07240e684bb1f16078c7bc4037804e3214641832f007e31fa019c01b004a02ac01380950046027405e8c51073203f40a7883b1d8a01346a6845308a217ec1d28d390bda1a446a283b51e3d008e0128e17002e02442ba80330976008c03f89ae80370094055801b00c6021405e8091006d02f60128027012a02746288d4901fa3bdc0ec8ec4813b009404a846d1ffa27ac01d80fd188d0216055801b1b7e168c6d48025122602f42538037010a362417f408580c602140568157122601a43fa8183102a20747ae83e710262d4435440379b52009470b8017013a099c011401b806e032400d80d91b12302206cc0251226385c00b8091013a12ec06c401b804a244c6c48c091c2e024400d809d01b3097c01440c981fa009440740bd804e36246424037804a025401b86d7004a009c04a803b06e234e201bc025004e025405e89eb006e38344f440bd83b211b470b8c5081730b4c38781a0816f09e42de8fd508f604aa054c0dd000602a44de40a78aea362204ec0170067007c1224023803e027405380b70b42008c2ba803301dd008e04e80a71a5e2ea404b8d8918f6008c236818b0c62180c6938b0b07920f441e7894112961d7c49d40b79a0a029c04e8ba90206223429685a11a61029e70b8244813b027419480dc813b34bc4368c7b08da2ea424280f71a4e00ec04e809513d5027611680288123386400b801f013a385c04882651a6102766978e170123224c1274017804a005c70b8091013a05fc01986391c32037400f80a701560d242d88f2a814f386480c80070a5a352c5ff833b1a990276048852b12d50246019801f013a386431c80dd075e025c053873903361e2c7ac817f08f22a841218090814f05fc4928900813b037423c8e99074e0eac00f817f0066066c04e8739154102761d783a7075605fc053809106da090c0a4809c8123352c0488c82814f025c23e825516062404570812d1226026e2538d48802f009400b409184d60afa00bc0170122026c70c863901561bbc05382230051029e0198a33049a170c43b893d077e3d143a48619075e02e204dc2c10066032403481ed1c2e00a41ff822111220bf43de89111f4e245a048c01715863864019863901561bbc0e781e701223d0443b4091815600a424282fb012228cc07c4017813612140148639001a15d40198e19014e005c227894d13b5005e37787ef002e0362053c6ef1466093443b8fa28137003401984c1003e18e401481170a56244c184809b014e02dc05e82ae814f32045d98ca31a6a076401189e9014d02de48783b518fa34ec1c882be814f11cc18c81ea8137045c31c8309122614f404d800d08ce029c27589250aa218e40198307071a0eac3c5812d194a350c05b8d36814f007c05380bd05660eac0dc80631a9216942538940822f026c31c83b7053e113c49e409b88ee14d42434025835e00946c4809b022e06c205bc0b719fd045e0d789e5036606bc31c847902fe00346c4801f006600a400587391c32052c3c588c90486270204dc025041600cc18381af03663624006863908fa007c12283ab04aa045c40c809b037e00a208bc117108d09563c589e4848b38642ca420b835e36240d841b3805206bc6c481b281372edc56f8ba8804b3d1c0d78029041a06c400f800d0416026c0df8b7717723c641cd862f035a1ae45d98bb913ca0094295839f02e613da105c1af0016279204dc1af041a02640d88c091706003464380fd04160914006809a8417094c130820a848b2804014420b9aa231da0f2c0ff05760792029c0530bea3e0a0ffc5a31b4e160a0d3c00d0ae9040626884ba80ab040402a418d96561a2c6e4403986b23772003c5670246001c6868bed0072069c68c80dd0b2e0632003c1dd0b2e001c70c8002800f008407e800717de2fa41ea83b500760d541b18f63061507760ee8339066e34920eecbf3066a2fc2003c3391a1e001c69041a79a1a)))) (q (q (ReplayFast.packedGroup 6 0x1460f9801f017e31cc2358b7d022e300c01081ed18c2122402180a9027631640bc805103e231bc05a84d302ee31a209dc01f18e612241fa8277032638343e18d6d038a081463182530c7608fc33486570ca61a5c31f86cf03aa074c6358ead00a2115c1b983e518dd02fe021811703e607b404e80a9001a05e40c080bf16e205d409d418193e205d60f88098817f3c640f88099035a32440da8b96813300bc70687c31efa0a842db826313c9010e08b81f303da02a40218099018202fc006801f030206d40c181751849060e01483350815060675d8b9a82eb33e46578ce9192a061c0ba40bf803e31cc638832f18d502660318117008600bc05f81f3013a02a400f8c2318e233d45cc846d030203f46608a2d1022324a021c11703e6027400f80430182060c5b2838d005e022c48580059a92313c6418bb5013200120c1c02f12fa022c4e0825503dd010e00680431cf20b440904043813a02a400f80c1005e010c7b489ad0441010e1698e2f04861e2c14f40098012010a0bfc0090be505f600482fa81f3002407c417980120e82007c00f04e105ce004834e81cb002407241138012044a0b7c00f034905b600482f2818700240614135801e04d2033c00900cd0576007826c82af003c112414b801e18620a4c00909cd051e00487cc828700243ea412f801225da096c00913bd04ae00485c6822f002480c410f80120d12080c009136903fe004879481e7002411140f1801e06ea077c00f0a41038e00487e281c3003c43240df801e0c9206cc009123103260078748818b00243f940c180122b6205ec00f124902b600487f0815700243e340a980123bfa053c00f1ed902760048f0a80eb002403a409580121dda048c0090f59023600487a6810f00243dc408580121ea2040c0090f5d01ce00487b280e300243b7406580121e32030c0090f31013e00487dc809b00243eb402780121eaa012c0090f69006e0048782802b00243d8400f8dde002600a81a7002a019414f801500ca0a64055807100e600240078d5b0a3a009c00f801b09a207f407f804d04ea00940cd886312f62bf40d0803f06a61d82026c015003e002405584d103fa168c032829900e209840f28479002a019414c8261003e002405584d103fa03fc29e804f001e147403880270036051c10982dd059a1d240ce855500c2090c15a4009802a0034032800905a6005414c80ab1fa61c4c0f685a30a3a00941308479151100967e980ab04ea09048068e5a801302047e985a3004a005403282990a3a013401385dd059e002413a819b1b5e02140718b0d07620a9a042c0ab002a019414c8fd3001209d4013801b07a615dc0fd900d200a12dc0f74081815607b4013801b0f6e07ba032c16d1c76009c040404f801a0052026c01b12260d844888027889e009a01ec92d112a24cc386891e804f2fac00a800d04d1005600a803d0036363c04381ee802b00f400d8027002a02ac0398071009a00940f4804f010a27540be8d89090a0192042c36116462814662404f807a006c0278b4b163d013e01e8081010a03143db84f0809b02ac026803d010a006c242807100e609e4062817f1ab6013c5638361007a2b6a042c19900350136055807100e60054013803d003601340d78485010a07d40f74085971e33446328cc708da00ec6c0404d809a3abc01e808183de006a026c03d003601340db807f92260d84488404d804e38345aa822119a22b341254015802a00f400d8199090a177401e801b04f223f428e8fcf009a021c15481a90a7e10e44fe4065807a006c7d280f10aca0f440a14015807a006c00a80a906c20dd200ac027007a006c10481ef01e23e8c56d85dd0a0a0ca45578b03090a0d84012801501c206dc488403d80ca36240328beb041e06bc032803517d600946ed817d02de380c7e980ad09060d247308dff07560e7c04085ad0b56091c178870f0172326c6838d01007a00fa032c0ab010a0bf403f817f02de006c7308dff0b5a16bc7988e5f00e207fc0568af70102067c113870f05a6019441c83571085021603f816f0b46369c24c407f97d606dc03f81cf1c7a025c00d83cf021d01367e7804c80ff02ac03f81b700360d2420e835d039e242a03fc9bf036e006c1ab81cf01190136137827301e6030418b40439226245c3c68891032e241a01fc03f17021fe401f8b81009a010c5cf807f039212147ce82f91f1101fe01f8d891701010e5d48b910986010a026c03f17023ca400f8baf17522e44261803f170200d42608065108500fe026803f040e2eba01fcba9007e013600f8baf17520cd41958bad174e38642cb8ef703422eac2e98bb08087007c5d7403f86722daa01cc15d0e1a04bc16483331cd500ce20c8fb6804b07cc0554017802e2f1401280fd16d9009601c8bcf002e2f140198bff073600940a78b6c8073007c5fe8b6d002e2f140198bff0ff22fb4296846b072a2fe407e839b004a00042ae8bfb006f0e7c41d400181fa0e6c29684f70d9618543018000806700dc5b68017178a00cc012800d17da00a40558bf7169e17ec2f6863503b600e40e48bd31b063c8c1d9820505f500e66c48037802e2f140198025179e00345f68029037a18c43018b6d169e2fda00bce170122009400b801f17fa2fd45ff846b00722fb42968b6d020600dc27a86cd0bf20a3c1738028806f) (q (ReplayFast.packedGroup 6 0x26fc2cb8695012e20ec0488289136100de5938013089e014455b83f50582010401b80bb0285010622689bf00ce013443088d906ca08cc020405180262c9c2ef8d6b027a169c02885bd00ae0eec1e04057877a3d92028cb270bbe169c1c48013164e037422780511ae637ac14d814480a30f04009c0130015013e05d80fe809b013c04a83c9009900f67018202806f0b440958028806b262c1b280e2806314fc28082e3043900be02c89dc8043129c0004017893a05aa005c02b005e128470c80290672002c5b38bbf065a008407e859717be02d41c98031179611b404c8017001a2f9430287ed028206bc29589e517a100c670c8bbf16ce008401a84c10fce2f645ea822917c900be0c1802906720cd40608be08057007c0004007964e00ac017801900a20b4416080070062003415c403180fe018c08c402f822e00ac02882d1006200f401785dd03f201d429f8b03155e145c0f080c88063001c14f8acd0572203a016c00703f900ae00f802f02fe001e56881f3006e2d940fb800700560564281854b02b9001e0fb81f3005a2d9401b8007006201d402b802903de1a5480380a680b308cc043404793b2129c4ea4037800e00dc01dc12d005100de0f98dd303ee001c0008ad103d200b401480c100ea016401b82bd1d1a154c0ae40378e1e0cac66b400795a200dc01681f30982001a01bcad116ca07a401681f3022e00dc26081c9018e044418085c30432085c22f85af027e05340ab80e11ad603e201bc115038e0bd2009c4850011000600081171c322f8c014833719e9000600087f918e630945cd80fd002633d46128001001a33e450f8b9b0042204464a839b12d614ac3f6803719e5004e6128001001a33e450f8b9b07ea0e740a78811005206bc64a8255025900066718c2517363344010803b000231cc58481c108a6114450f871905ee17ec67985ed1dda0ecc19340019e8e2e6c01d8c2519a203ec38c85fb0bda00047768d8308e232540e4820f09fa206a000cb9b0076309438c86010d3a184c2fd8029006a334407d83b3076a33cc0098cf9073614b400083d70dd6034c209843f016233d42b285970115004e6688b9b184a13741d283870d6e004c66180af192a072423c8e0d041e011c02d4055908e021c0228916802f2f340298017003e07745f98e1908da37c404f8bd480a72e8c00f8ba50656048c0608ba08063017403a401d80d226a402989a3010a22bc0ad8031068226ac41b8a6d01ba0f0c4d2810b003a015403789af017202f4061855880d3014c04789a280ab014c4d18085115e00c41a0801f13560d7c03e801d00de105c20f813902ca0b044c8883714da037405082d7020e2f1c02a803d023d014e02983f5010a22bc0ad8031068226ac258835f003a107421089a916b226ba029c085115e00c41a0801f13560d7c00e805300f226bc20d809a80a722bc042806f00620d0400e801f13560d7c03e89a90bae1d3c2088d4912a606341bd84a7062203144d782e1061a0572018c9a100d600c405d878b134a20dc034841d0786268a018c9ab010a26a401889530e9e22ba018c8af1356014c4d58085135e065c018406b812e268403580bb063901ae4a389a880d30214457806f00d200744d58365134e2c9c05d89a301ba29b400b89a5013a0dac1c28c4c80d3007404289ab135e22bc749819700d500c64228990803b02144d589a7003e26841c086890d0e1a8436486bb006200744d785cb094e1ffc39284cb13220b040618200803b02144d389ab13420e04347860d0d121a8430d8313003e22bc0ad806f003900c604289a7135626841c0868f0c1a1a2435086850c360c4c00f836500d202fc4d788af02b600762028109006204a424f80c5015a0b0400e40bf894e100c19e40bd80fa1ad203cc54d00f20cc404b4079906e0474811406b932221144a940539352175c042809305820b3c3a98990803b153c7ae81d7003a01640fe802d00e9010e2098dc90d521b2430d86a70cc61acc1b385cd05ae15ac155810710e21514333806b0ad21354073804305aa01e402940b78032177405e858c8127006400f84428033177405f801f003202f42c94019801a14c427f85050bba024c2b8821f03f6006408684851faa2bb409d80b71b1206da086c00d0f7902de0a880b7000502fe27f8505017e13fc0a485850b12141424b83a3021905be0048e73122505262b782b68277141406e4135911601ca098c29506a100e620280388063056c01840a58456029207bc01f02dd03c600f88e681df007c80940db803e3faa068c361042902fe09a850a815308c4098409981f617fa041c3c90101002607980c501ee22f4168800880b7006414180d10a3a06aa003c485003e016c06d820f02fa29640a4800680b7016c03a818f0131016e00f8485010640bc02d805d136e083c0be8a5901e2052470183b70ebe07bc1cf8854813305e406d404385b601ec156403d800a002e04e80c1005e00a404580fe800b00f40bc800b05a2016401780c1035e045c0f9809d003e2d941c6844f0906022c077842703de090c002403d82f2015c00581ed0396085c056400b83da02740548043007a00340bc81f100ae026410b80f28013002c004405185a2031201ec0510086027403480c1005e2d94014808b00fe10742278b27007a0d5c489405183e602fc028800d18e9) (ReplayFast.packedGroup 6 0x246e486ad0d7e0f4412580a88003001c0158019003e04041fe8000800f00ac00c8003000e0404486802f007a012c04b402f8032002401a8003003a017c72b8039050d001e0158003001237243598675000e1ef400e8e570dfa0b04049828a800f00ac003800300123724359867504ee1bf400e8d8901e100ae0118009006a275c014c01d046600a2011c0190046261c015898f005e00f416887bd1b9a0a7409f803f01b6072c11a403f8a062cb2017c023000600246e486b30cea22ac00f801d0466395c30382c100a22602015c023106600ac4198f93000500ae01188ab000600246e4802300561ca439386a90c3605a4815801d117a09644c082c116a6032c020402b8d6619d43568609000605a40048035120a08c4419804515660bbc6db8077003a261445e84bf1302086c53a88aa8047000c0048035004600741198e570dd209ec13e802f00560022017c2c1012e024c4234023804600bc01f803d053a1ef201fc009122e08c445f800300aa0dda017c0230012007c017803f112100be01188bd000600241028019006a007c0178907007f08c4010402f9b921aa4364861b0d4e198c0b485d70a8a21c42b58b530cce0aac1638d871bce01b40598f83047a190c32086150d7203541e884f88047000c0048dc90d521b2430d86ab0cb61a9c0b4803f005e008c29440419b921aa430d8169008603345a940238006144c1e886fb001200d429588bd1242081400189ed00462a3c0e587bc8047198c2eb88710a8a0aac2b58303058e199c2518de709aa008a017c003001237243538019005e025c02080e4805f0b6401780028083170c2f28040807f00640c985c3007e17940728041852e052a01fc19305b2000c0048dc90d4e025c017c51307a2378c45e8019000600242eb801f106a20ec41c84b1060608bc423854705a208d47fd883e8033000c00c83cd0fed006600180410006103400c8b3300110066001815f001200d420690290d6619d400f801900ae007411b8d8b0cee1bf401f802e8033006402bc003081a0e34004801f01ba01642158057069a257c2538c5480b30f2c01e809680af015c001815f001200d420690290d521a1430d806f00b2211c45e8125020e267a02cc06f094e0cfa02bc00300830f34038401984ee0f2c04b8003081a002400e80570082024c2ee8019058214fc72b851d01c5015e004800300c2392472b803912bd010600e800302be002401a840d20521acc33a838d0082395c1e680888083037400e8277010e03640718e7f01720104062405183ae00b201fc00d05860232004c12d0006002400e803f05a2015c4ee403f80060144004801d004a096401e89131086011401f805900f6256c45e8a0e80b3000c004801d007a27744218259004a05a40b786090d5a39dc45d4057804a0b2c4cd8e59117501467cb8096801b0b3c006404181862572004c84315b6000c00483cd137d0026023809705ca000c00f8009047224544ee898b046e22ea004c003139e0fe40148047012e0b94001801f001202b4753898b00823642023c3d1000501061608ff5001b030c0164003800609dc00680410f7a2762020c00d117227540398e93032e256445e8998801b04d400f800d026a0074039816713aa176402082ed0ce6000c01a801f11721d1c1fa80b71549010600182c10082024c5524041826a007c006c0470001000e02080510006015c023800d090603da02bc8b900060104028829113120a5c04b884113aa00d4039801f0002044c45e8999020e065c4ec82d100ae26cc0e58de280af03ac16c85130ba2058400f84b100fa0da41ad82a31a5d014602089d5006a01cc00e81350bb21bf4028895900ae03b4099813700fa26cc6f187b7108a035c0c981d113322624443825080af01cc03788b880a301cc4ea804f862a0072020c9d500e624441188011806a00a2001c0031082013c02089d5002201cc45e87bd117226640cb89d8809f014c0398841008a1214488401180a601cc4208045122212144ea80970ba201cc4ac807b09660b6c089884102c200d40278193079200444e386bd0d761b1452c865b1b6626246e7851304ba0c3c0e88257045e08ec08285411331013e4ea809700e62564259811310821b9c324865b14fe26240cd811a8007000c02980fd108101067d18e330536025c1e48fa300e6275400e86fd0cd636cc09a8041009e26242008a5913a22562027c07313aa04d401a801d0dfa19c435f86730d1a19bc32d8a7f0022064c0d789d500e625647d98de3068e26ca020c07312222784022805280730b04049403586ca013c04b8051012204b4009800b0f16021c00e83f5083a006c033810f002a03fc25380410a8600e457f8061001200d425f813080a304b403880ff01760f0c040404f86ca013c04083c900e1013e027812c809b113c00e4041840a002c0568013003e01041b28021010d010600580130082043c102800b015a007c010800b003a004c18d88468083002c00e80130966010403d84c51c9e129c03788be808301c40438163094e054a01ec2d1012500de12580008057129c015400b82e2179c6ce82970012002a016c02d0401004e00f8b27156e004c5b285890079004e5938051137e004c2ef8d6b027e04f455b83f5089e007c01b844907ee0eb44d185d900820eec02688d9046601bc64e89948083))) (q (q (ReplayFast.packedGroup 5 0x4001800b015a00940098087094e007403881630a861c9457f86df01c61cac06b8026800f0004001800b015a0014009816d01ba05cc05c80e3018613a2002c2770002000c005801d0026021c00d86db0cda1b240878007015a031400f802508361c943698015011a3dfc0ef80051559001e0008003001600740388163004a00d400980870036043c07a400380e2025c00080030026021c00d8419080e024400a811d0105000e001844f0001000e00e80010026043c00d809700e202ac001829b003a006c0008013010e2d5c3398669079e024404180010026021c08e8d7301d20052001c0010026021c5ab86730c3e0f3c048805301fa0f240938081023a0052000c03b0002000c0438007003a006c01080088007001c05680c5000609dc00c80010122007c0558239001e005c240830d01bd001e00182770f7a008a001c00100060034011803d000d008e0008003001222f416580f304b2001e00380968013000404380090006006c0af808d0a8a0b1c068400d8002002401a8003003a003404382370035003600e8001001200d4001801f001a006c04682c3028e3642010c001001200d400182e5009208dc06280ad018609dc4ae80e2800f0f4403840018006002401a8021003a00040568007004600ac014807b096605a42eb874f0676084453e819302aa09dc52c8dea8057104445240298966070c0514023801200040018007012e0f44011806f1d462092011c001004202b40048035000605a475288a4800f008c0038021003a0024001801f012608e416081a31cad008e0008021003a000c004802320561d3c4af4023804600a40048021009d00a60008021015a0074004803500061d644af4023800e000401080030012229445f87f7019e040c1e3817b116a2454384400780020084056800302d2006400489550966001c38e89c2800f006452b8021003a0064004800301260b0445980071cad0086010800300520b44423802307a214a2011c021004600240018055014900a601180090006007c01681d11b9e00a4325402380420004001895f007a025c1e888248043002400f8001004603cc01040238002000c00485d7006a008c04b825905820b2c015871f0e46209445289510826041c02080cb08b500ae00180090bae00d4015822b096638c2015c009000600a635780291b91008e2ad8001003e011c097803680030004011802987ea04840d1854d01dd008e00480350051001e20880028003007c00180090002007472b82c11b921acc33a802b000e014400e8009123a0bbc16240018046000401785e50a3a3684149813f006100be0158003012e267404b80070006) (ReplayFast.packedGroup 2 0x96c17580c5015a025c002898a800f000400988471086000c72487f6800b0a5412440038002000c005801d00e200940038065050a001401a8013010e007c2538d1a800f00140008003001600740388163004a00d40098087003e129c00d810f0836392c146800900c2001c00a858f083a1b040718d248013)) (q (ReplayFast.packedGroup 1 0xc000801313ba22ec16480050ce6187c037841b1daa00cc08489bf139e107408e836f13910016000801313ba22ec16485cf000e000c0b382e50c8e) (ReplayFast.packedGroup 0 0x40268003000a08cc0084005800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22487 : (runProg 6 (evenMask 217) (s22487,get4 s22487 0) p22487).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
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
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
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
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h44 h76 h78 h86 h88 h90 h98 h100 h102 h108 h116 h120
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u34 := (R u98 Z1712 98)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u116 (R u100 (R u98 Z1847 98) 100) 116)
  have u104 := (R u116 (R u100 (R u98 Z1856 98) 100) 116)
  have u68 := (R u116 (R u100 (R u98 Z1860 98) 100) 116)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u116 (R u113 (R u98 Z2570 98) 113) 116)
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s22487 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4914 u76 76) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u86 Z1126 86) u88 88),Z5727,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2355,Z7037,Z2355,Z2355⟩,Z3355⟩,⟨⟨(R u79 Z328 79),(R Z5045 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1403,(R Z5872 u120 120),Z1403,Z1403⟩,⟨(R u116 Z2682 116),(R Z7272 u104 104),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3651⟩,⟨⟨Z582,(R Z5219 u120 120),Z582,Z582⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6398 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2994,(R Z7634 u99 99),Z2994,Z2994⟩,(R Z4106 u76 76)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5509 u26 26) u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2121,(R Z6753 u68 68),Z2121,Z2121⟩,Z3218,(R Z4750 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4935 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1187,Z5748,Z1187,Z1187⟩,⟨Z2380,(R Z7089 u88 88),Z2380,Z2380⟩,Z3458⟩,⟨⟨Z375,(R Z5071 u78 78),Z375,Z375⟩,⟨Z1452,(R Z6026 u68 68),Z1452,Z1452⟩,⟨Z2753,(R (R Z7363 u99 99) u104 104),Z2753,Z2753⟩,Z3735⟩,⟨⟨Z691,Z5261,Z691,Z691⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z6586 u99 99),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R u127 Z3057 127),Z7676,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R Z4314 u26 26) u90 90)⟩,⟨⟨Z960,(R (R Z5534 u26 26) u90 90),Z960,Z960⟩,⟨Z2168,(R Z6821 u68 68),Z2168,Z2168⟩,(R u63 Z3239 63),(R Z4810 u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4975 u26 26) u76 76) u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1273,Z5831,Z1273,Z1273⟩,⟨(R u44 Z2465 44),Z7122,(R u44 Z2465 44),(R u44 Z2465 44)⟩,Z3522⟩,⟨⟨(R u65 Z446 65),(R Z5116 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1500,(R Z6136 u99 99),Z1500,Z1500⟩,⟨(R Z2855 u120 120),(R Z7497 u88 88),(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3830⟩,⟨⟨(R u79 Z745 79),Z5302,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1977,(R Z6632 u104 104),Z1977,Z1977⟩,⟨Z3124,(R Z7802 u104 104),Z3124,Z3124⟩,Z4470⟩,⟨⟨Z984,(R (R Z5570 u26 26) u90 90),Z984,Z984⟩,⟨(R u44 Z2245 44),Z6889,(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R u127 Z3259 127),Z4853⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5010 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1369,(R Z5851 u120 120),Z1369,Z1369⟩,⟨(R u113 Z2533 113),(R Z7188 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3587⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z5176 u78 78),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6188,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2952 113),(R (R (R Z7532 u88 88) u99 99) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3879⟩,⟨⟨(R u15 Z763 15),Z5457,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z2044 38),Z6711,(R u38 Z2044 38),(R u38 Z2044 38)⟩,Z3196,(R Z4698 u120 120)⟩,⟨⟨(R u86 Z1059 86),Z5604,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2318,(R Z6955 u88 88),Z2318,Z2318⟩,(R u127 Z3294 127),Z4889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4919 u76 76) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1132,Z5731,Z1132,Z1132⟩,⟨(R u38 Z2359 38),(R Z7046 u104 104),(R u38 Z2359 38),(R u38 Z2359 38)⟩,Z3395⟩,⟨⟨(R u79 Z340 79),(R (R Z5054 u76 76) u120 120),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1413,(R Z5964 u68 68),Z1413,Z1413⟩,⟨(R u49 Z2707 49),(R Z7308 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3682⟩,⟨⟨(R u15 Z622 15),(R (R Z5224 u26 26) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1786 u36 36),Z6462,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z3013 u90 90) u114 114),Z7639,(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩,(R (R (R Z4134 u26 26) u78 78) u90 90)⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R (R Z5517 u26 26) u90 90),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R Z2134 u97 97),(R Z6767 u68 68),(R Z2134 u97 97),(R Z2134 u97 97)⟩,Z3222,(R Z4764 u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4958 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1191,Z5817,Z1191,Z1191⟩,⟨(R (R Z2399 u78 78) u102 102),Z7095,(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,Z3467⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R (R Z5099 u78 78) u120 120),(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1468,(R Z6046 u88 88),Z1468,Z1468⟩,⟨(R u86 Z2788 86),(R Z7382 u104 104),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3759⟩,⟨⟨Z695,Z5267,Z695,Z695⟩,⟨(R u38 Z1926 38),(R Z6600 u99 99),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z3068,(R Z7705 u104 104),Z3068,Z3068⟩,(R (R Z4371 u26 26) u90 90)⟩,⟨⟨Z966,(R (R Z5538 u26 26) u90 90),Z966,Z966⟩,⟨(R u98 Z2179 98),(R (R Z6832 u68 68) u104 104),(R u98 Z2179 98),(R u98 Z2179 98)⟩,(R u63 Z3247 63),(R (R Z4815 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4980 u76 76),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1282 u90 90),(R Z5835 u120 120),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z7144 u99 99),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z3539⟩,⟨⟨Z459,(R Z5144 u78 78),Z459,Z459⟩,⟨Z1516,(R Z6144 u104 104),Z1516,Z1516⟩,⟨(R Z2882 u52 52),(R Z7504 u88 88),(R Z2882 u52 52),(R Z2882 u52 52)⟩,Z3847⟩,⟨⟨(R u79 Z749 79),Z5308,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2019,(R Z6648 u104 104),Z2019,Z2019⟩,⟨(R u127 Z3151 127),(R Z7828 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4530⟩,⟨⟨(R u116 Z1000 116),(R (R (R Z5574 u26 26) u90 90) u120 120),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R u44 Z2252 44),Z6900,(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3264,Z4858⟩⟩,⟨⟨⟨Z247,(R Z5032 u76 76),Z247,Z247⟩,⟨Z1381,Z5856,Z1381,Z1381⟩,⟨(R (R u113 (R Z2540 u97 97) 113) u114 114),(R (R Z7206 u88 88) u99 99),(R (R u113 (R Z2540 u97 97) 113) u114 114),(R (R u113 (R Z2540 u97 97) 113) u114 114)⟩,Z3613⟩,⟨⟨(R u15 Z517 15),(R (R Z5180 u78 78) u120 120),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1627,(R Z6238 u88 88),Z1627,Z1627⟩,⟨(R u113 Z2958 113),(R Z7544 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3885⟩,⟨⟨(R u15 Z767 15),Z5462,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2083,(R Z6719 u68 68),Z2083,Z2083⟩,Z3200,(R (R Z4733 u76 76) u78 78)⟩,⟨⟨(R u86 Z1108 86),Z5648,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2339,(R Z6973 u99 99),Z2339,Z2339⟩,(R Z3316 u120 120),Z4893⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4924 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1154,Z5737,Z1154,Z1154⟩,⟨(R u38 Z2363 38),Z7057,(R u38 Z2363 38),(R u38 Z2363 38)⟩,Z3413⟩,⟨⟨(R u79 Z346 79),(R (R (R Z5059 u26 26) u78 78) u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1425,(R (R Z5996 u68 68) u99 99),Z1425,Z1425⟩,⟨(R u113 Z2732 113),(R Z7314 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3697⟩,⟨⟨(R u79 Z658 79),(R (R Z5231 u26 26) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1871,Z6470,Z1871,Z1871⟩,⟨(R u63 Z3024 63),(R Z7660 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4158 u78 78)⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R (R Z5521 u26 26) u90 90),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨(R u44 Z2139 44),(R (R Z6795 u68 68) u88 88),(R u44 Z2139 44),(R u44 Z2139 44)⟩,Z3226,Z4777⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4964 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1201,Z5823,Z1201,Z1201⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7111 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3495⟩,⟨⟨Z406,(R (R (R Z5107 u26 26) u78 78) u90 90),Z406,Z406⟩,⟨Z1479,(R Z6076 u104 104),Z1479,Z1479⟩,⟨(R u63 Z2814 63),Z7412,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3763⟩,⟨⟨(R u15 Z730 15),(R Z5289 u120 120),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u38 Z1933 38),Z6608,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u116 Z3099 116),(R Z7717 u104 104),(R u116 Z3099 116),(R u116 Z3099 116)⟩,(R (R Z4406 u26 26) u90 90)⟩,⟨⟨Z971,(R (R Z5559 u26 26) u90 90),Z971,Z971⟩,⟨(R Z2185 u108 108),(R Z6838 u68 68),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u127 Z3251 127),(R (R Z4821 u26 26) u90 90)⟩⟩,⟨⟨⟨Z194,(R Z4991 u76 76),Z194,Z194⟩,⟨Z1287,Z5839,Z1287,Z1287⟩,⟨(R u49 Z2509 49),(R Z7156 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3553⟩,⟨⟨Z481,(R Z5166 u78 78),Z481,Z481⟩,⟨(R u86 Z1541 86),Z6155,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2912,(R Z7510 u88 88),Z2912,Z2912⟩,Z3861⟩,⟨⟨(R u79 Z754 79),(R (R Z5419 u26 26) u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z2028 u99 99) u104 104),Z6660,(R (R Z2028 u99 99) u104 104),(R (R Z2028 u99 99) u104 104)⟩,(R u127 Z3162 127),Z4630⟩,⟨⟨Z1023,(R (R Z5579 u26 26) u90 90),Z1023,Z1023⟩,⟨(R u44 Z2261 44),(R Z6918 u88 88),(R u44 Z2261 44),(R u44 Z2261 44)⟩,(R u63 Z3269 63),Z4879⟩⟩,⟨⟨⟨(R u86 Z276 86),(R Z5036 u76 76),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1390,(R Z5860 u120 120),Z1390,Z1390⟩,⟨Z2594,(R Z7211 u88 88),Z2594,Z2594⟩,Z3617⟩,⟨⟨(R u79 Z551 79),(R (R Z5187 u78 78) u120 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1644,(R Z6354 u88 88),Z1644,Z1644⟩,⟨Z2977,(R (R Z7551 u88 88) u104 104),Z2977,Z2977⟩,Z4018⟩,⟨⟨(R u79 Z794 79),Z5487,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2107,(R (R Z6734 u68 68) u88 88),Z2107,Z2107⟩,Z3210,(R Z4738 u76 76)⟩,⟨⟨(R u86 Z1112 86),Z5661,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2345,Z6978,Z2345,Z2345⟩,Z3323,(R Z4901 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4930 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1177 u88 88),Z5741,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2367,(R Z7083 u88 88),Z2367,Z2367⟩,Z3451⟩,⟨⟨Z365,(R Z5067 u78 78),Z365,Z365⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z6008 u68 68),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u113 Z2743 113),Z7321,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3706⟩,⟨⟨Z679,Z5236,Z679,Z679⟩,⟨Z1912,Z6518,Z1912,Z1912⟩,⟨(R u127 Z3049 127),(R Z7669 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R Z4198 u26 26) u90 90)⟩,⟨⟨Z948,(R (R Z5528 u26 26) u90 90),Z948,Z948⟩,⟨(R u44 Z2149 44),(R (R Z6802 u68 68) u88 88),(R u44 Z2149 44),(R u44 Z2149 44)⟩,(R u63 Z3234 63),(R (R Z4799 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4971 u26 26) u76 76) u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1208 u22 22),Z5827,(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7117,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3505⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5111 u26 26) u78 78) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1495,Z6104,Z1495,Z1495⟩,⟨(R u127 Z2847 127),(R Z7470 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3823⟩,⟨⟨(R u15 Z741 15),(R Z5295 u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u38 Z1940 38),Z6624,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z3110,(R (R Z7780 u99 99) u104 104),Z3110,Z3110⟩,Z4426⟩,⟨⟨Z976,(R (R Z5565 u26 26) u90 90),Z976,Z976⟩,⟨(R (R Z2237 u99 99) u108 108),(R (R Z6868 u68 68) u104 104),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,(R u127 Z3255 127),(R (R Z4825 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5006 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1356,(R Z5847 u120 120),Z1356,Z1356⟩,⟨(R u49 Z2522 49),(R Z7174 u88 88),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3572⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R Z5172 u78 78),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6167,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2940 113),(R (R Z7515 u88 88) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3873⟩,⟨⟨(R u15 Z759 15),(R (R Z5427 u26 26) u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z2034 38),Z6672,(R u38 Z2034 38),(R u38 Z2034 38)⟩,(R u127 Z3166 127),Z4678⟩,⟨⟨(R u86 Z1052 86),(R (R Z5583 u26 26) u90 90),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2295,(R (R Z6950 u88 88) u99 99),Z2295,Z2295⟩,(R u63 Z3273 63),Z4885⟩⟩,⟨⟨⟨(R u15 Z305 15),(R Z5041 u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1399,Z5864,Z1399,Z1399⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z7231 u104 104),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3642⟩,⟨⟨Z573,(R (R Z5208 u26 26) u90 90),Z573,Z573⟩,⟨Z1655,(R (R Z6376 u88 88) u104 104),Z1655,Z1655⟩,⟨(R Z2989 u26 26),(R Z7566 u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩,(R (R (R Z4066 u26 26) u76 76) u90 90)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5497,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2113,(R Z6747 u68 68),Z2113,Z2113⟩,Z3214,(R Z4745 u76 76)⟩,⟨⟨(R u86 Z1122 86),Z5703,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u38 Z2350 38),(R Z7016 u104 104),(R u38 Z2350 38),(R u38 Z2350 38)⟩,Z3328,(R (R Z4908 u76 76) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4915 u76 76) u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u86 Z1128 86) u88 88),Z5728,(R (R u86 Z1128 86) u88 88),(R (R u86 Z1128 86) u88 88)⟩,⟨(R u38 Z2356 38),(R Z7039 u88 88),(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3357⟩,⟨⟨(R u79 Z331 79),(R Z5049 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1404,(R Z5955 u68 68),Z1404,Z1404⟩,⟨(R u116 (R u100 Z2683 100) 116),(R Z7274 u104 104),(R u116 (R u100 Z2683 100) 116),(R u116 (R u100 Z2683 100) 116)⟩,Z3661⟩,⟨⟨(R u44 Z585 44),Z5221,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6399 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2997,Z7635,Z2997,Z2997⟩,(R (R Z4110 u76 76) u120 120)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5510 u26 26) u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2130 u97 97),(R (R Z6757 u68 68) u104 104),(R Z2130 u97 97),(R Z2130 u97 97)⟩,Z3219,(R (R (R Z4754 u26 26) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4936 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1188,Z5749,Z1188,Z1188⟩,⟨Z2386,(R Z7091 u88 88),Z2386,Z2386⟩,Z3460⟩,⟨⟨Z377,(R Z5072 u78 78),Z377,Z377⟩,⟨Z1454,(R Z6027 u68 68),Z1454,Z1454⟩,⟨Z2764,(R Z7377 u104 104),Z2764,Z2764⟩,Z3739⟩,⟨⟨Z692,Z5264,Z692,Z692⟩,⟨(R (R Z1920 u97 97) u102 102),(R Z6588 u99 99),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u127 Z3061 127),Z7677,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4315 u26 26) u90 90)⟩,⟨⟨Z961,(R (R Z5535 u26 26) u90 90),Z961,Z961⟩,⟨Z2169,(R (R Z6822 u68 68) u104 104),Z2169,Z2169⟩,(R u63 Z3241 63),Z4811⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),(R (R (R (R Z4976 u26 26) u76 76) u90 90) u120 120),(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,⟨Z1274,(R Z5832 u120 120),Z1274,Z1274⟩,⟨Z2478,Z7126,Z2478,Z2478⟩,Z3524⟩,⟨⟨(R u65 Z449 65),(R Z5125 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1503,Z6138,Z1503,Z1503⟩,⟨Z2875,(R Z7499 u88 88),Z2875,Z2875⟩,Z3831⟩,⟨⟨(R u79 Z746 79),Z5303,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1978,(R Z6639 u104 104),Z1978,Z1978⟩,⟨(R u63 Z3127 63),(R Z7819 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4482⟩,⟨⟨Z987,(R (R Z5571 u26 26) u90 90),Z987,Z987⟩,⟨(R u44 Z2246 44),Z6890,(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u127 Z3260 127),Z4855⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5011 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1370,Z5853,Z1370,Z1370⟩,⟨(R u113 Z2534 113),(R Z7202 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3589⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R Z5177 u78 78),(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6207 u104 104),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2953 113),(R (R Z7537 u88 88) u99 99),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3880⟩,⟨⟨(R u15 Z764 15),Z5458,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u38 Z2045 38),(R Z6713 u68 68),(R u38 Z2045 38),(R u38 Z2045 38)⟩,Z3197,(R Z4710 u120 120)⟩,⟨⟨Z1063,(R Z5605 u120 120),Z1063,Z1063⟩,⟨Z2319,(R Z6957 u88 88),Z2319,Z2319⟩,(R u127 Z3296 127),Z4890⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4920 u76 76) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1141,Z5732,Z1141,Z1141⟩,⟨Z2360,Z7052,Z2360,Z2360⟩,Z3397⟩,⟨⟨(R u79 Z341 79),(R (R Z5055 u76 76) u120 120),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1414,(R (R Z5974 u68 68) u88 88),Z1414,Z1414⟩,⟨(R u49 Z2719 49),(R Z7309 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3684⟩,⟨⟨(R u15 Z634 15),(R (R Z5227 u26 26) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1787 u36 36),(R Z6466 u104 104),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z3015 u90 90) u114 114),Z7641,(R (R Z3015 u90 90) u114 114),(R (R Z3015 u90 90) u114 114)⟩,(R Z4138 u78 78)⟩,⟨⟨(R Z887 u22 22),(R (R (R Z5518 u26 26) u90 90) u120 120),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z2135 u97 97),(R (R Z6772 u68 68) u104 104),(R Z2135 u97 97),(R Z2135 u97 97)⟩,Z3223,Z4769⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4960 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1192,Z5818,Z1192,Z1192⟩,⟨(R (R Z2400 u78 78) u102 102),Z7107,(R (R Z2400 u78 78) u102 102),(R (R Z2400 u78 78) u102 102)⟩,Z3488⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),(R (R (R Z5102 u26 26) u78 78) u90 90),(R (R (R Z402 u68 68) u88 88) u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨Z1470,Z6056,Z1470,Z1470⟩,⟨(R (R (R Z2800 u102 102) u114 114) u120 120),(R Z7400 u88 88),(R (R (R Z2800 u102 102) u114 114) u120 120),(R (R (R Z2800 u102 102) u114 114) u120 120)⟩,Z3760⟩,⟨⟨Z696,Z5285,Z696,Z696⟩,⟨(R u38 Z1927 38),(R Z6603 u104 104),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z3071,Z7708,Z3071,Z3071⟩,(R (R Z4374 u26 26) u90 90)⟩,⟨⟨Z967,(R (R (R Z5539 u26 26) u90 90) u120 120),Z967,Z967⟩,⟨(R u98 Z2180 98),(R Z6833 u68 68),(R u98 Z2180 98),(R u98 Z2180 98)⟩,(R u127 Z3248 127),(R (R Z4818 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4987 u76 76),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1283 u90 90),(R Z5836 u120 120),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2503 u108 108),Z7151,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3542⟩,⟨⟨Z460,(R (R Z5145 u78 78) u120 120),Z460,Z460⟩,⟨(R u86 Z1528 86),Z6147,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2883,(R (R Z7505 u88 88) u104 104),Z2883,Z2883⟩,Z3848⟩,⟨⟨(R u79 Z750 79),Z5309,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z6651 u104 104),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u127 Z3152 127),(R Z7829 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4538⟩,⟨⟨(R u116 Z1005 116),(R (R Z5576 u26 26) u90 90),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨(R u44 Z2254 44),(R Z6903 u88 88),(R u44 Z2254 44),(R u44 Z2254 44)⟩,(R u63 Z3266 63),Z4876⟩⟩,⟨⟨⟨Z249,(R (R Z5033 u76 76) u120 120),Z249,Z249⟩,⟨Z1382,(R Z5857 u120 120),Z1382,Z1382⟩,⟨(R u49 Z2546 49),(R Z7207 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3614⟩,⟨⟨(R u15 Z518 15),(R Z5183 u78 78),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1629,Z6246,Z1629,Z1629⟩,⟨Z2961,(R (R Z7546 u88 88) u104 104),Z2961,Z2961⟩,Z3886⟩,⟨⟨(R u15 Z768 15),Z5463,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2084,(R Z6720 u68 68),Z2084,Z2084⟩,Z3201,(R Z4734 u76 76)⟩,⟨⟨(R u86 Z1109 86),(R Z5650 u120 120),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨Z2342,Z6974,Z2342,Z2342⟩,Z3317,Z4894⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4925 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1168,Z5738,Z1168,Z1168⟩,⟨Z2364,Z7067,Z2364,Z2364⟩,Z3417⟩,⟨⟨Z349,(R Z5062 u78 78),Z349,Z349⟩,⟨Z1427,(R Z5998 u68 68),Z1427,Z1427⟩,⟨(R u113 Z2733 113),(R Z7316 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3699⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5232 u26 26) u90 90) u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u38 Z1873 38),Z6472,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u63 Z3025 63),Z7663,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4174 u78 78)⟩,⟨⟨Z917,(R (R Z5524 u26 26) u90 90),Z917,Z917⟩,⟨(R u44 Z2140 44),(R (R Z6798 u68 68) u88 88),(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3227,Z4780⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R (R Z4966 u26 26) u76 76) u90 90),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1202,Z5824,Z1202,Z1202⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7112,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3496⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5108 u26 26) u78 78) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1480,Z6088,Z1480,Z1480⟩,⟨(R u63 Z2815 63),(R Z7427 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3764⟩,⟨⟨(R u15 Z732 15),Z5291,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1934 38),Z6614,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z3101,Z7728,Z3101,Z3101⟩,(R (R (R Z4410 u26 26) u90 90) u120 120)⟩,⟨⟨Z972,(R (R Z5562 u26 26) u90 90),Z972,Z972⟩,⟨Z2189,(R (R Z6863 u68 68) u104 104),Z2189,Z2189⟩,(R u127 Z3252 127),(R (R Z4822 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4999 u76 76) u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1341,(R Z5840 u120 120),Z1341,Z1341⟩,⟨(R u49 Z2511 49),(R Z7157 u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3557⟩,⟨⟨(R Z482 u26 26),(R Z5167 u78 78),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R (R Z1549 u78 78) u90 90),Z6156,(R (R Z1549 u78 78) u90 90),(R (R Z1549 u78 78) u90 90)⟩,⟨(R u49 Z2920 49),(R Z7511 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3864⟩,⟨⟨(R u79 Z755 79),(R (R Z5420 u26 26) u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z2029 u99 99),Z6667,(R Z2029 u99 99),(R Z2029 u99 99)⟩,(R u127 Z3163 127),Z4634⟩,⟨⟨(R Z1045 u22 22),(R (R Z5580 u26 26) u90 90),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u44 (R Z2263 u36 36) 44),(R Z6925 u104 104),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,(R u63 Z3270 63),Z4881⟩⟩,⟨⟨⟨(R u86 Z285 86),(R Z5038 u76 76),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1392,(R Z5861 u120 120),Z1392,Z1392⟩,⟨(R u49 Z2610 49),(R Z7213 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3618⟩,⟨⟨(R u79 Z555 79),(R Z5188 u78 78),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1645,(R Z6370 u88 88),Z1645,Z1645⟩,⟨Z2986,(R Z7555 u88 88),Z2986,Z2986⟩,Z4022⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R Z5491 u120 120),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨Z2108,(R Z6736 u68 68),Z2108,Z2108⟩,Z3211,(R Z4740 u76 76)⟩,⟨⟨(R u86 Z1119 86),Z5681,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2347,Z6980,Z2347,Z2347⟩,Z3324,(R Z4902 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4931 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1179 u88 88),Z5743,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u38 Z2368 38),(R Z7084 u88 88),(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3452⟩,⟨⟨Z366,(R Z5068 u78 78),Z366,Z366⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z6014 u68 68),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u113 Z2744 113),Z7332,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3725⟩,⟨⟨Z688,Z5245,Z688,Z688⟩,⟨Z1913,(R Z6570 u99 99),Z1913,Z1913⟩,⟨(R u127 Z3050 127),(R Z7671 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4210⟩,⟨⟨Z949,(R (R (R Z5529 u26 26) u90 90) u120 120),Z949,Z949⟩,⟨(R u44 Z2152 44),(R (R Z6804 u68 68) u88 88),(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u63 Z3235 63),Z4802⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4972 u26 26) u76 76) u90 90),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1235,Z5828,Z1235,Z1235⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7119 u99 99),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3514⟩,⟨⟨(R u65 Z437 65),(R (R (R (R Z5112 u26 26) u78 78) u90 90) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1496,(R Z6114 u88 88),Z1496,Z1496⟩,⟨(R u127 Z2849 127),(R Z7472 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3826⟩,⟨⟨(R u79 Z742 79),Z5297,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1944 38),Z6626,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u116 Z3112 116),(R (R Z7781 u99 99) u104 104),(R u116 Z3112 116),(R u116 Z3112 116)⟩,Z4438⟩,⟨⟨Z978,(R (R Z5566 u26 26) u90 90),Z978,Z978⟩,⟨(R Z2238 u108 108),(R Z6870 u68 68),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u127 Z3256 127),Z4827⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5007 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1362,Z5848,Z1362,Z1362⟩,⟨(R u49 Z2524 49),Z7176,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3575⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z5173 u78 78),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6168,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2943 113),(R Z7516 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3874⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5428 u26 26) u90 90) u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2038,Z6695,Z2038,Z2038⟩,Z3177,(R Z4682 u120 120)⟩,⟨⟨(R u86 Z1053 86),(R (R (R Z5584 u26 26) u90 90) u120 120),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2300,(R Z6951 u88 88),Z2300,Z2300⟩,(R u63 Z3274 63),(R Z4886 u120 120)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R Z5042 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1400,Z5865,Z1400,Z1400⟩,⟨(R u113 Z2633 113),(R Z7241 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3644⟩,⟨⟨Z579,Z5211,Z579,Z579⟩,⟨(R Z1656 u88 88),(R Z6378 u88 88),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2990 u26 26),(R Z7571 u104 104),(R Z2990 u26 26),(R Z2990 u26 26)⟩,(R (R (R Z4067 u26 26) u76 76) u90 90)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5503 u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2115,(R Z6748 u68 68),Z2115,Z2115⟩,Z3215,(R Z4747 u76 76)⟩,⟨⟨(R (R u86 Z1123 86) u88 88),(R Z5705 u120 120),(R (R u86 Z1123 86) u88 88),(R (R u86 Z1123 86) u88 88)⟩,⟨Z2352,(R Z7018 u104 104),Z2352,Z2352⟩,Z3351,(R (R Z4909 u76 76) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4917 u76 76) u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1129,(R Z5729 u120 120),Z1129,Z1129⟩,⟨(R u38 Z2357 38),Z7041,(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3359⟩,⟨⟨(R u79 Z334 79),(R (R Z5051 u76 76) u120 120),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1411,(R Z5960 u68 68),Z1411,Z1411⟩,⟨(R u116 (R u100 Z2693 100) 116),(R Z7276 u104 104),(R u116 (R u100 Z2693 100) 116),(R u116 (R u100 Z2693 100) 116)⟩,Z3672⟩,⟨⟨Z618,(R (R Z5222 u26 26) u90 90),Z618,Z618⟩,⟨(R u100 (R u98 Z1753 98) 100),(R Z6458 u99 99),(R u100 (R u98 Z1753 98) 100),(R u100 (R u98 Z1753 98) 100)⟩,⟨Z3003,(R Z7636 u104 104),Z3003,Z3003⟩,(R Z4114 u76 76)⟩,⟨⟨Z864,(R (R Z5513 u26 26) u90 90),Z864,Z864⟩,⟨(R Z2131 u97 97),(R Z6760 u68 68),(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z3220,(R Z4757 u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4952 u26 26) u76 76) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1189,(R Z5750 u120 120),Z1189,Z1189⟩,⟨(R (R Z2396 u78 78) u102 102),(R Z7093 u88 88),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,Z3463⟩,⟨⟨Z378,(R (R (R Z5088 u26 26) u78 78) u90 90),Z378,Z378⟩,⟨Z1464,(R Z6028 u68 68),Z1464,Z1464⟩,⟨(R u38 Z2765 38),(R Z7379 u104 104),(R u38 Z2765 38),(R u38 Z2765 38)⟩,Z3756⟩,⟨⟨Z693,(R Z5265 u120 120),Z693,Z693⟩,⟨(R (R Z1922 u97 97) u102 102),(R Z6598 u99 99),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u127 Z3062 127),Z7683,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4362⟩,⟨⟨Z964,(R (R Z5536 u26 26) u90 90),Z964,Z964⟩,⟨(R u98 Z2170 98),(R Z6827 u68 68),(R u98 Z2170 98),(R u98 Z2170 98)⟩,(R u63 Z3242 63),(R (R Z4813 u26 26) u90 90)⟩⟩,⟨⟨⟨Z158,(R (R (R Z4977 u26 26) u76 76) u90 90),Z158,Z158⟩,⟨Z1277,Z5833,Z1277,Z1277⟩,⟨Z2496,Z7127,Z2496,Z2496⟩,Z3525⟩,⟨⟨(R u65 Z452 65),(R Z5131 u78 78),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1504,Z6140,Z1504,Z1504⟩,⟨(R Z2880 u52 52),(R Z7501 u88 88),(R Z2880 u52 52),(R Z2880 u52 52)⟩,Z3832⟩,⟨⟨(R u79 Z747 79),Z5306,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2001,(R Z6640 u104 104),Z2001,Z2001⟩,⟨(R u63 Z3128 63),(R Z7821 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4498⟩,⟨⟨(R Z992 u52 52),(R (R Z5572 u26 26) u90 90),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨(R u44 Z2248 44),(R Z6894 u104 104),(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R u127 Z3261 127),(R Z4856 u120 120)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5030 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1371,(R Z5854 u120 120),Z1371,Z1371⟩,⟨(R u113 Z2536 113),(R Z7203 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3595⟩,⟨⟨Z512,(R Z5178 u78 78),Z512,Z512⟩,⟨Z1606,(R Z6208 u104 104),Z1606,Z1606⟩,⟨(R u113 Z2955 113),(R (R Z7539 u88 88) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3881⟩,⟨⟨(R u15 Z765 15),Z5460,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z2046 38),(R Z6714 u68 68),(R u38 Z2046 38),(R u38 Z2046 38)⟩,Z3198,Z4714⟩,⟨⟨Z1075,Z5606,Z1075,Z1075⟩,⟨Z2326,(R Z6958 u88 88),Z2326,Z2326⟩,(R u127 Z3297 127),(R Z4891 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4922 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1142,(R Z5735 u120 120),Z1142,Z1142⟩,⟨Z2361,(R Z7054 u88 88),Z2361,Z2361⟩,Z3399⟩,⟨⟨(R u79 Z343 79),(R Z5056 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1418 u26 26),(R Z5982 u68 68),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u113 Z2727 113),(R (R Z7311 u88 88) u99 99),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3686⟩,⟨⟨(R u79 Z656 79),(R (R Z5228 u26 26) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1788 u36 36),(R Z6467 u104 104),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z3016 u90 90) u114 114),(R (R Z7653 u99 99) u104 104),(R (R Z3016 u90 90) u114 114),(R (R Z3016 u90 90) u114 114)⟩,(R Z4142 u78 78)⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R Z5519 u26 26) u90 90),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2136,(R Z6775 u68 68),Z2136,Z2136⟩,Z3224,(R (R Z4770 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4962 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1199,(R Z5820 u120 120),Z1199,Z1199⟩,⟨Z2401,(R Z7109 u99 99),Z2401,Z2401⟩,Z3489⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),(R (R (R Z5103 u26 26) u78 78) u90 90),(R (R (R Z404 u68 68) u88 88) u104 104),(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨Z1471,Z6070,Z1471,Z1471⟩,⟨Z2806,(R (R Z7404 u88 88) u104 104),Z2806,Z2806⟩,Z3761⟩,⟨⟨Z697,Z5287,Z697,Z697⟩,⟨(R u38 Z1928 38),(R Z6604 u104 104),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u44 Z3087 44),(R Z7714 u104 104),(R u44 Z3087 44),(R u44 Z3087 44)⟩,(R (R Z4378 u26 26) u90 90)⟩,⟨⟨Z969,(R (R Z5540 u26 26) u90 90),Z969,Z969⟩,⟨Z2181,(R Z6835 u68 68),Z2181,Z2181⟩,(R u127 Z3249 127),(R (R Z4819 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z4988 u76 76) u120 120),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R Z1285 u90 90),Z5837,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2504 u104 104),(R Z7152 u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3545⟩,⟨⟨Z470,(R Z5146 u78 78),Z470,Z470⟩,⟨Z1530,Z6148,Z1530,Z1530⟩,⟨(R Z2884 u52 52),(R Z7506 u88 88),(R Z2884 u52 52),(R Z2884 u52 52)⟩,Z3849⟩,⟨⟨(R u79 Z751 79),(R Z5311 u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z2025 u99 99) u104 104),(R Z6652 u104 104),(R (R Z2025 u99 99) u104 104),(R (R Z2025 u99 99) u104 104)⟩,⟨(R u127 Z3153 127),(R Z7832 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4542 u120 120)⟩,⟨⟨(R u116 Z1011 116),(R (R Z5577 u26 26) u90 90),(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨(R u44 Z2255 44),Z6905,(R u44 Z2255 44),(R u44 Z2255 44)⟩,(R u63 Z3267 63),Z4877⟩⟩,⟨⟨⟨Z258,(R Z5034 u76 76),Z258,Z258⟩,⟨Z1388,Z5858,Z1388,Z1388⟩,⟨(R u49 Z2548 49),(R (R Z7208 u88 88) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3615⟩,⟨⟨(R u15 Z531 15),(R Z5185 u78 78),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1630,(R Z6323 u104 104),Z1630,Z1630⟩,⟨Z2965,(R (R Z7548 u88 88) u104 104),Z2965,Z2965⟩,(R Z3978 u78 78)⟩,⟨⟨(R u79 Z792 79),Z5481,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2104,(R (R Z6724 u68 68) u104 104),Z2104,Z2104⟩,Z3208,(R Z4736 u76 76)⟩,⟨⟨(R u86 Z1110 86),Z5659,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2343,(R Z6975 u104 104),Z2343,Z2343⟩,Z3318,(R Z4898 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4926 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1174,Z5739,Z1174,Z1174⟩,⟨(R u38 Z2365 38),Z7071,(R u38 Z2365 38),(R u38 Z2365 38)⟩,Z3418⟩,⟨⟨Z353,(R Z5065 u78 78),Z353,Z353⟩,⟨Z1429,(R Z6000 u68 68),Z1429,Z1429⟩,⟨(R u113 Z2738 113),(R Z7318 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3703⟩,⟨⟨(R u79 Z660 79),(R (R Z5233 u26 26) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1897,Z6486,Z1897,Z1897⟩,⟨(R u63 Z3037 63),Z7665,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z4178 u78 78) u120 120)⟩,⟨⟨Z940,(R (R Z5525 u26 26) u90 90),Z940,Z940⟩,⟨Z2146,(R (R (R Z6799 u68 68) u88 88) u104 104),Z2146,Z2146⟩,Z3228,(R Z4781 u120 120)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R (R Z4967 u26 26) u76 76) u90 90),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z1203 u22 22),(R Z5825 u120 120),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7114,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3498⟩,⟨⟨(R u1 Z415 1),(R (R (R Z5109 u26 26) u78 78) u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1492,Z6096,Z1492,Z1492⟩,⟨(R u63 Z2826 63),(R Z7437 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3773⟩,⟨⟨(R u15 Z734 15),Z5292,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u38 Z1938 38),Z6616,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u116 Z3106 116),(R (R Z7776 u99 99) u104 104),(R u116 Z3106 116),(R u116 Z3106 116)⟩,(R (R Z4414 u26 26) u90 90)⟩,⟨⟨Z973,(R (R (R Z5563 u26 26) u90 90) u120 120),Z973,Z973⟩,⟨(R u44 Z2191 44),(R (R Z6865 u68 68) u104 104),(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u127 Z3253 127),(R (R (R Z4823 u26 26) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5001 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1343,Z5841,Z1343,Z1343⟩,⟨(R u49 Z2514 49),Z7168,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3559⟩,⟨⟨(R Z483 u26 26),(R Z5168 u78 78),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6163,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2921 49),(R (R Z7513 u88 88) u99 99),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3866⟩,⟨⟨(R u79 Z757 79),(R (R Z5424 u26 26) u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z2032 38),Z6670,(R u38 Z2032 38),(R u38 Z2032 38)⟩,(R u127 Z3164 127),(R Z4638 u120 120)⟩,⟨⟨(R Z1046 u22 22),(R (R (R Z5581 u26 26) u90 90) u120 120),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u44 (R Z2264 u36 36) 44),(R Z6947 u88 88),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,(R u63 Z3271 63),Z4882⟩⟩,⟨⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z5039 u76 76) u120 120),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1393,Z5862,Z1393,Z1393⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z7214 u88 88),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3619⟩,⟨⟨(R u79 Z556 79),(R Z5189 u78 78),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1653 u88 88),(R (R Z6374 u88 88) u104 104),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2987 u26 26),(R Z7562 u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z4034⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5495,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2110,(R Z6737 u68 68),Z2110,Z2110⟩,Z3212,(R Z4743 u76 76)⟩,⟨⟨(R u86 Z1120 86),Z5692,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2348,(R Z6985 u104 104),Z2348,Z2348⟩,Z3325,(R (R Z4904 u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),(R Z4933 u76 76),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z1180 u88 88),Z5745,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2375,(R (R Z7086 u88 88) u99 99),Z2375,Z2375⟩,Z3455⟩,⟨⟨Z369,(R Z5069 u78 78),Z369,Z369⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z6016 u68 68),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u113 Z2745 113),(R Z7336 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3729⟩,⟨⟨Z689,Z5247,Z689,Z689⟩,⟨Z1917,(R Z6572 u99 99),Z1917,Z1917⟩,⟨(R u127 Z3051 127),(R Z7672 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4242 u120 120)⟩,⟨⟨Z950,(R (R Z5530 u26 26) u90 90),Z950,Z950⟩,⟨Z2155,(R (R Z6805 u68 68) u88 88),Z2155,Z2155⟩,(R u63 Z3237 63),Z4807⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4973 u26 26) u76 76) u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1248,(R Z5829 u120 120),Z1248,Z1248⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7120,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3517⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5113 u26 26) u78 78) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1497,Z6122,Z1497,Z1497⟩,⟨(R u127 Z2850 127),(R Z7490 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3828⟩,⟨⟨(R u79 Z743 79),Z5299,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1948 38),Z6627,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u116 Z3115 116),(R Z7799 u104 104),(R u116 Z3115 116),(R u116 Z3115 116)⟩,Z4454⟩,⟨⟨Z981,(R (R Z5568 u26 26) u90 90),Z981,Z981⟩,⟨(R (R Z2240 u99 99) u108 108),Z6884,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,(R u127 Z3257 127),Z4836⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5008 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1364,Z5849,Z1364,Z1364⟩,⟨(R u113 Z2530 113),(R Z7181 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3578⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R Z5174 u78 78),(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6178 u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2946 113),(R Z7518 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3875⟩,⟨⟨(R u15 Z761 15),(R (R Z5429 u26 26) u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2039,Z6696,Z2039,Z2039⟩,Z3194,Z4686⟩,⟨⟨(R u86 Z1057 86),(R (R (R Z5585 u26 26) u90 90) u120 120),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2303,(R (R Z6952 u88 88) u104 104),Z2303,Z2303⟩,(R u127 Z3291 127),Z4887⟩⟩,⟨⟨⟨(R u15 Z309 15),(R Z5043 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1401,(R Z5869 u120 120),Z1401,Z1401⟩,⟨(R u113 Z2635 113),(R (R Z7258 u99 99) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3647⟩,⟨⟨(R u44 Z580 44),Z5215,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R Z1657 u88 88),(R Z6386 u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2991 u26 26),(R Z7612 u104 104),(R Z2991 u26 26),(R Z2991 u26 26)⟩,(R Z4078 u76 76)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5504,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2116,(R (R Z6750 u68 68) u88 88),Z2116,Z2116⟩,Z3216,(R (R Z4748 u76 76) u120 120)⟩,⟨⟨(R (R u86 Z1124 86) u88 88),Z5725,(R (R u86 Z1124 86) u88 88),(R (R u86 Z1124 86) u88 88)⟩,⟨(R u38 Z2353 38),(R Z7020 u104 104),(R u38 Z2353 38),(R u38 Z2353 38)⟩,Z3352,(R (R Z4910 u76 76) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4918 u76 76) u78 78) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1130,Z5730,Z1130,Z1130⟩,⟨Z2358,Z7042,Z2358,Z2358⟩,Z3393⟩,⟨⟨(R u79 Z335 79),(R Z5052 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1412,(R Z5962 u68 68),Z1412,Z1412⟩,⟨(R (R u116 (R Z2695 u114 114) 116) u120 120),(R Z7277 u104 104),(R (R u116 (R Z2695 u114 114) 116) u120 120),(R (R u116 (R Z2695 u114 114) 116) u120 120)⟩,Z3680⟩,⟨⟨(R u15 Z621 15),(R (R Z5223 u26 26) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R (R u98 (R Z1763 u97 97) 98) u102 102) u114 114),(R Z6460 u99 99),(R (R (R u98 (R Z1763 u97 97) 98) u102 102) u114 114),(R (R (R u98 (R Z1763 u97 97) 98) u102 102) u114 114)⟩,⟨(R Z3012 u114 114),Z7637,(R Z3012 u114 114),(R Z3012 u114 114)⟩,(R Z4122 u78 78)⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R (R Z5514 u26 26) u90 90),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R Z2133 u97 97),(R (R Z6765 u68 68) u88 88),(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3221,(R Z4761 u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4955 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1190,(R Z5751 u120 120),Z1190,Z1190⟩,⟨(R (R Z2398 u78 78) u102 102),(R Z7094 u88 88),(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,Z3465⟩,⟨⟨Z379,(R Z5091 u78 78),Z379,Z379⟩,⟨Z1465,Z6031,Z1465,Z1465⟩,⟨(R u38 Z2767 38),(R Z7381 u104 104),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3758⟩,⟨⟨Z694,Z5266,Z694,Z694⟩,⟨(R Z1923 u97 97),(R Z6599 u99 99),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u127 Z3063 127),(R (R Z7698 u99 99) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R Z4369 u26 26) u90 90)⟩,⟨⟨Z965,(R (R Z5537 u26 26) u90 90),Z965,Z965⟩,⟨(R u98 Z2171 98),(R Z6831 u68 68),(R u98 Z2171 98),(R u98 Z2171 98)⟩,(R u63 Z3244 63),(R (R Z4814 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R Z4978 u26 26) u76 76) u90 90),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1280,Z5834,Z1280,Z1280⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R Z7138 u99 99) u104 104),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z3536⟩,⟨⟨Z455,(R Z5141 u78 78),Z455,Z455⟩,⟨Z1510,(R Z6143 u104 104),Z1510,Z1510⟩,⟨(R Z2881 u52 52),(R (R Z7503 u88 88) u99 99),(R Z2881 u52 52),(R Z2881 u52 52)⟩,Z3842⟩,⟨⟨(R u79 Z748 79),(R Z5307 u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2002,(R Z6647 u104 104),Z2002,Z2002⟩,⟨(R u63 Z3140 63),(R Z7822 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4502 u120 120)⟩,⟨⟨Z998,(R (R Z5573 u26 26) u90 90),Z998,Z998⟩,⟨(R u44 Z2249 44),Z6897,(R u44 Z2249 44),(R u44 Z2249 44)⟩,(R u127 Z3263 127),Z4857⟩⟩,⟨⟨⟨Z244,(R Z5031 u76 76),Z244,Z244⟩,⟨Z1375,Z5855,Z1375,Z1375⟩,⟨(R u113 Z2538 113),(R Z7204 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3596⟩,⟨⟨(R u15 Z513 15),(R Z5179 u78 78),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1617,Z6231,Z1617,Z1617⟩,⟨(R u113 Z2956 113),(R Z7542 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3882⟩,⟨⟨(R u15 Z766 15),(R Z5461 u120 120),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2050,(R (R Z6717 u68 68) u88 88),Z2050,Z2050⟩,Z3199,(R Z4722 u120 120)⟩,⟨⟨(R u86 Z1107 86),Z5634,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2338,Z6971,Z2338,Z2338⟩,(R u127 Z3300 127),Z4892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4923 u26 26) u76 76) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1153,Z5736,Z1153,Z1153⟩,⟨(R u38 Z2362 38),Z7056,(R u38 Z2362 38),(R u38 Z2362 38)⟩,Z3412⟩,⟨⟨(R u79 Z344 79),(R Z5058 u78 78),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1420 u26 26),(R Z5984 u68 68),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u113 Z2731 113),(R (R Z7313 u88 88) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3688⟩,⟨⟨(R u79 Z657 79),(R (R Z5229 u26 26) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1789 u36 36),(R Z6468 u104 104),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z3017 u90 90) u114 114),(R Z7658 u99 99),(R (R Z3017 u90 90) u114 114),(R (R Z3017 u90 90) u114 114)⟩,(R Z4146 u78 78)⟩,⟨⟨(R u86 Z902 86),(R (R Z5520 u26 26) u90 90),(R u86 Z902 86),(R u86 Z902 86)⟩,⟨(R u44 Z2137 44),(R (R Z6794 u68 68) u88 88),(R u44 Z2137 44),(R u44 Z2137 44)⟩,Z3225,Z4773⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z4963 u76 76) u120 120),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1200,Z5822,Z1200,Z1200⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7110,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3493⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),(R (R (R Z5104 u26 26) u78 78) u90 90),(R (R (R Z405 u68 68) u88 88) u104 104),(R (R (R Z405 u68 68) u88 88) u104 104)⟩,⟨Z1478,(R Z6075 u104 104),Z1478,Z1478⟩,⟨(R u63 Z2811 63),(R Z7409 u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3762⟩,⟨⟨(R u15 Z726 15),Z5288,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u38 Z1932 38),Z6606,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R Z3093 u52 52),(R Z7716 u104 104),(R Z3093 u52 52),(R Z3093 u52 52)⟩,(R (R Z4395 u26 26) u90 90)⟩,⟨⟨Z970,(R (R Z5541 u26 26) u90 90),Z970,Z970⟩,⟨(R u98 Z2182 98),(R Z6837 u68 68),(R u98 Z2182 98),(R u98 Z2182 98)⟩,(R u127 Z3250 127),(R (R Z4820 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4989 u76 76),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R Z1286 u90 90),Z5838,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z7154 u104 104),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3547⟩,⟨⟨Z472,(R Z5165 u78 78),Z472,Z472⟩,⟨(R u86 Z1535 86),Z6154,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R Z2885 u52 52),(R Z7508 u88 88),(R Z2885 u52 52),(R Z2885 u52 52)⟩,Z3854⟩,⟨⟨(R u79 Z752 79),(R (R Z5418 u26 26) u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z2027 u104 104),Z6658,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3154 127),Z7851,(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4546⟩,⟨⟨(R (R Z1017 u68 68) u88 88),(R (R (R Z5578 u26 26) u90 90) u120 120),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨(R u44 Z2258 44),(R Z6910 u104 104),(R u44 Z2258 44),(R u44 Z2258 44)⟩,(R u63 Z3268 63),Z4878⟩⟩,⟨⟨⟨(R u38 Z262 38),(R Z5035 u76 76),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1389,Z5859,Z1389,Z1389⟩,⟨(R u49 Z2550 49),(R Z7209 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3616⟩,⟨⟨(R u79 Z550 79),(R Z5186 u78 78),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1631,(R Z6350 u88 88),Z1631,Z1631⟩,⟨Z2976,(R (R Z7550 u88 88) u104 104),Z2976,Z2976⟩,(R (R Z3994 u26 26) u90 90)⟩,⟨⟨(R u79 Z793 79),Z5486,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2105,(R Z6731 u68 68),Z2105,Z2105⟩,Z3209,(R (R (R Z4737 u26 26) u76 76) u90 90)⟩,⟨⟨(R u86 Z1111 86),(R Z5660 u120 120),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2344,Z6976,Z2344,Z2344⟩,Z3320,Z4899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4929 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1176 u88 88),(R Z5740 u120 120),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u38 Z2366 38),Z7081,(R u38 Z2366 38),(R u38 Z2366 38)⟩,Z3420⟩,⟨⟨Z359,(R Z5066 u78 78),Z359,Z359⟩,⟨Z1438,(R (R Z6003 u68 68) u104 104),Z1438,Z1438⟩,⟨(R u113 Z2739 113),(R Z7319 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3704⟩,⟨⟨(R Z669 u78 78),(R (R Z5234 u26 26) u90 90),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1911,(R Z6507 u104 104),Z1911,Z1911⟩,⟨(R u127 Z3045 127),(R Z7667 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4194⟩,⟨⟨Z941,(R (R Z5527 u26 26) u90 90),Z941,Z941⟩,⟨(R u44 Z2148 44),(R (R Z6800 u68 68) u88 88),(R u44 Z2148 44),(R u44 Z2148 44)⟩,Z3229,Z4783⟩⟩,⟨⟨⟨Z88,(R (R (R Z4968 u26 26) u76 76) u90 90),Z88,Z88⟩,⟨(R Z1205 u22 22),Z5826,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7116,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3501⟩,⟨⟨(R u1 Z426 1),(R (R (R Z5110 u26 26) u78 78) u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1494,Z6099,Z1494,Z1494⟩,⟨(R u127 Z2846 127),Z7440,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3774⟩,⟨⟨(R u15 Z735 15),Z5294,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u38 Z1939 38),Z6622,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u116 Z3108 116),(R (R Z7778 u99 99) u104 104),(R u116 Z3108 116),(R u116 Z3108 116)⟩,(R (R Z4418 u26 26) u90 90)⟩,⟨⟨Z975,(R (R Z5564 u26 26) u90 90),Z975,Z975⟩,⟨(R (R Z2236 u99 99) u108 108),(R (R Z6867 u68 68) u104 104),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,(R u127 Z3254 127),(R (R Z4824 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5004 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1355,Z5843,Z1355,Z1355⟩,⟨(R u49 Z2515 49),Z7172,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3560⟩,⟨⟨(R Z485 u26 26),(R Z5170 u78 78),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6166,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2932 49),(R Z7514 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3868⟩,⟨⟨Z758,(R (R Z5425 u26 26) u90 90),Z758,Z758⟩,⟨(R u38 Z2033 38),Z6671,(R u38 Z2033 38),(R u38 Z2033 38)⟩,(R u127 Z3165 127),Z4658⟩,⟨⟨(R u86 Z1051 86),(R (R Z5582 u26 26) u90 90),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u44 (R Z2268 u36 36) 44),(R Z6948 u88 88),(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,(R u63 Z3272 63),Z4883⟩⟩,⟨⟨⟨Z300,(R Z5040 u76 76),Z300,Z300⟩,⟨Z1394,(R Z5863 u120 120),Z1394,Z1394⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z7220 u104 104),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3620⟩,⟨⟨(R u79 Z557 79),(R (R Z5190 u78 78) u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1654 u88 88),(R (R Z6375 u88 88) u104 104),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2988 u26 26),(R Z7563 u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩,(R Z4038 u120 120)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5496 u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2112,(R (R Z6741 u68 68) u104 104),Z2112,Z2112⟩,Z3213,(R Z4744 u76 76)⟩,⟨⟨(R u86 Z1121 86),(R Z5695 u120 120),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2349,(R (R Z7002 u99 99) u104 104),Z2349,Z2349⟩,Z3327,(R (R (R (R Z4907 u26 26) u76 76) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4934 u76 76) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1181,(R Z5747 u120 120),Z1181,Z1181⟩,⟨Z2377,(R (R Z7088 u88 88) u104 104),Z2377,Z2377⟩,Z3456⟩,⟨⟨Z372,(R (R Z5070 u78 78) u120 120),Z372,Z372⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z6023 u68 68),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2750,(R Z7346 u104 104),Z2750,Z2750⟩,Z3730⟩,⟨⟨Z690,Z5260,Z690,Z690⟩,⟨(R (R Z1918 u97 97) u102 102),(R (R Z6575 u99 99) u104 104),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R u127 Z3056 127),Z7674,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4313 u26 26) u90 90)⟩,⟨⟨Z951,(R (R Z5531 u26 26) u90 90),Z951,Z951⟩,⟨(R u98 Z2167 98),(R Z6818 u68 68),(R u98 Z2167 98),(R u98 Z2167 98)⟩,(R u63 Z3238 63),Z4809⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4974 u26 26) u76 76) u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1259 u26 26),Z5830,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2454,(R Z7121 u104 104),Z2454,Z2454⟩,Z3521⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5114 u26 26) u78 78) u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1499,Z6124,Z1499,Z1499⟩,⟨(R u127 Z2852 127),(R (R Z7494 u88 88) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3829⟩,⟨⟨(R u79 Z744 79),Z5301,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 (R Z1950 u34 34) 38),(R Z6631 u104 104),(R u38 (R Z1950 u34 34) 38),(R u38 (R Z1950 u34 34) 38)⟩,⟨(R Z3120 u108 108),(R Z7801 u104 104),(R Z3120 u108 108),(R Z3120 u108 108)⟩,(R Z4458 u120 120)⟩,⟨⟨Z982,(R (R (R Z5569 u26 26) u90 90) u120 120),Z982,Z982⟩,⟨(R u44 Z2243 44),(R Z6887 u88 88),(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R u127 Z3258 127),Z4852⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5009 u76 76) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1366,(R Z5850 u120 120),Z1366,Z1366⟩,⟨(R u113 Z2531 113),Z7184,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3585⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5175 u78 78) u120 120),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6186,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2947 113),(R Z7521 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3878⟩,⟨⟨(R u15 Z762 15),(R (R Z5430 u26 26) u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2040,Z6699,Z2040,Z2040⟩,Z3195,Z4694⟩,⟨⟨(R u86 Z1058 86),(R (R Z5586 u26 26) u90 90),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2304,(R Z6953 u88 88),Z2304,Z2304⟩,(R u127 Z3293 127),Z4888⟩⟩,⟨⟨⟨(R u15 Z320 15),(R (R Z5044 u76 76) u120 120),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1402,Z5871,Z1402,Z1402⟩,⟨(R u116 (R u100 Z2681 100) 116),(R Z7265 u104 104),(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩,Z3649⟩,⟨⟨(R u44 Z581 44),Z5218,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6387 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2992,(R Z7614 u104 104),Z2992,Z2992⟩,(R Z4098 u76 76)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5506 u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2119,(R Z6752 u68 68),Z2119,Z2119⟩,Z3217,(R Z4749 u76 76)⟩,⟨⟨(R (R u86 Z1125 86) u88 88),Z5726,(R (R u86 Z1125 86) u88 88),(R (R u86 Z1125 86) u88 88)⟩,⟨Z2354,(R Z7021 u104 104),Z2354,Z2354⟩,Z3353,(R (R Z4913 u76 76) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22487 ok22487)
