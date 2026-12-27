import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s34715 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408225) (lf 57349) (lf 57349)) (node (lf 88859811084653856798556166) (lf 819738702581776408) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410416455883) (lf 927840486801653812) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943823) (lf 93468420816916) (lf 16040943823) (lf 16040943823))) (node (node (lf 13490004101) (lf 878304192119652376) (lf 13490004101) (lf 13490004101)) (node (lf 64325524332597) (lf 9150395794262824747036) (lf 64325524332597) (lf 64325524332597)) (node (lf 925773) (lf 9298140910026889052236) (lf 925773) (lf 925773)) (node (lf 66528306077785) (lf 111063023042616) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 15944596496403) (lf 102265520603182) (lf 15944596496403) (lf 15944596496403)) (node (lf 67624059232299) (lf 1135006070465789992) (lf 67624059232299) (lf 67624059232299)) (node (lf 138003542139091) (lf 122606955724842) (lf 138003542139091) (lf 138003542139091)) (node (lf 1007727) (lf 7231952432688632627242) (lf 1007727) (lf 1007727))) (node (node (lf 12550627475) (lf 1135024766928781398) (lf 12550627475) (lf 12550627475)) (node (lf 11953940561512599404548) (lf 918844280247222316) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7852564549) (lf 7305757404690416893960) (lf 7852564549) (lf 7852564549)) (node (lf 3162411) (lf 1098989367538319434) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597575) (lf 3260781) (lf 1597575) (lf 1597575)) (node (lf 32438747504683) (lf 918817894384107544) (lf 32438747504683) (lf 32438747504683)) (node (lf 5167996997) (lf 9150503894947532996662) (lf 5167996997) (lf 5167996997)) (node (lf 16846315731) (lf 7231952420594004721684) (lf 16846315731) (lf 16846315731))) (node (node (lf 11476787339) (lf 107212853067804) (lf 11476787339) (lf 11476787339)) (node (lf 1098981675520925874) (lf 7896125283639350624284) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16443482323) (lf 1135026961187209306) (lf 16443482323) (lf 16443482323)) (node (lf 9445854497302812360888) (lf 108864805060676) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 99516339626117) (lf 981891933230809140) (lf 99516339626117) (lf 99516339626117)) (node (lf 1126003273486450858) (lf 918844280247222312) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 68725718605901) (lf 122608700719172) (lf 68725718605901) (lf 68725718605901)) (node (lf 8658034801) (lf 7305793459875714990136) (lf 8658034801) (lf 8658034801))) (node (node (lf 85837127537679366701088780) (lf 9150287705672744402968) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 118211393167559) (lf 117655261069356) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577781927) (lf 93467883945996) (lf 16577781927) (lf 16577781927)) (lf 3375413))) (node (node (node (lf 10000375941) (lf 3473785) (lf 10000375941) (lf 10000375941)) (node (lf 11068532865973856059404) (lf 9298275989428408090648) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 59929625468997) (lf 9298276008120105762874) (lf 59929625468997) (lf 59929625468997)) (node (lf 16980549875) (lf 115459861659686) (lf 16980549875) (lf 16980549875))) (node (node (lf 10537246853) (lf 102265520603176) (lf 10537246853) (lf 10537246853)) (node (lf 100617327796375) (lf 1116978477548830748) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106587207) (lf 1004393986301149204) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846315707) (lf 13556711498) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429642887) (lf 1116999922186387510) (lf 14429642887) (lf 14429642887)) (node (lf 12685107381) (lf 117655261069352) (lf 12685107381) (lf 12685107381)) (node (lf 1135028616763637916) (lf 127558314950744) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3260681) (lf 882808886963765308) (lf 3260681) (lf 3260681))) (node (node (lf 990895282651873428) (lf 810731499300421656) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 5973286983) (lf 927851479636181038) (lf 5973286983) (lf 5973286983)) (node (lf 136355080093924) (lf 7231952416195958210572) (lf 136355080093924) (lf 136355080093924)) (lf 3178821))) (node (node (node (lf 13355835527) (lf 3506559) (lf 13355835527) (lf 13355835527)) (node (lf 133603213615283) (lf 819740897712635932) (lf 133603213615283) (lf 133603213615283)) (node (lf 7449731147) (lf 9150566955237920948296) (lf 7449731147) (lf 7449731147)) (node (lf 7986896983) (lf 11409391658) (lf 7986896983) (lf 7986896983))) (node (node (lf 1171593) (lf 102265520603180) (lf 1171593) (lf 1171593)) (node (lf 66524279119913) (lf 100059182383144) (lf 66524279119913) (lf 66524279119913)) (node (lf 8120901719) (lf 14966931530) (lf 8120901719) (lf 8120901719)) (node (lf 114852565098911132447113276) (lf 15570141288) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 101715094462601) (lf 1117002669690388552) (lf 101715094462601) (lf 101715094462601)) (node (lf 2105529) (lf 900818886352863276) (lf 2105529) (lf 2105529)) (node (lf 1925351) (lf 115457848393736) (lf 1925351) (lf 1925351)) (node (lf 3522841) (lf 7748542345840383574084) (lf 3522841) (lf 3522841))) (node (node (lf 1826959) (lf 1116976278525034520) (lf 1826959) (lf 1826959)) (node (lf 128106595147973) (lf 7896044232040197341236) (lf 128106595147973) (lf 128106595147973)) (node (lf 15772246187) (lf 9002893890470824935436) (lf 15772246187) (lf 15772246187)) (lf 3244369)))) (node (node (node (node (lf 548869) (lf 3514795) (lf 548869) (lf 548869)) (node (lf 126455045701766) (lf 837753101091291160) (lf 126455045701766) (lf 126455045701766)) (node (lf 120410282221707) (lf 9298122882434240004148) (lf 120410282221707) (lf 120410282221707)) (node (lf 13577380161132323242088) (lf 107762072190996) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1138699) (lf 918841536568459288) (lf 1138699) (lf 1138699)) (node (lf 93091568025198314593337364) (lf 7379535384781250838556) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 63228026216531) (lf 963883577471844430) (lf 63228026216531) (lf 63228026216531)) (node (lf 66527500640313) (lf 127555697705016) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10182836929063844724740) (lf 117658683621422) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 94905178124558541550600218) (lf 927841584031383592) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138003407855819) (lf 1004413779524010034) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105583) (lf 846770194340085802) (lf 2105583) (lf 2105583))) (node (node (lf 14698373275) (lf 138551552344176) (lf 14698373275) (lf 14698373275)) (node (lf 15369576645) (lf 1117002666804314156) (lf 15369576645) (lf 15369576645)) (node (lf 134155989721284) (lf 882780299661443080) (lf 134155989721284) (lf 134155989721284)) (node (lf 3391789) (lf 127550597431384) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335443) (lf 3408241) (lf 1335443) (lf 1335443)) (node (lf 129205167022219) (lf 927825093638864920) (lf 129205167022219) (lf 129205167022219)) (node (lf 51132458688581) (lf 963870383332311094) (lf 51132458688581) (lf 51132458688581)) (node (lf 2007157) (lf 846758101054357524) (lf 2007157) (lf 2007157))) (node (node (lf 13624500363) (lf 878301993364799516) (lf 13624500363) (lf 13624500363)) (node (lf 1499191) (lf 9298077833243826683932) (lf 1499191) (lf 1499191)) (node (lf 16443400341) (lf 14966390792) (lf 16443400341) (lf 16443400341)) (node (lf 1153058410180968632) (lf 120959433146436) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 6641530511650192507012) (lf 1116991674574110772) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1548349) (lf 1117002666804314152) (lf 1548349) (lf 1548349)) (node (lf 8389369885) (lf 122608834936902) (lf 8389369885) (lf 8389369885)) (node (lf 2105597) (lf 8560172056890246201400) (lf 2105597) (lf 2105597))) (node (node (lf 85837127663781805736230924) (lf 810731499300388888) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 118210990497927) (lf 1117012562409111596) (lf 118210990497927) (lf 118210990497927)) (node (lf 62129454243881) (lf 107761535320076) (lf 62129454243881) (lf 62129454243881)) (lf 3473719))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (node (lf 61026049810447) (lf 819740897712603164) (lf 61026049810447) (lf 61026049810447)) (node (lf 121509793849541) (lf 9150503904843137646664) (lf 121509793849541) (lf 121509793849541)) (node (lf 16980582645) (lf 11140956198) (lf 16980582645) (lf 16980582645))) (node (node (lf 918820095354028164) (lf 113260637044776) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1107986675685277862) (lf 98959536521256) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 12618104419557713788998) (lf 1004418175557320724) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 9298289549712696230074) (lf 134153975529546) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 31337759285257) (lf 918836589504331834) (lf 31337759285257) (lf 31337759285257)) (node (lf 139100906021045) (lf 1117012562409111592) (lf 139100906021045) (lf 139100906021045)) (node (lf 761945) (lf 134155384815724) (lf 761945) (lf 761945)) (node (lf 3195149) (lf 891816086218522684) (lf 3195149) (lf 3195149))) (node (node (lf 270359) (lf 918817891967926296) (lf 270359) (lf 270359)) (node (lf 48933166964745) (lf 1117004865827602478) (lf 48933166964745) (lf 48933166964745)) (node (lf 136355080077512) (lf 828739304498331660) (lf 136355080077512) (lf 136355080077512)) (lf 3293509))) (node (node (node (lf 7305658333200028598407) (lf 734172511369134104) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8929061901273753084066) (lf 963856087935975452) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 43435743043599) (lf 9298276015816687157320) (lf 43435743043599) (lf 43435743043599)) (node (lf 16712130775) (lf 107764085456946) (lf 16712130775) (lf 16712130775))) (node (node (lf 5570207763) (lf 117658683621420) (lf 5570207763) (lf 5570207763)) (node (lf 101717107974297) (lf 7516569640) (lf 101717107974297) (lf 101717107974297)) (node (lf 66526426882073) (lf 15571083368) (lf 66526426882073) (lf 66526426882073)) (node (lf 139105067049149) (lf 6936741474914936373286) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 101165338640532) (lf 963882483530252364) (lf 101165338640532) (lf 101165338640532)) (node (lf 581699) (lf 981883680853491756) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 9127690248) (lf 1990891) (lf 1990891)) (node (lf 3473693) (lf 945863681135755332) (lf 3473693) (lf 3473693))) (node (node (lf 270361) (lf 7527082313574408159256) (lf 270361) (lf 270361)) (node (lf 127556839325892) (lf 7600959377255090946100) (lf 127556839325892) (lf 127556839325892)) (node (lf 68727060930605) (lf 909804096448970764) (lf 68727060930605) (lf 68727060930605)) (lf 3293523)))) (node (node (node (node (lf 1106053) (lf 3309923) (lf 1106053) (lf 1106053)) (node (lf 57728185999399) (lf 7600959361861928157208) (lf 57728185999399) (lf 57728185999399)) (node (lf 129206509461643) (lf 9298276004821570879540) (lf 129206509461643) (lf 129206509461643)) (node (lf 8255332403) (lf 9932832788) (lf 8255332403) (lf 8255332403))) (node (node (lf 5033271307) (lf 981891931351760920) (lf 5033271307) (lf 5033271307)) (node (lf 103915996995733) (lf 7527172387765978988572) (lf 103915996995733) (lf 103915996995733)) (node (lf 12470512453668770955282) (lf 9298140911126400680014) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 136905775554793) (lf 108864268189756) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 99516339626131) (lf 136350381572142) (lf 99516339626131) (lf 99516339626131)) (node (lf 103916399583387) (lf 1116992771199516712) (lf 103916399583387) (lf 103916399583387)) (node (lf 8191345281055680184474) (lf 1004413779926663224) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2023663) (lf 990885383758381098) (lf 2023663) (lf 2023663))) (node (node (lf 33537051025421) (lf 702645107840745496) (lf 33537051025421) (lf 33537051025421)) (node (lf 8412634141899923931268) (lf 981896874993221676) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6912794663) (lf 1044909887320686600) (lf 6912794663) (lf 6912794663)) (lf 3359023))) (node (node (node (lf 1409359877) (lf 3539313) (lf 1409359877) (lf 1409359877)) (node (lf 1053944578863022218) (lf 963853890657894424) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51132458688525) (lf 7527172404258653405242) (lf 51132458688525) (lf 51132458688525)) (node (lf 13724936103172250681444) (lf 81371108933652) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9887797112474035109892) (lf 89620667564060) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 93696104730989123407855638) (lf 9150512887853136592924) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16443285653) (lf 14966423564) (lf 16443285653) (lf 16443285653)) (node (lf 8389615675) (lf 111063962566726) (lf 8389615675) (lf 8389615675))) (node (node (lf 5838921751) (lf 1135014320561684532) (lf 5838921751) (lf 5838921751)) (node (lf 33539064438813) (lf 981896874993221672) (lf 33539064438813) (lf 33539064438813)) (node (lf 14832853149) (lf 1004423676739420234) (lf 14832853149) (lf 14832853149)) (node (lf 3219847) (lf 909828287046959160) (lf 3219847) (lf 3219847))) (node (node (lf 103914386186381) (lf 918817891967893528) (lf 103914386186381) (lf 103914386186381)) (node (lf 7896134315035445444742) (lf 1135043453861691436) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129453998121) (lf 9395961868) (lf 62129453998121) (lf 62129453998121)) (lf 3391803))) (node (node (node (lf 4764917767) (lf 3441021) (lf 4764917767) (lf 4764917767)) (node (lf 11142328850567594819598) (lf 927827290380107804) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 120960038027460) (lf 927851481917931592) (lf 120960038027460) (lf 120960038027460)) (node (lf 16712114357) (lf 103365502009386) (lf 16712114357) (lf 16712114357))) (node (node (lf 5301723143) (lf 10939662376) (lf 5301723143) (lf 5301723143)) (node (lf 1515577) (lf 112155286667304) (lf 1515577) (lf 1515577)) (node (lf 118211661586583) (lf 1099000914557960212) (lf 118211661586583) (lf 118211661586583)) (node (lf 70926889558125) (lf 134154512400466) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 84626873552489231146975240) (lf 1116994973108994106) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 16980091037) (lf 1135043453861691432) (lf 16980091037) (lf 16980091037)) (node (lf 942183) (lf 91268592222216) (lf 942183) (lf 942183)) (node (lf 3195157) (lf 1044938474623008828) (lf 3195157) (lf 3195157))) (node (node (lf 188431) (lf 1116976278525018136) (lf 188431) (lf 188431)) (node (lf 4899512329) (lf 7379517383576880857140) (lf 4899512329) (lf 4899512329)) (node (lf 7315742795) (lf 846753703007846412) (lf 7315742795) (lf 7315742795)) (lf 3227975))) (node (node (node (lf 9740205143286557491204) (lf 107212584615960) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1482805) (lf 1134992876326191132) (lf 1482805) (lf 1482805)) (node (lf 1071978770998050958) (lf 9150512914241415659596) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577781975) (lf 11946098738) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013707411) (lf 10939662380) (lf 12013707411) (lf 12013707411)) (node (lf 136901614297241) (lf 837768490630152232) (lf 136901614297241) (lf 136901614297241)) (node (lf 66526426767385) (lf 1004413778718703654) (lf 66526426767385) (lf 66526426767385)) (node (lf 1153060609606975708) (lf 8560118003799113007142) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 3959660571) (lf 963883583041880142) (lf 3959660571) (lf 3959660571)) (node (lf 1630403) (lf 900819985864507436) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 801715507710803976) (lf 1990819) (lf 1990819)) (node (lf 3440927) (lf 1098986069003436100) (lf 3440927) (lf 3440927))) (node (node (lf 1368227) (lf 810731503327019032) (lf 1368227) (lf 1368227)) (node (lf 127556839325832) (lf 9150485879449511854132) (lf 127556839325832) (lf 127556839325832)) (node (lf 110016382146554406048989228) (lf 945832894810177548) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3490135)))) (node (node (node (node (lf 1597573) (lf 3309929) (lf 1597573) (lf 1597573)) (node (lf 1333122667058085896) (lf 9298059816646293913624) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 8634004080183119200394) (lf 7600959378354602573878) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16443662547) (lf 6936723450620822208532) (lf 16443662547) (lf 16443662547))) (node (node (lf 9597722763) (lf 89620666974236) (lf 9597722763) (lf 9597722763)) (node (lf 134702859493557) (lf 900805694897848348) (lf 134702859493557) (lf 134702859493557)) (node (lf 16309248211) (lf 9150566962934502342742) (lf 16309248211) (lf 16309248211)) (node (lf 141303956283577) (lf 120958896275516) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 99516339658901) (lf 837768497676632116) (lf 99516339658901) (lf 99516339658901)) (node (lf 138001260109995) (lf 927843783054671912) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810525) (lf 1004413780731969604) (lf 1810525) (lf 1810525)) (node (lf 2105473) (lf 846774593728774194) (lf 2105473) (lf 2105473))) (node (node (lf 51129237020685) (lf 7526974227183351070744) (lf 51129237020685) (lf 51129237020685)) (node (lf 98531217821735768226848834) (lf 963883575726948396) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15638257831) (lf 81373255860236) (lf 15638257831) (lf 15638257831)) (lf 3522863))) (node (node (node (lf 4630683653) (lf 3252619) (lf 4630683653) (lf 4630683653)) (node (lf 59926403964941) (lf 9150566928849641881624) (lf 59926403964941) (lf 59926403964941)) (node (lf 5167947789) (lf 9298077849736501100602) (lf 5167947789) (lf 5167947789)) (node (lf 13724936103172250566708) (lf 103365233573926) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 9887797121271134789636) (lf 10939105320) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 135802102669491) (lf 9150548916650155622428) (lf 135802102669491) (lf 135802102669491)) (node (lf 134154513055892) (lf 122604942458892) (lf 134154513055892) (lf 134154513055892)) (node (lf 16980599019) (lf 127556637229126) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429659287) (lf 927841589735833654) (lf 14429659287) (lf 14429659287)) (node (lf 68723570810925) (lf 963883575726948392) (lf 68723570810925) (lf 68723570810925)) (node (lf 16980353229) (lf 1004423677276291154) (lf 16980353229) (lf 16980353229)) (node (lf 3293443) (lf 990893080339775544) (lf 3293443) (lf 3293443))) (node (node (lf 121508719730837) (lf 83570400231448) (lf 121508719730837) (lf 121508719730837)) (node (lf 1646665) (lf 1116991671687872558) (lf 1646665) (lf 1646665)) (node (lf 108807751456828358694338600) (lf 134149814779916) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3522875))) (node (node (node (lf 10134560903) (lf 3359103) (lf 10134560903) (lf 10134560903)) (node (lf 92487031319405306755432466) (lf 1116978477548240924) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 990904631520952460) (lf 963880278936961096) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9298276040563618513076) (lf 115460130095146) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1695887) (lf 138551552344104) (lf 1695887) (lf 1695887)) (node (lf 31339772715033) (lf 7516553256) (lf 31339772715033) (lf 31339772715033)) (node (lf 1108007568553951382) (lf 14966784056) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 114852675792889672658419804) (lf 16375513176) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 84628054252200188107210760) (lf 963880277192015907) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 516151) (lf 117653515911212) (lf 516151) (lf 516151)) (node (lf 1925349) (lf 103363220307976) (lf 1925349) (lf 1925349)) (node (lf 3375385) (lf 1098981670956924988) (lf 3375385) (lf 3375385))) (node (node (lf 1269903) (lf 837753097467314200) (lf 1269903) (lf 1269903)) (node (lf 7047159881) (lf 9150404814656219037748) (lf 7047159881) (lf 7047159881)) (node (lf 16040943819) (lf 882782498684698636) (lf 16040943819) (lf 16040943819)) (lf 3195211))) (node (node (node (lf 9740205152083657170948) (lf 878300893584719896) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 33538661834773) (lf 7379508363183486566428) (lf 33538661834773) (lf 33538661834773)) (node (lf 647241) (lf 9150548943038434689100) (lf 647241) (lf 647241)) (node (lf 2039929) (lf 134152364916786) (lf 2039929) (lf 2039929))) (node (node (lf 12013756563) (lf 136352529055788) (lf 12013756563) (lf 12013756563)) (node (lf 16711622809) (lf 963869282075574312) (lf 16711622809) (lf 16711622809)) (node (lf 67626206978131) (lf 1099000915765919782) (lf 67626206978131) (lf 67626206978131)) (node (lf 1139548161054572732) (lf 909818391442309158) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10537361555) (lf 981902379597906006) (lf 10537361555) (lf 10537361555)) (node (lf 11953940561512800755778) (lf 100063074762796) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7852597349) (lf 828737104132898824) (lf 7852597349) (lf 7852597349)) (node (lf 3375401) (lf 1044943972449714246) (lf 3375401) (lf 3375401))) (node (node (lf 30239724216359) (lf 7379517368183718068248) (lf 30239724216359) (lf 30239724216359)) (node (lf 58829979623499) (lf 8043699249423435006004) (lf 58829979623499) (lf 58829979623499)) (node (lf 1957999) (lf 990868891083964428) (lf 1957999) (lf 1957999)) (lf 3490139))))) (node (node (node (node (node (lf 90117) (lf 3440993) (lf 90117) (lf 90117)) (node (lf 127005875298439) (lf 9150404799263056248856) (lf 127005875298439) (lf 127005875298439)) (node (lf 129206509478091) (lf 9150512901047276126260) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040911055) (lf 97866467393556) (lf 16040911055) (lf 16040911055))) (node (node (lf 110511187370117) (lf 900809545872900120) (lf 110511187370117) (lf 110511187370117)) (node (lf 64325255864341) (lf 7527091322972686172188) (lf 64325255864341) (lf 64325255864341)) (node (lf 925769) (lf 1117004865827897420) (lf 925769) (lf 925769)) (node (lf 66528306077753) (lf 115461069619256) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 15944596496389) (lf 109962102112302) (lf 15944596496389) (lf 15944596496389)) (node (lf 67623924949035) (lf 837769590141796392) (lf 67623924949035) (lf 67623924949035)) (node (lf 121510733439131) (lf 1099000916034355242) (lf 121510733439131) (lf 121510733439131)) (node (lf 14093889000144529899582) (lf 8560118005998136262698) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 14698111123) (lf 1117012567442522202) (lf 14698111123) (lf 14698111123)) (node (lf 13758963909) (lf 927851479636181036) (lf 13758963909) (lf 13758963909)) (node (lf 16443580645) (lf 846751502642413576) (lf 16443580645) (lf 16443580645)) (node (lf 3244331) (lf 1044956066809086040) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1204363) (lf 3342701) (lf 1204363) (lf 1204363)) (node (lf 58827026571307) (lf 9150503878454858579992) (lf 58827026571307) (lf 58827026571307)) (node (lf 6241755211) (lf 927841586313281590) (lf 6241755211) (lf 6241755211)) (node (lf 16846315699) (lf 828743701202665492) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624270987) (lf 810737553593761820) (lf 13624270987) (lf 13624270987)) (node (lf 1098979476296319124) (lf 8043699236229295472668) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14832787605) (lf 1135043453861691504) (lf 14832787605) (lf 14832787605)) (node (lf 1153058410315284664) (lf 111063828348996) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10537312389) (lf 98966986162228) (lf 10537312389) (lf 10537312389)) (node (lf 1126003273486450842) (lf 927851479636181032) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 68725718605853) (lf 1004413780866187334) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056889) (lf 7453367412465659838520) (lf 1056889) (lf 1056889))) (node (node (lf 85837127663781805736280084) (lf 9297861658262689251352) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 127007486189767) (lf 1117010363385823276) (lf 127007486189767) (lf 127007486189767)) (node (lf 15503777959) (lf 97865930522636) (lf 15503777959) (lf 15503777959)) (lf 3424565))) (node (node (node (lf 13221601413) (lf 3506553) (lf 13221601413) (lf 13221601413)) (node (lf 1351139265865949196) (lf 85764860084252) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 51132458639373) (lf 7600977402648716738632) (lf 51132458639373) (lf 51132458639373)) (node (lf 139104664576181) (lf 11140792358) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 13758472325) (lf 109962102112296) (lf 13758472325) (lf 13758472325)) (node (lf 135801968418967) (lf 1134992876326748188) (lf 135801968418967) (lf 135801968418967)) (node (lf 48934106587159) (lf 1004410478975811604) (lf 48934106587159) (lf 48934106587159)) (node (lf 16846250203) (lf 120959835799626) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429905047) (lf 1135007172595253302) (lf 14429905047) (lf 14429905047)) (node (lf 12685107357) (lf 1117010363385823272) (lf 12685107357) (lf 12685107357)) (node (lf 1827035) (lf 14966161496) (lf 1827035) (lf 1827035)) (node (lf 3293449) (lf 8560172059089269456956) (lf 3293449) (lf 3293449))) (node (node (lf 990895282651873420) (lf 819738698689380376) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 7047028807) (lf 963880277192015918) (lf 7047028807) (lf 7047028807)) (node (lf 128108541542600) (lf 7453313345080875483148) (lf 128108541542600) (lf 128108541542600)) (lf 3195205))) (node (node (node (lf 11208417415) (lf 3539327) (lf 11208417415) (lf 11208417415)) (node (lf 102816619585683) (lf 900805692213264412) (lf 102816619585683) (lf 102816619585683)) (node (lf 5302214671) (lf 9298140907827865796680) (lf 5302214671) (lf 5302214671)) (node (lf 7986667575) (lf 134151828045866) (lf 7986667575) (lf 7986667575))) (node (node (lf 1155209) (lf 112161125400620) (lf 1155209) (lf 1155209)) (node (lf 66524279119897) (lf 109955994992680) (lf 66524279119897) (lf 66524279119897)) (node (lf 5973401625) (lf 14966997074) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792886373586534460) (lf 134155988795496) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 101715094446217) (lf 1117002671837872200) (lf 101715094446217) (lf 101715094446217)) (node (lf 17181409464) (lf 918833285130780716) (lf 17181409464) (lf 17181409464)) (node (lf 1990887) (lf 9127526408) (lf 1990887) (lf 1990887)) (node (lf 3375389) (lf 8117477227315245695044) (lf 3375389) (lf 3375389))) (node (node (lf 122056126677134) (lf 6715425574329711493144) (lf 122056126677134) (lf 122056126677134)) (node (lf 110514274869385) (lf 837768494254080052) (lf 110514274869385) (lf 110514274869385)) (node (lf 1126030764498567338) (lf 7453376395475658784780) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3162451)))) (node (node (node (node (lf 90119) (lf 3539297) (lf 90119) (lf 90119)) (node (lf 1035927981061849222) (lf 9150422813661565763608) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129206375243915) (lf 9150566944242804670516) (lf 129206375243915) (lf 129206375243915)) (node (lf 1990771) (lf 108861583835156) (lf 1990771) (lf 1990771))) (node (node (lf 1006739467) (lf 927848735823216664) (lf 1006739467) (lf 1006739467)) (node (lf 103916265447603) (lf 7527109337371195686940) (lf 103916265447603) (lf 103916265447603)) (node (lf 50033618214931) (lf 9150548944137946316878) (lf 50033618214931) (lf 50033618214931)) (node (lf 113643749955258445950943288) (lf 12348915768) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10182836931262867980292) (lf 117660831105070) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 103916399648939) (lf 963870381587218472) (lf 103916399648939) (lf 103916399648939)) (node (lf 120410684874907) (lf 1004418177570586674) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105567) (lf 846770195682263082) (lf 2105567) (lf 2105567))) (node (node (lf 8043618171440365453450) (lf 1135043458626453624) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 13490495621) (lf 1135017065582231596) (lf 13490495621) (lf 13490495621)) (node (lf 7047274567) (lf 891787498916200456) (lf 7047274567) (lf 7047274567)) (node (lf 3457325) (lf 134148204101720) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597587) (lf 3457393) (lf 1597587) (lf 1597587)) (node (lf 102266058326154) (lf 9150512885654113337368) (lf 102266058326154) (lf 102266058326154)) (node (lf 59928551710789) (lf 9150548930943806783542) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727597867123) (lf 909808495837659156) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 7453250302387237781643) (lf 837759151358033948) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339772796967) (lf 7896134290838605381660) (lf 31339772796967) (lf 31339772796967)) (node (lf 16443482309) (lf 1004410478170505224) (lf 16443482309) (lf 16443482309)) (node (lf 2056315) (lf 127556503011396) (lf 2056315) (lf 2056315))) (node (node (lf 1237015) (lf 1116991671687995444) (lf 1237015) (lf 1237015)) (node (lf 33539064504365) (lf 1135017065582231592) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725718491165) (lf 1099000917913403462) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105593) (lf 882806689282687032) (lf 2105593) (lf 2105593))) (node (node (lf 86322065875085) (lf 819738698689347608) (lf 86322065875085) (lf 86322065875085)) (node (lf 127008023109831) (lf 1135026961187029036) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500738601) (lf 108861046964236) (lf 66527500738601) (lf 66527500738601)) (lf 3506487))) (node (node (node (lf 1006706695) (lf 3375485) (lf 1006706695) (lf 1006706695)) (node (lf 61026049777679) (lf 837755296490520604) (lf 61026049777679) (lf 61026049777679)) (node (lf 112713566560397) (lf 9298077857433082495048) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104933028021) (lf 134151559610406) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1171471) (lf 117658683621416) (lf 1171471) (lf 1171471)) (node (lf 1107986675685277846) (lf 100059182366760) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 12617969311018801217558) (lf 122605479329812) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 2072701) (lf 14093582418) (lf 2072701) (lf 2072701))) (node (node (lf 48929945329673) (lf 963872585778118714) (lf 48929945329673) (lf 48929945329673)) (node (lf 139100906021021) (lf 1135026961187029032) (lf 139100906021021) (lf 139100906021021)) (node (lf 1585337443753328672) (lf 76974940848136) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3293453) (lf 909830486070214716) (lf 3293453) (lf 3293453))) (node (node (lf 270351) (lf 927825091356885016) (lf 270351) (lf 270351)) (node (lf 57729259986953) (lf 1117005965339246638) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925227) (lf 9002839847275296391180) (lf 1925227) (lf 1925227)) (lf 3342661))) (node (node (node (lf 1122313) (lf 878287699444989976) (lf 1122313) (lf 1122313)) (node (lf 8929043885775664726162) (lf 981870486713892892) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 131405532717255) (lf 7896134317226884448332) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712130743) (lf 108863597101106) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570453523) (lf 117660831105068) (lf 5570453523) (lf 5570453523)) (node (lf 136901614297269) (lf 136347495284776) (lf 136901614297269) (lf 136901614297269)) (node (lf 8120901705) (lf 1826924) (lf 8120901705) (lf 8120901705)) (node (lf 141304224719069) (lf 6936777503711955402790) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 101165338640520) (lf 112161125695564) (lf 101165338640520) (lf 101165338640520)) (node (lf 614467) (lf 98963563118636) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 134149546344456) (lf 1925315) (lf 1925315)) (node (lf 3490077) (lf 107759388000324) (lf 3490077) (lf 3490077))) (node (node (lf 319523) (lf 7600869289869380583448) (lf 319523) (lf 319523)) (node (lf 110514207752328) (lf 7896107282434980642868) (lf 110514207752328) (lf 110514207752328)) (node (lf 62129722466349) (lf 8117477196528920117260) (lf 62129722466349) (lf 62129722466349)) (lf 3359063)))) (node (node (node (node (lf 1138821) (lf 3178857) (lf 1138821) (lf 1138821)) (node (lf 57727112241161) (lf 7896107267041817853976) (lf 57727112241161) (lf 57727112241161)) (node (lf 129207314768011) (lf 7527109351664846848054) (lf 129207314768011) (lf 129207314768011)) (node (lf 7718199347) (lf 127553281785876) (lf 7718199347) (lf 7718199347))) (node (node (lf 2885804043) (lf 107212585173016) (lf 2885804043) (lf 2885804043)) (node (lf 134702859460787) (lf 7600959364060951412764) (lf 134702859460787) (lf 134702859460787)) (node (lf 14698602707) (lf 1117005965339525198) (lf 14698602707) (lf 14698602707)) (node (lf 136905775554745) (lf 111063291478076) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10537312403) (lf 136352529055790) (lf 10537312403) (lf 10537312403)) (node (lf 138001394393259) (lf 1135007169977434152) (lf 138001394393259) (lf 138001394393259)) (node (lf 9224371956933029675162) (lf 1004418177973239864) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023647) (lf 7231952437086679138354) (lf 2023647) (lf 2023647))) (node (node (lf 18143888187405) (lf 6641530511643681980440) (lf 18143888187405) (lf 18143888187405)) (node (lf 1630279) (lf 112157702848556) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 74774039166984) (lf 16040927463) (lf 16040927463)) (lf 3408175))) (node (node (node (lf 4630585349) (lf 3178869) (lf 4630585349) (lf 4630585349)) (node (lf 1053944578863022218) (lf 9150548914451132366872) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 59928551710733) (lf 900822187572265018) (lf 59928551710733) (lf 59928551710733)) (node (lf 13724936103172250681396) (lf 93469628776486) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 9887797121270128132100) (lf 1116982328255512604) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 93696104730989123407757334) (lf 9298086840443081441308) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134155184259268) (lf 1004400582834143244) (lf 134155184259268) (lf 134155184259268)) (node (lf 8255332443) (lf 115462009143366) (lf 8255332443) (lf 8255332443))) (node (node (lf 10268893331) (lf 837769597188259894) (lf 10268893331) (lf 10268893331)) (node (lf 68723570860077) (lf 112157702848552) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103053766861) (lf 122609103372362) (lf 139103053766861) (lf 139103053766861)) (node (lf 3227907) (lf 945857084065988664) (lf 3227907) (lf 3227907))) (node (node (lf 121506572230797) (lf 927825091356852248) (lf 121506572230797) (lf 121506572230797)) (node (lf 8486430125394151096454) (lf 900818886352863278) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500509225) (lf 120955675049996) (lf 66527500509225) (lf 66527500509225)) (lf 3440955))) (node (node (node (lf 4765048839) (lf 3473789) (lf 4765048839) (lf 4765048839)) (node (lf 1466419) (lf 963856087935942684) (lf 1466419) (lf 1466419)) (node (lf 990904631520952460) (lf 9150512912042392404040) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16980549861) (lf 107763548586026) (lf 16980549861) (lf 16980549861))) (node (node (lf 5301985295) (lf 136350381572136) (lf 5301985295) (lf 5301985295)) (node (lf 31339772813353) (lf 113254932512808) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804116164759) (lf 14966636582) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329366109) (lf 14764703832) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 84628054144109948558278664) (lf 1116999922454822970) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 139100905971869) (lf 98959536537644) (lf 139100905971869) (lf 139100905971869)) (node (lf 942187) (lf 93467615510536) (lf 942187) (lf 942187)) (node (lf 3277077) (lf 103361341489212) (lf 3277077) (lf 3277077))) (node (node (lf 516111) (lf 1134990677302935576) (lf 516111) (lf 516111)) (node (lf 57730333745221) (lf 7527091336166825705524) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315742763) (lf 7305793435686459179020) (lf 7315742763) (lf 7315742763)) (lf 3260743))) (node (node (node (lf 9740205152082650513412) (lf 89620398587928) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 33538930286643) (lf 918820090991198236) (lf 33538930286643) (lf 33538930286643)) (node (lf 1071978770998018190) (lf 9298086866831360507980) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577781943) (lf 120958225186866) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161191059) (lf 7516741676) (lf 14161191059) (lf 14161191059)) (node (lf 12416622745) (lf 900818886352863272) (lf 12416622745) (lf 12416622745)) (node (lf 12691900403601495359512) (lf 1004418176765280294) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1153060609606975676) (lf 9002839861568947552294) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 6107144219) (lf 113260637323342) (lf 6107144219) (lf 6107144219)) (node (lf 1663171) (lf 918834384642424876) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 9002812823478508863496) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473695) (lf 909835983628353606) (lf 3473695) (lf 3473695))) (node (node (lf 1400995) (lf 9150395792063801491480) (lf 1400995) (lf 1400995)) (node (lf 127556839309448) (lf 9298059832039456702516) (lf 127556839309448) (lf 127556839309448)) (node (lf 110016824881924623630434348) (lf 990868890010189836) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3277145)))) (node (node (node (node (lf 1138823) (lf 3178861) (lf 1138823) (lf 1138823)) (node (lf 10920940896786378440712) (lf 7600977376260437671960) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8634058123378647646346) (lf 7896107283534492270646) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16443662515) (lf 747678907909849108) (lf 16443662515) (lf 16443662515))) (node (node (lf 10403029131) (lf 107212853018652) (lf 10403029131) (lf 10403029131)) (node (lf 134702591025301) (lf 9150485866255372320796) (lf 134702591025301) (lf 134702591025301)) (node (lf 14698569875) (lf 1117010363386036310) (lf 14698569875) (lf 14698569875)) (node (lf 136905641238713) (lf 127555966140476) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10537345173) (lf 900827139937992756) (lf 10537345173) (lf 10537345173)) (node (lf 138001260109979) (lf 102262098051112) (lf 138001260109979) (lf 138001260109979)) (node (lf 6241869901) (lf 1004418178778546244) (lf 6241869901) (lf 6241869901)) (node (lf 8658067577) (lf 9002902918560800620594) (lf 8658067577) (lf 8658067577))) (node (node (lf 51131384569877) (lf 7895909108658213191704) (lf 51131384569877) (lf 51131384569877)) (node (lf 98530627489893313900199942) (lf 113257214492716) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911047) (lf 6789068428839538032652) (lf 16040911047) (lf 16040911047)) (lf 3162419))) (node (node (node (lf 9463472261) (lf 3375481) (lf 9463472261) (lf 9463472261)) (node (lf 59927477723149) (lf 9298140881439586730008) (lf 59927477723149) (lf 59927477723149)) (node (lf 7315628109) (lf 9150512904345811009594) (lf 7315628109) (lf 7315628109)) (node (lf 139104933028083) (lf 107763280150566) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10537246859) (lf 10939121704) (lf 10537246859) (lf 10537246859)) (node (lf 101717107859607) (lf 981870488190664732) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269451923604) (lf 122604942622732) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16980599003) (lf 13288439878) (lf 16980599003) (lf 16980599003))) (node (node (lf 12282159251) (lf 963877534855512118) (lf 12282159251) (lf 12282159251)) (node (lf 68723570810909) (lf 113257214492712) (lf 68723570810909) (lf 68723570810909)) (node (lf 14832738461) (lf 122609640243282) (lf 14832738461) (lf 14832738461)) (node (lf 3490055) (lf 1044936275868319800) (lf 3490055) (lf 3490055))) (node (node (lf 121508719730829) (lf 1116976278524985368) (lf 121508719730829) (lf 121508719730829)) (node (lf 4899528773) (lf 963870381587218478) (lf 4899528773) (lf 4899528773)) (node (lf 136904835915977) (lf 747674509863337996) (lf 136904835915977) (lf 136904835915977)) (lf 3309885))) (node (node (node (lf 11208302727) (lf 3383707) (lf 11208302727) (lf 11208302727)) (node (lf 102816619602099) (lf 1134992876326158364) (lf 102816619602099) (lf 102816619602099)) (node (lf 120960037978252) (lf 9150548940839411433544) (lf 120960037978252) (lf 120960037978252)) (node (lf 2023543) (lf 11409227818) (lf 2023543) (lf 2023543))) (node (node (lf 13892706443) (lf 10939121708) (lf 13892706443) (lf 13892706443)) (node (lf 66524279136297) (lf 136347495268392) (lf 66524279136297) (lf 66524279136297)) (node (lf 1108007568553853078) (lf 14966816828) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 114852675792889672658419772) (lf 127558113624156) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 84628054252200188107194376) (lf 963880282359513160) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 516143) (lf 7516569644) (lf 516143) (lf 516143)) (node (lf 1990885) (lf 107761266884616) (lf 1990885) (lf 1990885)) (node (lf 3408153) (lf 7453376426261984362564) (lf 3408153) (lf 3408153))) (node (node (lf 1826971) (lf 918817891967942680) (lf 1826971) (lf 1826971)) (node (lf 5973286921) (lf 9297978767246163886132) (lf 5973286921) (lf 5973286921)) (node (lf 16040943787) (lf 8117450174931155845132) (lf 16040943787) (lf 16040943787)) (lf 3244363))) (node (node (node (lf 10268778631) (lf 819744752580083736) (lf 10268778631) (lf 10268778631)) (node (lf 64325524299827) (lf 7527082315773431414812) (lf 64325524299827) (lf 64325524299827)) (node (lf 7583948873) (lf 9298122895628379537484) (lf 7583948873) (lf 7583948873)) (node (lf 66528440393785) (lf 103366441533496) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14161240211) (lf 138549404860460) (lf 14161240211) (lf 14161240211)) (node (lf 1116994424628740248) (lf 981883680853491752) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 12765696388745191374874) (lf 1004400584847409194) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1153060609204125884) (lf 9003001991155533185062) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 10537361547) (lf 117660831318102) (lf 10537361547) (lf 10537361547)) (node (lf 11953832472922519257092) (lf 1116992771199516716) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7047258181) (lf 8560117987306438590472) (lf 7047258181) (lf 7047258181)) (node (lf 3424553) (lf 945866979670638666) (lf 3424553) (lf 3424553))) (node (node (lf 56628003282983) (lf 7527091320773662916632) (lf 56628003282983) (lf 56628003282983)) (node (lf 58829979639883) (lf 918833287546896436) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584211023) (lf 1044912086612508684) (lf 7584211023) (lf 7584211023)) (lf 3539291))))) (node (node (node (node (node (lf 155653) (lf 3473761) (lf 155653) (lf 155653)) (node (lf 100066766635142) (lf 9297978751853001097240) (lf 100066766635142) (lf 100066766635142)) (node (lf 113813212455051) (lf 963869283820683316) (lf 113813212455051) (lf 113813212455051)) (node (lf 131407344877774) (lf 101165002326036) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 13490135177) (lf 900827138058944536) (lf 13490135177) (lf 13490135177)) (node (lf 64325524299797) (lf 7896026204447548293148) (lf 64325524299797) (lf 64325524299797)) (node (lf 1513271052682756168) (lf 1135019264605814860) (lf 1513271052682756168) (lf 1513271052682756168)) (node (lf 66528305946681) (lf 12348751928) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 29139004497941) (lf 112161125400622) (lf 29139004497941) (lf 29139004497941)) (node (lf 94902964506261946789871642) (lf 900819985864507432) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 138003542139083) (lf 1004410480989077554) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105595) (lf 828755797172748330) (lf 2105595) (lf 2105595))) (node (node (lf 12550627467) (lf 1135026965952036954) (lf 12550627467) (lf 12550627467)) (node (lf 125907840344261) (lf 963880277192015916) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241477) (lf 8560136001704948105224) (lf 15638241477) (lf 15638241477)) (node (lf 3309867) (lf 120953527566424) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335435) (lf 3285391) (lf 1335435) (lf 1335435)) (node (lf 90068884532266470469812234) (lf 9298077831044803428376) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7315497035) (lf 9150512902146787754038) (lf 7315497035) (lf 7315497035)) (node (lf 16309182643) (lf 828743702544842772) (lf 16309182643) (lf 16309182643))) (node (node (lf 11476885643) (lf 878300893853155356) (lf 11476885643) (lf 11476885643)) (node (lf 1098981675319574676) (lf 918820093407363100) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 16443400389) (lf 1826879) (lf 16443400389) (lf 16443400389)) (node (lf 1121531563521933496) (lf 115461874925636) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12147990677) (lf 107214464221236) (lf 12147990677) (lf 12147990677)) (node (lf 1126003273486385306) (lf 963880277192015912) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 8389369933) (lf 1004418178912763974) (lf 8389369933) (lf 8389369933)) (node (lf 1056881) (lf 7748515317645549535288) (lf 1056881) (lf 1056881))) (node (node (lf 85837127663781805736280076) (lf 83565836828696) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 113812943986823) (lf 1135024762163740716) (lf 113812943986823) (lf 113812943986823)) (node (lf 9076870068535266164902) (lf 101164465455116) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359031))) (node (node (node (lf 13221666949) (lf 3539321) (lf 13221666949) (lf 13221666949)) (node (lf 25841409253391) (lf 85764994301980) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928551661581) (lf 7896125307828606435400) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443662517) (lf 120957419880486) (lf 16443662517) (lf 16443662517))) (node (node (lf 13758603405) (lf 109964249595944) (lf 13758603405) (lf 13758603405)) (node (lf 135801968320663) (lf 9298275991627431346204) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426781003847) (lf 1004411578487455764) (lf 65426781003847) (lf 65426781003847)) (node (lf 16846250171) (lf 127556905664586) (lf 16846250171) (lf 16846250171))) (node (node (lf 7896026202252887867526) (lf 1135014320695902262) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16980091067) (lf 1135024762163740712) (lf 16980091067) (lf 16980091067)) (node (lf 1827031) (lf 134155384815704) (lf 1827031) (lf 1827031)) (node (lf 3326217) (lf 882808888305942588) (lf 3326217) (lf 3326217))) (node (node (lf 990895282651824268) (lf 837753097467297816) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 4899528713) (lf 109958679560238) (lf 4899528713) (lf 4899528713)) (node (lf 1117020816129425608) (lf 828739303156154380) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3227973))) (node (node (node (lf 13355901063) (lf 10939293742) (lf 13355901063) (lf 13355901063)) (node (lf 133603213598867) (lf 918820090991181852) (lf 133603213598867) (lf 133603213598867)) (node (lf 7449731143) (lf 1117002666804641864) (lf 7449731143) (lf 7449731143)) (node (lf 16712130803) (lf 101167015591986) (lf 16712130803) (lf 16712130803))) (node (node (lf 9530605704) (lf 113260637044780) (lf 9530605704) (lf 9530605704)) (node (lf 66524279021593) (lf 112155286683688) (lf 66524279021593) (lf 66524279021593)) (node (lf 66526426882121) (lf 1826904) (lf 66526426882121) (lf 66526426882121)) (node (lf 139105067245789) (lf 16375513196) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 828746454143238280) (lf 927853684363739212) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1597507) (lf 927840484519739436) (lf 1597507) (lf 1597507)) (node (lf 1892547) (lf 120955406614536) (lf 1892547) (lf 1892547)) (node (lf 3391773) (lf 8560199085085080240196) (lf 3391773) (lf 3391773))) (node (node (lf 2214830105) (lf 6862999526919656341528) (lf 2214830105) (lf 2214830105)) (node (lf 128106595147913) (lf 9150422829054728552500) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129722662957) (lf 891789699281633292) (lf 62129722662957) (lf 62129722662957)) (lf 3195219)))) (node (node (node (node (lf 155659) (lf 3162467) (lf 155659) (lf 155659)) (node (lf 1035927981061849222) (lf 9297996766251510611992) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129207314800843) (lf 1116991671688364084) (lf 129207314800843) (lf 129207314800843)) (node (lf 7852679251) (lf 111060607123476) (lf 7852679251) (lf 7852679251))) (node (node (lf 1812045835) (lf 963859940656201752) (lf 1812045835) (lf 1812045835)) (node (lf 101716973740181) (lf 7600896313666168111132) (lf 101716973740181) (lf 101716973740181)) (node (lf 63228026183699) (lf 981897975981359182) (lf 63228026183699) (lf 63228026183699)) (node (lf 113643749955258445950812216) (lf 134152767569976) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 86321931657363) (lf 119857706909742) (lf 86321931657363) (lf 86321931657363)) (node (lf 103916399648923) (lf 981884780365135912) (lf 103916399648923) (lf 103916399648923)) (node (lf 138003407790235) (lf 122607492759602) (lf 138003407790235) (lf 138003407790235)) (node (lf 2056439) (lf 7305793452179133595690) (lf 2056439) (lf 2056439))) (node (node (lf 1286173) (lf 702645107438092312) (lf 1286173) (lf 1286173)) (node (lf 15369609413) (lf 927853678659469356) (lf 15369609413) (lf 15369609413)) (node (lf 7047274535) (lf 891787500258377736) (lf 7047274535) (lf 7047274535)) (node (lf 3506477) (lf 1099005860212736104) (lf 3506477) (lf 3506477)))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128655344099490) (lf 9298086838244058185752) (lf 128655344099490) (lf 128655344099490)) (node (lf 42336231399437) (lf 1116992771199991862) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727597867109) (lf 990873288056700948) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1155085) (lf 918823944650850332) (lf 1155085) (lf 1155085)) (node (lf 30239992635415) (lf 8043708243428550230044) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832672917) (lf 1004418174752014344) (lf 14832672917) (lf 14832672917)) (node (lf 8389615731) (lf 13154222148) (lf 8389615731) (lf 8389615731))) (node (node (lf 3691192343) (lf 1116999922052169780) (lf 3691192343) (lf 3691192343)) (node (lf 33539064504349) (lf 927853678659469352) (lf 33539064504349) (lf 33539064504349)) (node (lf 14832853197) (lf 1004418179181199434) (lf 14832853197) (lf 14832853197)) (node (lf 3162371) (lf 8560181064089500958776) (lf 3162371) (lf 3162371))) (node (node (lf 103914386186389) (lf 837753097467265048) (lf 103914386186389) (lf 103914386186389)) (node (lf 118211393151111) (lf 136347495825452) (lf 118211393151111) (lf 118211393151111)) (node (lf 66528037642313) (lf 111060070252556) (lf 66528037642313) (lf 66528037642313)) (lf 3522871))) (node (node (node (lf 2617319431) (lf 3391869) (lf 2617319431) (lf 2617319431)) (node (lf 11142328850567594852390) (lf 900805692213231644) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 121509793849485) (lf 7896134315027861192776) (lf 121509793849485) (lf 121509793849485)) (node (lf 16712114405) (lf 97867943788586) (lf 16712114405) (lf 16712114405))) (node (node (lf 5301723147) (lf 117660831105064) (lf 5301723147) (lf 5301723147)) (node (lf 1107986675685179542) (lf 102258474057768) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 12618104419557713788950) (lf 1004423673115541524) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 68727732084845) (lf 127557442535506) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 48932092846101) (lf 963877535123947578) (lf 48932092846101) (lf 48932092846101)) (node (lf 12685058205) (lf 136347495825448) (lf 12685058205) (lf 12685058205)) (node (lf 876645) (lf 81372987424776) (lf 876645) (lf 876645)) (node (lf 3326221) (lf 9002920938456868274236) (lf 3326221) (lf 3326221))) (node (node (lf 221207) (lf 963853888912719896) (lf 221207) (lf 221207)) (node (lf 5973286981) (lf 1117010363385823278) (lf 5973286981) (lf 5973286981)) (node (lf 7449976939) (lf 7231970430594467725324) (lf 7449976939) (lf 7449976939)) (lf 3162439))) (node (node (node (lf 22541666164741) (lf 89620398538776) (lf 22541666164741) (lf 22541666164741)) (node (lf 8929061900174174208146) (lf 85769423519772) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1071978770998051014) (lf 8043708269816829296716) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577880279) (lf 111062620389426) (lf 16577880279) (lf 16577880279))) (node (node (lf 10134659219) (lf 119857706909740) (lf 10134659219) (lf 10134659219)) (node (lf 12416639129) (lf 138546786975784) (lf 12416639129) (lf 12416639129)) (node (lf 5973286937) (lf 16376389748) (lf 5973286937) (lf 5973286937)) (node (lf 141304224719037) (lf 7231952430489609371686) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 101165338624136) (lf 112163273179212) (lf 101165338624136) (lf 101165338624136)) (node (lf 680003) (lf 1116991671687872556) (lf 680003) (lf 680003)) (node (lf 1925283) (lf 747672312182259720) (lf 1925283) (lf 1925283)) (node (lf 3522845) (lf 990899677409542212) (lf 3522845) (lf 3522845))) (node (node (lf 352291) (lf 7896017195049270280216) (lf 352291) (lf 352291)) (node (lf 1044945627757707400) (lf 8043681235024925491252) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68726792233005) (lf 8560199054298754662412) (lf 68726792233005) (lf 68726792233005)) (lf 3408215)))) (node (node (node (node (lf 1204357) (lf 3211625) (lf 1204357) (lf 1204357)) (node (lf 57728185999369) (lf 900803495874592792) (lf 57728185999369) (lf 57728185999369)) (node (lf 8634058124478226456770) (lf 9150422830154240180278) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16577896691) (lf 9932996628) (lf 16577896691) (lf 16577896691))) (node (node (lf 5033287691) (lf 1116982327987077144) (lf 5033287691) (lf 5033287691)) (node (lf 134702322573461) (lf 7896107269240841109532) (lf 134702322573461) (lf 134702322573461)) (node (lf 16309215443) (lf 1135020364117442638) (lf 16309215443) (lf 16309215443)) (node (lf 136905775456441) (lf 115461338054716) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12147925139) (lf 138549404860462) (lf 12147925139) (lf 12147925139)) (node (lf 138001394393243) (lf 900822184887795752) (lf 138001394393243) (lf 138001394393243)) (node (lf 9224371956933029609626) (lf 122607895412792) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1958111) (lf 828760195219259442) (lf 1958111) (lf 1958111))) (node (node (lf 33537319477261) (lf 6862891440528599253016) (lf 33537319477261) (lf 33537319477261)) (node (lf 47834058006599) (lf 1117004865827602476) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577798375) (lf 1044909887589253128) (lf 16577798375) (lf 16577798375)) (lf 3440943))) (node (node (node (lf 1409392645) (lf 3277173) (lf 1409392645) (lf 1409392645)) (node (lf 33538124898317) (lf 9298122867041077215256) (lf 33538124898317) (lf 33538124898317)) (node (lf 6241755205) (lf 9298059835337991585850) (lf 6241755205) (lf 6241755205)) (node (lf 13724918087124272316468) (lf 97867675353126) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 9887797121271134789642) (lf 1116999920441557020) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 101717107957927) (lf 8043744272225569259548) (lf 101717107957927) (lf 101717107957927)) (node (lf 120960373522580) (lf 1004411577950584844) (lf 120960373522580) (lf 120960373522580)) (node (lf 8255135803) (lf 13288276038) (lf 8255135803) (lf 8255135803))) (node (node (lf 10268893319) (lf 900819991971561526) (lf 10268893319) (lf 10268893319)) (node (lf 68723570860061) (lf 1117004865827602472) (lf 68723570860061) (lf 68723570860061)) (node (lf 121510733389981) (lf 1099000918181838922) (lf 121510733389981) (lf 121510733389981)) (node (lf 3260675) (lf 1044936275599753272) (lf 3260675) (lf 3260675))) (node (node (lf 103914386137229) (lf 963853888912687128) (lf 103914386137229) (lf 103914386137229)) (node (lf 8486466154191170060422) (lf 918833285130780718) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807751488355205487820872) (lf 127552744914956) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3473723))) (node (node (node (lf 79187223900077411688054791) (lf 3506557) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 32439284441139) (lf 981870486713860124) (lf 32439284441139) (lf 32439284441139)) (node (lf 112713499443340) (lf 9298086864632337252424) (lf 112713499443340) (lf 112713499443340)) (node (lf 16980549813) (lf 108863060230186) (lf 16980549813) (lf 16980549813))) (node (node (lf 1171595) (lf 136352529055784) (lf 1171595) (lf 1171595)) (node (lf 31339772813337) (lf 117653515894824) (lf 31339772813337) (lf 31339772813337)) (node (lf 1108007568553951430) (lf 14966669354) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727329366077) (lf 15570108504) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 84628054252200188107210772) (lf 1135009371618508858) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1135011022429913244) (lf 112155286683692) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 106994141370981130044981282) (lf 97865662087176) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293461) (lf 990895279363031100) (lf 3293461) (lf 3293461))) (node (node (lf 10551816850932691550222) (lf 810731499300438040) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 48933166948361) (lf 7896026217641687826484) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449960523) (lf 7453367388276404027404) (lf 7449960523) (lf 7449960523)) (lf 3293511))) (node (node (node (lf 79791760605869319544422404) (lf 107212584632344) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 31339638579221) (lf 927827290380156956) (lf 31339638579221) (lf 31339638579221)) (node (lf 8781650092016033906830) (lf 8043744298613848326220) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577650871) (lf 127555295051826) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013723795) (lf 136347495268387) (lf 12013723795) (lf 12013723795)) (node (lf 16711622837) (lf 918833285130780712) (lf 16711622837) (lf 16711622837)) (node (lf 1794139) (lf 122606687289382) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345000124) (lf 846767995316830246) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6107127827) (lf 1117005970372755534) (lf 6107127827) (lf 6107127827)) (node (lf 1728707) (lf 927841584031383596) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 6936804508817045258248) (lf 1876069) (lf 1876069)) (node (lf 3490079) (lf 945864780647383110) (lf 3490079) (lf 3490079))) (node (node (lf 1466531) (lf 9297969744653746339864) (lf 1466531) (lf 1466531)) (node (lf 1663051) (lf 7600977391653600460852) (lf 1663051) (lf 1663051)) (node (lf 110016824868412175078228012) (lf 1044912086343942156) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3359067)))) (node (node (node (node (lf 1204359) (lf 3195245) (lf 1204359) (lf 1204359)) (node (lf 1333122668064743432) (lf 7896125281440327368728) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 8634058124478159274122) (lf 900819988549009462) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577880275) (lf 6789167512429386874900) (lf 16577880275) (lf 16577880275))) (node (node (lf 11476770955) (lf 89620667007004) (lf 11476770955) (lf 11476770955)) (node (lf 134702859460757) (lf 9298059818845317169180) (lf 134702859460757) (lf 134702859460757)) (node (lf 8929206034056095482002) (lf 9298276023513268551766) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 141303956185273) (lf 12617351228) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10268876933) (lf 918833290969448500) (lf 10268876933) (lf 10268876933)) (node (lf 138001260044443) (lf 1116994970222805032) (lf 138001260044443) (lf 138001260044443)) (node (lf 8389369947) (lf 122608700555332) (lf 8389369947) (lf 8389369947)) (node (lf 8658067569) (lf 9002956961756329164850) (lf 8658067569) (lf 8658067569))) (node (node (lf 51131384569869) (lf 8043483061248158040088) (lf 51131384569869) (lf 51131384569869)) (node (lf 98531217785703672605851654) (lf 1117005965339246636) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911015) (lf 666609716570521612) (lf 16040911015) (lf 16040911015)) (lf 3227955))) (node (node (node (lf 10000343173) (lf 3424633) (lf 10000343173) (lf 10000343173)) (node (lf 1351112876580225036) (lf 1116976278525575192) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 6241755149) (lf 9150548933142830039098) (lf 6241755149) (lf 6241755149)) (node (lf 16712114419) (lf 108862791794726) (lf 16712114419) (lf 16712114419))) (node (node (lf 13758472331) (lf 98966985670696) (lf 13758472331) (lf 13758472331)) (node (lf 135802102669479) (lf 9150566931048665137180) (lf 135802102669479) (lf 135802102669479)) (node (lf 134155184144532) (lf 1099000914021089292) (lf 134155184144532) (lf 134155184144532)) (node (lf 16980598971) (lf 134153707094086) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429642899) (lf 100066497790006) (lf 14429642899) (lf 14429642899)) (node (lf 68723570745373) (lf 1117005965339246632) (lf 68723570745373) (lf 68723570745373)) (node (lf 16980353181) (lf 1099000918718709842) (lf 16980353181) (lf 16980353181)) (node (lf 3178761) (lf 1098979471933669432) (lf 3178761) (lf 3178761))) (node (node (lf 846763051944411276) (lf 1134990677302902808) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 48933166964805) (lf 1116992771199516718) (lf 48933166964805) (lf 48933166964805)) (node (lf 136904835899593) (lf 6789167508031340363788) (lf 136904835899593) (lf 136904835899593)) (lf 3350935))) (node (node (node (lf 13355786375) (lf 3408255) (lf 13355786375) (lf 13355786375)) (node (lf 100617462112403) (lf 85764994334748) (lf 100617462112403) (lf 100617462112403)) (node (lf 1695823) (lf 9298122893429356281928) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 120957688315946) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892706439) (lf 98966985670700) (lf 13892706439) (lf 13892706439)) (node (lf 66524279136281) (lf 138546786959400) (lf 66524279136281) (lf 66524279136281)) (node (lf 9076798001593970114710) (lf 14966882372) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672658288700) (lf 14764834908) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 84122774184073) (lf 963880284506996808) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548473) (lf 819754091852234796) (lf 1548473) (lf 1548473)) (node (lf 1876163) (lf 108860778528776) (lf 1876163) (lf 1876163)) (node (lf 3424537) (lf 891820484265033796) (lf 3424537) (lf 3424537))) (node (node (lf 1237135) (lf 963853888912736280) (lf 1237135) (lf 1237135)) (node (lf 7047028745) (lf 7379535397975390371892) (lf 7047028745) (lf 7047028745)) (node (lf 16846250187) (lf 8560172032700990390284) (lf 16846250187) (lf 16846250187)) (lf 3260747))) (node (node (node (lf 13490004103) (lf 878301993096364056) (lf 13490004103) (lf 13490004103)) (node (lf 64324987412501) (lf 8043591149838238384156) (lf 64324987412501) (lf 64324987412501)) (node (lf 925775) (lf 981896876469731404) (lf 925775) (lf 925775)) (node (lf 66528440295513) (lf 107764488110136) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14161436819) (lf 98966985670702) (lf 14161436819) (lf 14161436819)) (node (lf 1531963) (lf 98963563118632) (lf 1531963) (lf 1531963)) (node (lf 12765696388745191309338) (lf 828755794152849450) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1056891) (lf 1044926380263669798) (lf 1056891) (lf 1056891))) (node (node (lf 12550643867) (lf 1117010366271782998) (lf 12550643867) (lf 12550643867)) (node (lf 97926681079912863791333380) (lf 918836583665713196) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852630117) (lf 828737105475076104) (lf 7852630117) (lf 7852630117)) (node (lf 3457321) (lf 111057922883658) (lf 3457321) (lf 3457321))) (node (node (lf 30239321546759) (lf 7600878297068635340824) (lf 30239321546759) (lf 30239321546759)) (node (lf 99740291179273090748661770) (lf 9150503893848021368884) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584210991) (lf 1098955282677858316) (lf 7584210991) (lf 7584210991)) (lf 3318163))))) (node (node (node (node (node (lf 286725) (lf 3490145) (lf 286725) (lf 286725)) (node (lf 126456052375714) (lf 7527109335172172431384) (lf 126456052375714) (lf 126456052375714)) (node (lf 129207314784459) (lf 9150548929844295155764) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584194665) (lf 103364025614356) (lf 7584194665) (lf 7584194665))) (node (node (lf 900803497552822404) (lf 918823944382414872) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11363716799950966136882) (lf 9150404801462079504412) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1728595) (lf 9298276018015710412876) (lf 1728595) (lf 1728595)) (node (lf 70926621024345) (lf 120958627840056) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 10182728842672787832836) (lf 113260637044782) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 94905178124558541550665754) (lf 918834384642424872) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 121510733373595) (lf 1004411580500721714) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105591) (lf 9002839863767970807850) (lf 2105591) (lf 2105591))) (node (node (lf 14698111115) (lf 138549404860528) (lf 14698111115) (lf 14698111115)) (node (lf 112713432342661) (lf 109958679560236) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547845) (lf 846751503984590856) (lf 16443547845) (lf 16443547845)) (node (lf 3375405) (lf 1098999263142838360) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597579) (lf 3375473) (lf 1597579) (lf 1597579)) (node (lf 90068884532267569981440010) (lf 7896134288639582126104) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5167996941) (lf 9298086854736732602422) (lf 5167996941) (lf 5167996941)) (node (lf 9224480056519836713138) (lf 846758099712180244) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13624369291) (lf 819744752848519196) (lf 13624369291) (lf 13624369291)) (node (lf 1098981675520925844) (lf 9150503880653881835548) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14161584277) (lf 1004384089891045384) (lf 14161584277) (lf 14161584277)) (node (lf 1153058410315186360) (lf 13154058308) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12147925125) (lf 1116991671687872547) (lf 12147925125) (lf 12147925125)) (node (lf 1126002723126591642) (lf 109958679560232) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6241755165) (lf 122608834773062) (lf 6241755165) (lf 6241755165)) (node (lf 17249050873) (lf 882806687940509752) (lf 17249050873) (lf 17249050873))) (node (node (lf 85837127663780156267462668) (lf 83565971046424) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 127008023060679) (lf 119854284357676) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908841) (lf 103363488743436) (lf 1908841) (lf 1908841)) (lf 3424567))) (node (node (node (lf 882786900221427845) (lf 3187075) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 61026049810471) (lf 810733698323644444) (lf 61026049810471) (lf 61026049810471)) (node (lf 59929625468941) (lf 918844282663174216) (lf 59929625468941) (lf 59929625468941)) (node (lf 139104933028069) (lf 127554489745446) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 112710479093893) (lf 112161125400616) (lf 112710479093893) (lf 112710479093893)) (node (lf 828762948696850582) (lf 3087368232) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 47834326425623) (lf 1004413777510744084) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846119099) (lf 13556875338) (lf 16846119099) (lf 16846119099))) (node (node (lf 1253401) (lf 900827140340645946) (lf 1253401) (lf 1253401)) (node (lf 103916399665309) (lf 119854284357672) (lf 103916399665309) (lf 103916399665309)) (node (lf 1827023) (lf 122610311331932) (lf 1827023) (lf 1827023)) (node (lf 3178765) (lf 9002893916859104002108) (lf 3178765) (lf 3178765))) (node (node (lf 270363) (lf 900803493190008856) (lf 270363) (lf 270363)) (node (lf 57730333745223) (lf 112157702848558) (lf 57730333745223) (lf 57730333745223)) (node (lf 136355080093896) (lf 8560117989505461846028) (lf 136355080093896) (lf 136355080093896)) (lf 3260741))) (node (node (node (lf 13356032135) (lf 107214463729699) (lf 13356032135) (lf 13356032135)) (node (lf 6863008549520194945170) (lf 927827290380140572) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 61028197556295) (lf 1135017065582559304) (lf 61028197556295) (lf 61028197556295)) (node (lf 16712130791) (lf 103366038880306) (lf 16712130791) (lf 16712130791))) (node (node (lf 3422724115) (lf 113262784528428) (lf 3422724115) (lf 3422724115)) (node (lf 12416639157) (lf 113254932529192) (lf 12416639157) (lf 12416639157)) (node (lf 48934106505241) (lf 14967079004) (lf 48934106505241) (lf 48934106505241)) (node (lf 139105067245757) (lf 6789167522324991524902) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 84122707067016) (lf 927853686511222860) (lf 84122707067016) (lf 84122707067016)) (node (lf 565315) (lf 963869282075574316) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 127552476479496) (lf 1892515) (lf 1892515)) (node (lf 3440925) (lf 909834884116725828) (lf 3440925) (lf 3440925))) (node (node (lf 270365) (lf 7379508360984463310872) (lf 270365) (lf 270365)) (node (lf 128106595131529) (lf 7527172400960118521908) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727060930637) (lf 7748542315054057996300) (lf 68727060930637) (lf 68727060930637)) (lf 3277139)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260771) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833174537) (lf 7527172385566955733016) (lf 31338833174537) (lf 31338833174537)) (node (lf 120410416439435) (lf 1135006070466281524) (lf 120410416439435) (lf 120410416439435)) (node (lf 7852679219) (lf 115458653700116) (lf 7852679219) (lf 7852679219))) (node (node (lf 2885787659) (lf 963877532842246168) (lf 2885787659) (lf 2885787659)) (node (lf 134702591025331) (lf 9150422815860589019164) (lf 134702591025331) (lf 134702591025331)) (node (lf 12470512451469747699730) (lf 9150566958536455831630) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 113643749955258445145505848) (lf 107764756545596) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10268876947) (lf 10939662382) (lf 10268876947) (lf 10268876947)) (node (lf 138001394393267) (lf 100063074762792) (lf 138001394393267) (lf 138001394393267)) (node (lf 9224371956933029675210) (lf 1099000916571226162) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056431) (lf 1044928579018358826) (lf 2056431) (lf 2056431))) (node (node (lf 15944730714125) (lf 702645107706527768) (lf 15944730714125) (lf 15944730714125)) (node (lf 13758931077) (lf 963882476215304236) (lf 13758931077) (lf 13758931077)) (node (lf 7449927751) (lf 9002956938666584981512) (lf 7449927751) (lf 7449927751)) (lf 3522861))) (node (node (node (lf 872488965) (lf 3506545) (lf 872488965) (lf 872488965)) (node (lf 128654337392778) (lf 8043744270026546003992) (lf 128654337392778) (lf 128654337392778)) (node (lf 59929625469003) (lf 9298276005921082507318) (lf 59929625469003) (lf 59929625469003)) (node (lf 68727597867061) (lf 1044916484390453268) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 42334217805837) (lf 963877533110681628) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424633258023) (lf 927827292662120476) (lf 65424633258023) (lf 65424633258023)) (node (lf 16443482261) (lf 122604674023432) (lf 16443482261) (lf 16443482261)) (node (lf 8389615707) (lf 134153572876356) (lf 8389615707) (lf 8389615707))) (node (node (lf 5838675991) (lf 1135006073083625524) (lf 5838675991) (lf 5838675991)) (node (lf 68723570860085) (lf 963882476215304232) (lf 68723570860085) (lf 68723570860085)) (node (lf 16980353243) (lf 122609103208522) (lf 16980353243) (lf 16980353243)) (node (lf 3187075) (lf 909828285704781880) (lf 3187075) (lf 3187075))) (node (node (lf 121506572230805) (lf 900803493189976088) (lf 121506572230805) (lf 121506572230805)) (node (lf 8486466157489772093634) (lf 138546787516460) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 66528037642281) (lf 115458116829196) (lf 66528037642281) (lf 66528037642281)) (lf 3359035))) (node (node (node (lf 4764803079) (lf 3416479) (lf 4764803079) (lf 4764803079)) (node (lf 11142328850567594852366) (lf 918820090991149084) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 121509793800333) (lf 8043708267617806041160) (lf 121509793800333) (lf 121509793800333)) (node (lf 136905641205941) (lf 101166478721066) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 3154239495) (lf 119857706909736) (lf 3154239495) (lf 3154239495)) (node (lf 1107986125593821334) (lf 109955994976296) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12618104419557713690646) (lf 122605479493652) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 68727732084797) (lf 14093746258) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 48932092846089) (lf 102265521045562) (lf 48932092846089) (lf 48932092846089)) (node (lf 16980091061) (lf 138546787516456) (lf 16980091061) (lf 16980091061)) (node (lf 942181) (lf 666607518889443336) (lf 942181) (lf 942181)) (node (lf 3178773) (lf 990895278289256508) (lf 3178773) (lf 3178773))) (node (node (lf 221199) (lf 83570400264216) (lf 221199) (lf 221199)) (node (lf 7047028805) (lf 136347495825454) (lf 7047028805) (lf 7047028805)) (node (lf 8255283307) (lf 846753701665669132) (lf 8255283307) (lf 8255283307)) (lf 3211591))) (node (node (node (lf 40134926082057) (lf 89620398571544) (lf 40134926082057) (lf 40134926082057)) (node (lf 8929061901273685835922) (lf 1116978477548273692) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 999912930287337614) (lf 927853680941187148) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577880247) (lf 115460666966066) (lf 16577880247) (lf 16577880247))) (node (node (lf 10403094675) (lf 7516553251) (lf 10403094675) (lf 10403094675)) (node (lf 16711622839) (lf 819754091852234792) (lf 16711622839) (lf 16711622839)) (node (lf 8120901657) (lf 1004396186532397094) (lf 8120901657) (lf 8120901657)) (node (lf 139104664395965) (lf 828753596807315494) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1269787) (lf 1117004870861127756) (lf 1269787) (lf 1269787)) (node (lf 1614019) (lf 1135006070465789996) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 7748434226463977652232) (lf 1990851) (lf 1990851)) (node (lf 3359007) (lf 1044942872938086468) (lf 3359007) (lf 3359007))) (node (node (lf 417827) (lf 8043591147639215128600) (lf 417827) (lf 417827)) (node (lf 1044945627757707400) (lf 900818889037381684) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 110016824881924623630630988) (lf 909804097791148044) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3424599)))) (node (node (node (node (lf 1335429) (lf 3260777) (lf 1335429) (lf 1335429)) (node (lf 1333122668064743462) (lf 9150485864056349065240) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 8043708269824413548682) (lf 7527172402059630149686) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16846332147) (lf 134150351650836) (lf 16846332147) (lf 16846332147))) (node (node (lf 5033517067) (lf 1116999920173121560) (lf 5033517067) (lf 5033517067)) (node (lf 103916265447573) (lf 8043681221830785957916) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134419) (lf 9298276019115222040654) (lf 14430134419) (lf 14430134419)) (node (lf 141303956283625) (lf 12617187388) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 86321931657349) (lf 819754099167117364) (lf 86321931657349) (lf 86321931657349)) (node (lf 102816351084699) (lf 918836583665713192) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956382669815962) (lf 1004411581171810364) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153058960071049438) (lf 9002839868166017318962) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 33537050976269) (lf 7379400274593406222360) (lf 33537050976269) (lf 33537050976269)) (node (lf 47834057990151) (lf 1135019264605519916) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638257863) (lf 1098953083654602760) (lf 15638257863) (lf 15638257863)) (lf 3457327))) (node (node (node (lf 4630618117) (lf 3309941) (lf 4630618117) (lf 4630618117)) (node (lf 59927477723179) (lf 981868289167409176) (lf 59927477723179) (lf 59927477723179)) (node (lf 7315497029) (lf 9150503897146556252218) (lf 7315497029) (lf 7315497029)) (node (lf 13724936101522781798452) (lf 101166210285606) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 81000834017453136196747268) (lf 1134996726765027356) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 101717107957911) (lf 963856089681149980) (lf 101717107957911) (lf 101717107957911)) (node (lf 134155184259220) (lf 1004418175020449804) (lf 134155184259220) (lf 134155184259220)) (node (lf 16980599027) (lf 120959567364166) (lf 16980599027) (lf 16980599027))) (node (node (lf 12282175639) (lf 900827140072210486) (lf 12282175639) (lf 12282175639)) (node (lf 33538661785629) (lf 1135019264605519912) (lf 33538661785629) (lf 33538661785629)) (node (lf 139103053766813) (lf 122609640079442) (lf 139103053766813) (lf 139103053766813)) (node (lf 3285391) (lf 101162318233656) (lf 3285391) (lf 3285391))) (node (node (lf 121506572181645) (lf 981868287690604568) (lf 121506572181645) (lf 121506572181645)) (node (lf 8486466157489704943750) (lf 963869282075574318) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108807456308923179341512744) (lf 9396125708) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3506491))) (node (node (node (lf 9597689991) (lf 3539325) (lf 9597689991) (lf 9597689991)) (node (lf 92487031301390908245950482) (lf 85769423487004) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 120960038027404) (lf 8043744296414825070664) (lf 120960038027404) (lf 120960038027404)) (node (lf 16443547829) (lf 111062083518506) (lf 16443547829) (lf 16443547829))) (node (node (lf 1171591) (lf 138549404860456) (lf 1171591) (lf 1171591)) (node (lf 66524279136309) (lf 119852807585832) (lf 66524279136309) (lf 66524279136309)) (node (lf 999917328870719638) (lf 14966734898) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68726792364093) (lf 884824) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 84628054252196339615170568) (lf 1135014320964337722) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 516155) (lf 113254932529196) (lf 516155) (lf 516155)) (node (lf 1892581) (lf 101164197019656) (lf 1892581) (lf 1892581)) (node (lf 3326229) (lf 1044938474891575356) (lf 3326229) (lf 3326229))) (node (node (lf 1269911) (lf 819738698689396760) (lf 1269911) (lf 1269911)) (node (lf 57729259970569) (lf 819754095744565300) (lf 57729259970569) (lf 57729259970569)) (node (lf 7181262891) (lf 7748515293456293724172) (lf 7181262891) (lf 7181262891)) (lf 3162443))) (node (node (node (lf 9740205152083657170950) (lf 810737553325326360) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 64325255864371) (lf 1116978477548290076) (lf 64325255864371) (lf 64325255864371)) (node (lf 647245) (lf 963882477960216652) (lf 647245) (lf 647245)) (node (lf 9150697582724241866934) (lf 11946262578) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161207443) (lf 136350381572140) (lf 14161207443) (lf 14161207443)) (node (lf 136901614280857) (lf 927840484519739432) (lf 136901614280857) (lf 136901614280857)) (node (lf 51133398278219) (lf 122606687453222) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153060609606779068) (lf 846767996659007526) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 6107389979) (lf 1135020368882270286) (lf 6107389979) (lf 6107389979)) (node (lf 1613893) (lf 963870381587218476) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 7231952413996934955016) (lf 7315726437) (lf 7315726437)) (node (lf 3309863) (lf 1044943972181147718) (lf 3309863) (lf 3309863))) (node (node (lf 1368103) (lf 6863008534118911098904) (lf 1368103) (lf 1368103)) (node (lf 50033081294923) (lf 7896125296833490157620) (lf 50033081294923) (lf 50033081294923)) (node (lf 110016824881924623227781164) (lf 76973062422540) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3391835)))) (node (node (node (node (lf 1335431) (lf 3244397) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 8043699234030272217112) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 9150485880549023481910) (lf 1679437) (lf 1679437)) (node (lf 16577880243) (lf 6789203541226405904404) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624254603) (lf 89620667023388) (lf 13624254603) (lf 13624254603)) (node (lf 846777897163571348) (lf 7600977378459460927516) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14832787653) (lf 1117012562409291866) (lf 14832787653) (lf 14832787653)) (node (lf 1153058410315284712) (lf 134153036005436) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12147957909) (lf 963877534721294388) (lf 12147957909) (lf 12147957909)) (node (lf 846779546229620890) (lf 1135009369000722472) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6241869853) (lf 1004423676336767044) (lf 6241869853) (lf 6241869853)) (node (lf 1056893) (lf 846777892263657528) (lf 1056893) (lf 1056893))) (node (node (lf 85835946946058649289785356) (lf 702645112269930520) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 98531217821732469624815622) (lf 1135020364117164076) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781959) (lf 91268860657676) (lf 16577781959) (lf 16577781959)) (lf 3309875))) (node (node (node (lf 13221568645) (lf 3449251) (lf 13221568645) (lf 13221568645)) (node (lf 1351139265865949226) (lf 1134990677303492632) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 7315496973) (lf 1116994970223247418) (lf 7315496973) (lf 7315496973)) (node (lf 136905641320629) (lf 111061815083046) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 112710479093899) (lf 100066497314856) (lf 112710479093899) (lf 112710479093899)) (node (lf 135802102669463) (lf 9298140883638609985564) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761367) (lf 14966489108) (lf 1761367) (lf 1761367)) (node (lf 16846315739) (lf 115462277578826) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282159239) (lf 1116992774085738550) (lf 12282159239) (lf 12282159239)) (node (lf 11658617006051033448476) (lf 1135020364117164072) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 139103053652125) (lf 122610311200856) (lf 139103053652125) (lf 139103053652125)) (node (lf 3211529) (lf 7453367414664683094076) (lf 3211529) (lf 3211529))) (node (node (lf 990878240020267148) (lf 83565971079192) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 57729259987013) (lf 918836583665713198) (lf 57729259987013) (lf 57729259987013)) (node (lf 1117020816129425608) (lf 6936804511016068513804) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3547567))) (node (node (node (lf 11208351879) (lf 3441023) (lf 11208351879) (lf 11208351879)) (node (lf 102816485367955) (lf 810733698323677212) (lf 102816485367955) (lf 102816485367955)) (node (lf 5302214727) (lf 981894677446475848) (lf 5302214727) (lf 5302214727)) (node (lf 8121147447) (lf 127554758180906) (lf 8121147447) (lf 8121147447))) (node (node (lf 1171597) (lf 100066497314860) (lf 1171597) (lf 1171597)) (node (lf 31339638497305) (lf 98959536537640) (lf 31339638497305) (lf 31339638497305)) (node (lf 5973401673) (lf 14966898758) (lf 5973401673) (lf 5973401673)) (node (lf 114852675792889672121417788) (lf 134155183489116) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 101715094462613) (lf 981894683016511560) (lf 101715094462613) (lf 101715094462613)) (node (lf 2105533) (lf 837768490630152236) (lf 2105533) (lf 2105533)) (node (lf 1876131) (lf 111059801817096) (lf 1876131) (lf 1876131)) (node (lf 3490073) (lf 891820485607211076) (lf 3490073) (lf 3490073))) (node (node (lf 1826967) (lf 83570400280600) (lf 1826967) (lf 1826967)) (node (lf 57730333745161) (lf 7527109350565335220276) (lf 57730333745161) (lf 57730333745161)) (node (lf 16846250155) (lf 882782500026875916) (lf 16846250155) (lf 16846250155)) (lf 3211601))) (node (node (node (lf 10268778629) (lf 837759151089598488) (lf 10268778629) (lf 10268778629)) (node (lf 33538930286613) (lf 810733702350274588) (lf 33538930286613) (lf 33538930286613)) (node (lf 630857) (lf 9150566957436944203852) (lf 630857) (lf 630857)) (node (lf 66528440295481) (lf 108863999754296) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1220629) (lf 100066497314862) (lf 1220629) (lf 1220629)) (node (lf 33539064487979) (lf 1116991671687872552) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733439179) (lf 1004418177033715754) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007735) (lf 6936804527508742930474) (lf 1007735) (lf 1007735))) (node (node (lf 14698127515) (lf 1117010368419266646) (lf 14698127515) (lf 14698127515)) (node (lf 11953940559313576148996) (lf 102262098051116) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315693637) (lf 7231970428395444469768) (lf 7315693637) (lf 7315693637)) (node (lf 3522857) (lf 990902975944425546) (lf 3522857) (lf 3522857))) (node (node (lf 56628540153895) (lf 7896026202248525037592) (lf 56628540153895) (lf 56628540153895)) (node (lf 99740291233316286277107722) (lf 9298077846437966217268) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7449731119) (lf 91269397528596) (lf 7449731119) (lf 7449731119)) (lf 3375457))))))
set_option maxRecDepth 524288 in
private def p34715 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe461b783908a1f150c287441d86e6107220bc373082d10561b984149f4707d47d1446f8a8e11ba236c54708d911ce2a38472840f07c4103420d83e208327d0c0a11f413e960f98fa484cf07d4133426b83ea09aa24ec375093908160f88204876b0dc41da44dd8a8a137226dc54509b513662a284d884df07d4137426983ea09a2136c1f504d908ce0f98232876f0dc41db43b386e20eca1d7c371075d0ec61b883b088330dcc20c441b86e6106a26ac54509a9135e2a284d68a2f150c28b45138a86144a288c5430a2114562a185149f330dcc7cc50a586e24292850c2f1214108c60f982309fb715147ed500183ea4002866c5830cb1432e71b805b1d0a33644f9892906aa081484bc081125a24a486184e3180e125c0a1802d030a425a864c9292182081483c84ad214d431e0aa90c590061d7641f875ca17b151485e8ce4a1873f6c85e50b3895e12b48598e4aa1833a1c2a48e84a17f046c0b342098b460822859d0b31c7542f62718c06a17703a484550b98b06170485bc5630cb11e6e3cd8847106618d23bdc83f0ef51fc640487f08f4f20fc3d350b580be078a859c033216318d41bf87c9106d42be073908aa15b028411750ab8eaa20da854c05f2041429e02d806707dd429603385a3076d1ade0fa86bd0d6e09ba1bfc36706fd428e2b2802120414286335909f826e0b2a84ec47d1739426e0b881a2a133061c84bc0d503c51db63df876c9deb068c11d81a09c371af41904dbb9c363bd40cb8dbaa12b04dc1635093900620f641f883ca12316642e0508f9342282c19889d0a11b1c1c38686f0a1170d9c01c810920aa0dfa844c37506de12e2843c5450ce20e9c26d508586e617842b9508383ae0592840c7090ded082e02d820aa0ff16842ce871684af07bc12b507d8d7a0c8a40cc72906c51d0e40c87fd0e8541ee1668137027e021a83cc1f10b32081a83bc34f06c541d635e8324a0e705f40e142318bc202a411850718e3618bc36e5069a0d237aa837c57b0b7141b626084f29bd707b404782248e5f08e43974dd59baa37ac6ed842b1bf137ae6ea8deb0852377a835c3d70af60dfa6f5c42f1bab37bc6f584411ba93fd62e981ed011e3fd411290699f7e1d1a833c70d0e0a1a9a832c71d0db9418e09c84d8a0c310c42168f6ca0bf00dc1c0505d83ae059a82dc1ed012e08921c0c57f07011cbe222857f0ba60d9c0f6808f006e1cba3e4c7fd0f9141660eb816a8eab1ff43aa505785ca18d282ac7cb0eaf1ef43ab50538ac2158c3644fab8b463eaa828c51f136d413e39486f6a09b14744db504b909a213c414504986ce10dc2bf837c9feb023c7fa5047a04a1c9c38b504586e2151c2a283b6a0871a5434e8716a083211c3cd503f81b2039281ece7d041e38ea81dcead0afa3aba81cc0fd09390ac61ac82b0a06f00cc1be8071206b1aa43e1503380660df2104c1f100ce0822818c09f082d40be0bf817b082d40b62a28fb3005a05e40f1479190b61e42815c8010ecb213c3b25029827205aa813c4ef1f99074632f81d0a04b1ae435b8572a0471764302502183e2082280fc09f08313eae0f88faaa03b160c32485c0a037160c34d85c0a0331aec29b86f6a02f05cc27e50158bfa07e41285013813e106a808c6bf0932144a403c809100d07461ac81f90bfa09440e882b2a01f01047e2802ca01b04dc176816aa0171ad40bb8306a013150c3638716a00f01141c850058b761a7a801c6490de9400631280fd04d53ffe27b842318e93ff613e80e702151cfe2c88053073d1aa6424873e8d4b1aa438386a49ff706ec0644ff98fd6216c3ac4ff78da6111c2fa4ff5805e10fc0594ff38f9a1f021bcc36706f13fc62aa881b108e20327f7c5d10be13fb61b383809fd7174c11c85f09fd30df42fa8fe78f8a207e41c881e9fc71b5431b47819fc61e0239bc737106a18da397c2250f021cbc3e083809fcb19d40a182ca8faf1f5c7f1c8470f813f860ae81e29fbf160401c83809fbb03a40854fdb8cea050c26c4fd983ce07542a5876f10b61ffa3a9c8250ea53f5e3eb88470e8d3f5634886970e2d3f4e02183909fa304bc32e81590d1e3f3e3af880910853f361ac812d0cbe0acc7e5c68f0f4a216c41d45f78d76144a2f9c1f31aa5002621280088a9b17dc2a685f29f873f140f1815f0251001e00380051f853f2604e822e9f8f04a47e2c0ef01da078a37dc2371cb91be637c87050df53ede032802c9f3f07d414a8f9e801300240018fb69f87183c12b44718a8e11c23bbc7770fab1ff43ea4fc1908e1f5a3e6c72f0f993efe42387809f7b1f3c3ec4fbb8272078a3f3c7370fcd3ee60048001102b162c1ce47318e6220523e7c7310f9d3ede2e883fc9f6b382473e82971d1d1e763ce878390721e0a7d9c13d028200b27d8c13f027600b27d7c135026600b27d6c6bb02fe144a7d5c06704153ea62a1840108e1074e0e981cf0d620c2436f8fa78f5e216c4254fa5814208ca7d1c28d01e209aa7d0c1f104553e7e078861b04d53e760eb81c29f37288c2718c789f3305ec0bf841a9f2f3e5c79884451e453e5e219842d1e553e560f880210aca08327c9c1d903853e461ec8f4284e709cc7c98f951d3d09ce7c8828104e639e27cac2771ccd3e4e73d8f919d1a09ec732437b86ce0dea7c7cf8f1f2200bc6cc4f919a9a3e3e01880351a95) (ReplayFast.packedGroup 6 0x12c437c50f7845e08ac2f090f6a2531ae41195127838a1be4258845aa24b1fdc40051238a72116a890c07f005a05e408681bca05b0304816510982e2442288fc17902f600b2884c335221144760bf81c2a23705e408981c0a2331c1c38686f6a22f1d344114be597ca1af437b51158cda1c5a889c6c10646444630f8716a21f17fc127510d806e02da605c0830a32147c37b86bb1815442e0b891098d620c227ddc5451f75441e08b810d005944161108308a2070e0c1f95101823605b287fc0c7024606fa87ecfb1059943ee3638516a1f3198c09884ce84cb1b040c08265064d43de0c48514a1eb1b7c879c76d10ad43c60bb86b5061143be1c183ea89fb05dc27e50ed8a76425a875c38308a943a60ee8166a1cf04dc16650e58b324382871c40108a1438602d9020a1bf166481050dd825e056286dc5a3076943660ec80e4a1af05cc29186af09f943563de8854a197021481f50c9823606fa861c4050155073e41387910f5e073c12741d38d621b7c0e9884b0f22093a85ec1890d8e1452859c3a108dd249e1d084730e22136a041c08306a2249a84bc38308b53eb62a284931f592ee681581a4924f249c5dc4c078a722ff25dccbf1180e2a045dc85270a3e302c5fe838308a21004601847d18192ee6603808317b22db41a28be51772088484b80bd0456397284bc457046239727fec09f0191301e041853917b32ff42408c0c93e71cb43e041cf839e0c22041c083124f120c60642518bfe094239ac59904151ab63f387c68b53209439a42238d5e13ea041c35d04462fc4608892d1252020c1ae85a9044730441ae8a8104462fc449389f30e3e14a45b683290d5a02146069029177217a42fe8c0706b61b7c330883510212bfe0ee816a924f30441ae82230d5a2fc41948355124e2bfc16c8bd91502304429481e716da3ff485e871f00fa303484b85e92163152c36f9099906a2002493c35d17e2051c5408c110a52249c7fe506b818a06fa82fc7c90ee1405e3ba87fe84470d745f88c11125a24a4111905f0107405c292851d0a322ff4605811b02fe05b40b481bf010602fc7d75017a02e3042830c0a908e1417e1ae82230b5316a45f8503780ae01640f1502782fe031481380e5037e035406b8123022600b2819c00f0ee116a64f98c11125a24a42d490170a32149428e8bfd1816409e0bf838301c601f404081bf08a6044c204802ca02f1c7c1a18be516da0ca43588bb9181a08842f4823f0dbe1e3c42b45a99ffa14642928bfd0706031422d422386ba088c5f880850b5140160ea880e8b533044540852902da40340b5813517b22bfc5dc820503f239146a884af095a42cc72585812079088e1ae8bf10b5230445408529044524ae2f48e8a844730441948aff15021c7c4f990bd03ca01f41aa892705b22f6484b854b100220143c488351056088a493c355177201f44f990bd15fe3a14865909703f22f622d4c35d200a2fc22aac5812161088e4958927177230345b685fd0bd208fc3718609044615e431a85a9104a1552802ca81182214a44f98c111ffb2bfc7fe8bd905b2355c742814b1c0a43245dc900383f238da7fecffd217a30345b685e92006358c6b2814d2186128c6a65003829e3b5a7fed0bd1d0e355c742814b1c0a128c8614ff78742136a7fac6af202d3fa638f8fd18a52152a3dcc7b910153f3607e862504d93f2636e857d0dbd218e0208fc690c30d9c7f4485f86ce40da0e8c2db03a121762748fd090b70b747e648598afa3fda427c2dd204d21362a19098909310cc830484784723fd241fc44520bd20e6019906a845b07c4116438186ce0e02416c367206520561b48814901300e47fe47fd8cce40123fcc72720051efe0f98fc8849f0d6c127422583da0892113c1ed044d0e661b48398873f0da41cf42b386b20aca100c1eb040109461ad825087fb0dac1fe424d86b6093212cc1ef04b10df61b3837c891f00e41bd436d86da123a1cdc36907350e761b4839c8f731efc3dc47ad8f7e1eb23ccc7bf0f311e3e3df878e8eff1efc3bf47618f7e1d820eac80903a9015640480548ed720243b547bd90121fe23afc8090ebd1d363de874c8e8b1ef43a2400f8ffa003a3a5c7fd0e951fa63fe87e8905720b44154797905a1e5a3c5c82d0f151df6416877c8f4720fc3d147ef907e1fba41ac84f10991fde42787f68f63213c3d84789909e1e223bac85b0ee91ce642d87388feb216c3fa47eb90b61faa3d7c85b0f5d1e9642d87a4904b209441a47f3904a1fca3f0c8390fc11f6e41c87da8fbf21243ef4773908e1dca396c8470e591f8e42387e28e07218c381481190ba1c0a407c8610e05203642f87028eeb21643814555901e15523b9c80d0aa91dc6408855483ab1dd40ea476f8ee6075239dc77103a91ce63b781d480ab1cec02a400f8e72003a39ac735001d1cce399800e8e5b1cb400750d388b6106a182c35706090c1e1ab830686130d5c18443ff86d60ffa248c36d092142b60f990ac8bef150c2fb50818e1e4202105c1f10415418e2a29062a10b07cc84250d185e641da82dc5d720b540be1b9902ea0630dcc81850398c4a40e2809c37320253f7e1b38fdea0170d5c805501f86e6407a39fc3690e7d401e1b790069fa70dbc7e950118a8640427d6c5371f5911d62a38474845707cc115422f83e608ba867c1f30459)) (q (ReplayFast.packedGroup 6 0x15142a392508e6f1cdc3e34bf994f6147c5fc525180ba0f8c1d8524f885a3fb242cc23910b149362a285430a8e105c20a8023249715a424e44c78a86151c262c0a90bc21072234c61b04d9119e26384c508d2119c80252438a8e490a923d247249311dc23e8a20a48f151c068ca1b090228a2066c0cd01a21cb2922c8250c61490e2708a2aa48315142a1920ca47f110c7f64a3b869a07024cec99d0a3e14a451d523d83be12b40b4523b81a6443a91bc6550de135066a09236a47315142a38a2708fa28c291bc5470a8a32240f0847901ca021462c48118d6a20448a44d4183c215142a3847d0906313404280e4995f13ac6a083dd195d48d6079849c996f209440b4cb3996e32cc906c3752071463e02e83b08dc71c7c371518d8d8e062419240078b0220cc41b90410f92001c1bf51858ba215fc90650db89de149434690930a952a4e03390da9503463c8c68a92933b46144ce45b7950216da919c3d30af61a2410885b8a46315e48ed420180a6080290fc599243d3ee604884311f7148be2cb83b28f3f1fa43cf522d861608ca915c6bb0a1d48a611792278ac24082912c43f0c0e17c2911c08b03a948860488433016547c62e8860723e1486604885d124313ef61428fbd032e20dc3aa8fdc9bd7174c11c8deaa43f0ad4106521d8d7a1bca90dc3dd0c0e16da90cc43307f904263ab8108a42f029c0548324a30f19d48c35215866a18da909c1eb03fa07fc819521181d6184c2484075829601d2907c00d04b12086412882089ff113427f520d9fda3f9c2f8520b8d5a0db27f1c015004603227dec60d1fc521662e988589f7313dc1ff474380e61d0c2db400988be00247de8fb8a3a33ef41fe47858f0a1d2c8e8520981d20422903c1b5019148162b48232a40740d41bf520180660dfc81a80728fab1f543b851ff8f9a1f041bf51fd8e6e1f4a8f0d0cf23c208aa39dc7a70e7547ee097917d23f33f3c0aa51c58c1e47128fbc5690cb147d613482670ac6007410651f3811e02ca8f8c4250be147be2e98772a2ef47ac8bb8a1ca3db175c1fe51eb897e13847cd51e986da479e3f387d2a3cb130451951e381a607528f0c561003608328efc14f00e913fe27f9012a3bb01741da51db8d0218d28ecc0fd0c4a09ba8ebc3e723ab00fc1c8476f8f2e1dba82bd057021142ae08490ab0c69474e30d8268a3a3023c05b51cf87aa0dfa8e6c09d0455472e2cb83b4a393184c075836ca38f053408451c5904a18d28e1c60f0c69470617b91bf823e05a28dec05b040946662749198a3770d5c3588774a37329e45f9833517b944463119110a36f1ac436f51b58b0e3f4a8d9c13902cd46c606281c2a35f40d41bd4fb783c603dc7db51ad83121b1c28951ab8e4e192435150998e3e42628d4c0d501ae00b28d3c07f00f600b28d2c1710d620c1a8d1c673059d46861c184baa33f198c09882b2a2170cf4110910aa33b0cf419a8b7ea33714a40d25199825e197426651978f4e1eca408c7b11021465612986290549464e23e89caa32326f42f489b8a2cb05c419a916498230cd46085165a2ca442a8b5c7ad101532167d8802d04ba0b2a639cc7308fa3212807c09d03e6403a629d16b090611f4629518f890611e4557518d88fa2a625dccbb90a950c260f38308a2ff0b74096865f05653e368bf8f3b0d0a3e328bfc6810d123cf242dc5af10b5284e8bf8a129b3b066c0ce8d9c975746345d5851f14e1463628e852914d5462e8c5918d09c2318428e8c68a31b2a542948c5ca31713ac26f8c990a3a32728bfc4ed22fd46262f486e2a30f050c26e51858a3a268a8c1c1e902b1284e8c08c5b09de284a8c0c4e109c6285a8bfc4eb09be28ca8bec65d0d1945ee096812f16ed45e66ea88491ec611147bf517789de3e6a07bc0fb01ee078a8bac5eb0bce2ec255fc5250a4e146c55f5173892613528b8c125037945be0be81e2a2db05f4192514b82fe101c28a40c78a76031c1c7845aa1ff14ec87f914b005945ae632847919252f96117860117c9430e06d90c2a27b04c489e516984e2451413944fd8d6a13f28b3c17d20f944e689c818921ee0c92184c1710d6a147c1849165a1ea06922e4c3830a72438a2e3c5c70aae17228b1c10f023a00b28b0c49309b1453e8a7818304cd457e24d84b4a29f40048a78268a2bb177c119515b820a07940d151598d5e1b7a8abc28304fa0ac28aac75f0f55454e87a81a2a2a314a42928aa6a29f188c289514d82760b1a8a5c179022606fa8a4c2552015451e12a8306a28b03c413351438286136a84cc54b21321b728a0c7ad0e05074e11081d2a27744ec249870d0a2544fe1ba83730a2144f633182b0a277124c28884d908123eca89cc409030e145289bc01d025144ce0c181e2a24f43cc0d250f58ed61eda608c1710d6243d40d24c0d8eba1cea601c4931fb52ff601b837d17e302cc5ecc74d0f95003e007878495031cc43e1492d818a449a494c1c51f26070c60880e48107303423e8c0315022f64041892d125212042418bfd17e2031481f81c50386304601e807d223d2f665ec853b1501302e01e90370059301e84c854a97cb17842384b6d890e12e2540ca81010630345b6913318221ca46038c0b1d320cc45f25135874a11ba603c481180d44ce6068b6d067a17a40418e9ca26341e4897cfab07e144b609b8168a257) (ReplayFast.packedGroup 6 0x129469b84f710260e4c1cf8cc71a5e0e0c627439f8a86151c22f842318d9014667286b30b4e014465f84a9102633741c983e9197e204c6698369073e346466b8ce312b23e6e2608d158c2603ac9054cc98fc60db2652c4c12391256641c8ca88d67169c02880b11962014465f8cd31f3e0ad466c88130726169c0288cbf0952334c7cf82b5073e3e6c67287130e161a9c6718ce1199213dc1dfc4af19cd0e7e38985a70e161a9c1df8ce50a8e0e7c33ec68918a50e7e2a28d131a2a13043038c5880a3337440983bf0726169c8878ce507d2471c920805101d2338a083c28f04d50146920857b00720dfc3e387f30f961d5c3e080511025033623e8b8280a31f8c3e6836917b215142a18ca519c613048368399073e315c4ac836d0cfa033402886b3020d471e4098ce519ba0efc2bd803906fe1f043f18cd701ce471c250854919cd471e67184c124ad46161768168a303186424e510f99ca138c66e8813077e15ec01c837f0f861cc43e087cd17b20e64277847d0b6940e630d86589fdb45f43f5c7eb1075203e66b827919b51a1e2a3838315011196252869e820f0f1c083906d0d0e05cc0f381d508ca203a7cdccc707d134862608a94902715142a388129a3f0d2c37a4d1d81d2471a68bc49d0971334601f8cf6999b0d7468b4bd98a8a151c5ec4c4f989e349a665c4e109de27b2664c5450a861a242608c98998f150c2a3844b20610efe1e383bf1a3932863e6873e958707b42bb91ee90b309ac193463199422b0a058ccbf19d602c42638ce919aa33246738cc719ba129c6718ce50c6212c467646318aee1a043068859104218c2663cce5198e33b401b84470ba608e4047857707a621841be872f0f821f2c17e87e30e9a341405b8cd70a4648442548ce29993131c66a85d3047215dc2568cdd006e111467283d306fa1f1440f92248c631b4c3184cc786ce21647f3883e9983183431a4caf804604a2650c51f194132b6078812898f303ac12c446388be49621fdc32d242902c61fd80b119d2118c6758c7919c210cc2568cdd0c0e461262dc4ad19b92f1e2bd8c5a88c733ac670823908660fec05880ad19d207842a285470c0e12b422a8c7718de11e42318c4701ca02140359247025e07a427181530eb21e448878bc698f312b463c40098786002263cc03719b9316e1e7837c97b316342c5881399a6429466f43ff97b20df2058c3fb19d2331c05883ff198615ec01b842d077e0df43e08fc108be486466743ff99d21c2c38983ff09563344665869f0d02127c63c84c11991123627085b487ff0f1c66540b1998e0fec6748cc507fe02c46618ccf0a8e15148528cc124a2329c0268213005e127c66481eb01220dac65685770ba21234409921a891b1cb42468772816333a4663842d006e15ec7f680b10d96333c3e2881f085a15ec2e886070bdd1f7622a854081630fec6638ce9085a00dc2bd8fed01221f2c3a68377015a150c22a80b10a810ffe6628ce903be1c2c2a287130a86332c1ff8cc324a2059c2558cd10d3e1a0464c84e314710ffe6748ccb012215ec01b842d07a60df43e08fc107fe174466743fb815a076c3ee83fb199a331c0df8c5b097932b62a285470b1a162c66090a51989316e2188cd119d21c2c3898ccb0d3e1a0462d8cad191e0e0c7dc4cad87be0f1c65392511989323e28f8a9a98b715142a18c9918fe137c1c18c60989f150c2a383c308be313a1fdc7dd19ce0fec68f8caf0862129c674870b0e261a7c64784a70a8a348427b8cad18b60e0c7cd811b1f73147c5534cad87be0f1c65692511a4934862a2854318fe32641c184df18b5323e21885430a8e34dc27b8c7f191e0e0c23c8c60995f339c3ee83fb1a3e10c42538ce91a421a0469b84f7195e150c2a38c6d08be349c05681e11f7132be27b80ad03c2150c2a38383195e313c22f8d271f7349440724caf99d232bc92883c31a4d34866a28d3d09ee15142a184e109d6315c1c18c749a3f15246974c5b8a8a150c6308c5b2302147c08d8a9a872f122c1cb872c816306340584ab187260fb21fdccdd0e261f74385869f19ce33a467683fb0d0233921fdcab107f5346601e816319ef016c0434ab18af615442c6858b156200dc2a28547247e1f1c41286310da633dc8528d28956315142a38cf9214a34aa1fdc443006e15ec1b380ad0a8a150c68c8d351a8a48fc3e08fc11a3e12cc1ba90391a1e07bc3b983fb08a631fa1fdc5450a8e0fec645851f09c62ac408d92429a3f15142a185530c163ee491a8d3c9a3300dc2bd923f0f8e209468c84b29a3703c41364d198af615142a180f3093a182c31886d319d531e62a285430a8e326462d8c8b07060fdc63c47dd8fba32fa682c61b01e20a5413647dd895212c4056870b0a8a1c4c2a184591a42499c68e8d1b1a32347c27b88490ba231d47dc84e309c21f7450f8c7f0fce1a9c17892111f3e3412933cce706ce20fc3e08fc119c217447dc8ce29a4302b422c8ce90e16151438985431a66351c6a18d3b1a4210b427b857b006e31d47f684e309c21f0450f8c7f0fc61a9c17892111f3e3432932c37b24c71ab490852618a8a497e23e8c58a4bb0a7414d8362a4b71134818525980a616441ce52578c260db292ac4ef19151f6e3ed9218a4a707a4391854b21261a3a863c12f03d2138c38f90c70a95411602e9044a4a3))) (q (q (ReplayFast.packedGroup 6 0x4c9e3178723264d4c2628f81731fb126161ba91ad1309466e294930923354dde2ed90cea3f3197409791f90d1d4dd602c8144a6e717a42f58bfea6e311f4508536f8932062a9a0c53126814db632a86f2a33f07e48cf536b8b26170a9b4c3b707d54d9e2b185690c094d96096865f26314d8e1ba8371230e23aa9b0c2cb059204fc810526b864249ac19152cf8e3e041429492cea6bf14e4378535d83ae17da862d0c50a954d6e1c184bca6b31264200850ea6af147484c5355808204a29a9c0c526a314ec0e2534f83e207d4164534d8bb61efa9a5c70f0e121bca967c1e50a96200c400875d0eca4b3c0aa5327a64e152a9a4d1bb0d620cd442586dca68f164c2e05345a34a0cd40b89152a6870e849964d478c06351a9a0c4991eb94cfe1ba837109a918960fa83750c4a15ca438c86f10e215ca47cc8f711f215ca99ec1b301914cee09b82f102d54ce61428ed8a66f09f4738533589d6137c5d153338b5a16cc56c53318c4a12e2997cfb309b5125624a9062a65b125426a532b892a3f6a994c0ff16d914ce2998514a64f200c400883d106a1a3437f9070a2ab45541584ff99ff2460a992c6af02e61b74879d0f303454c8e8dd8762a64314ec22d4ab180d62ac2603cc07236d4c7e0628a4ca5df02bc977531d8f4e0ac25c1cb8308fe11e45c64b83970611dc5c0531b8a4a07a49885319a3f21a3298bc30b219d4c560a182cea627079438d852909de4c4660386e2a61f1c24388869e90230d64408530d825a04bc585530b85de1a82984d02b0a954c1e3918b4ca603384c9808ee2a60b138c5a1530384de0a8a980c27d1ce94bfe1dd8eaaa5fb0d141a7826ca5f70d643319141233d05667fc8158a5f3075c16752f7825a48fa97acc9308ee320a979c65d099d4bc60968154a5df04140d352ed9f8a0512975c31703c54ba632f82dd0d1d4b9e346917d0cbe2dda972c38925c7195c2c452e187421812606cc0d02a94b7e07c81e2a5bb139c5d152db9f9e05627cbcf971b9237042158dc2a5b303a41b652d782860b3296ac34b0ded08062c882009f973f2c8cf52d389de4a4a968c0f9254107260b9912722b1071e23b8b3283530c2c15141a7834e071c0d4415b89423f6a0abc15b0392055a967c1cd03454b3651e84e319354b2e1558e68a593018c10652c784fa3802962cfcd059d4b0e02c84dca58326e45a684e916814afe93d8ead087236da95ec49700594aee2f485eb18954ae629986f0a56b4ad495bc3db079a356a95acd6307a23a9a959cc8309c231da3c7c78f10614ac627689b88853062419340b981723b1c75684291db94abe81a8078a55b17a42f58b36a55702bc6db52a99ac60f7476a52a7809a01ca8d0c48723414a96317917ca54706240bf8354a5430c34136529f8a5a124c259529d8942135294dc0130036021a94cc05b00b20b3a94bc4e113994a561718ac8a52727442718ba2a52310ac416528f9b124a3c6ad83bd1ab94a3e1e483d51d414a3627490dca5170b741728acaa51313ac4e3528796de179c5b15285837612f2941c0f104d54a065658adb05ba26927c5c6831f1549fe35a90169d8703dc24e4ea9823e0a9a220c9a509c62b52217c65f0d1d02e605c8ea9085e3a8a05cc42b08823b0a05ac0b9000602d2039c03300e53f7e82f8fdea4fb0f9402e922e80e701cc81a882c9b5b36b475184331b5136b6222842b1b5949ee21b843f1b5149e607a826aa4ef0c948b68185019149d656c8b330bda2d3a939c60f0aa949c602e83b2821708c422a40b78216003405b526f81ce10c2936c01b045d49ae052822ea33b46745d751fb89d247ea496c53f1259434e2ec90d290c315fc4304fbd8afa3ef2912c5772449462638e9188a337079c8cd51398d8e44e2447c1e7111d493e01b924ea467163491951f18aee47c28f1c35b23c540561ad9014a34b0cd48d2514b8a6a452a41fc367107d20e61b38838a1a31ca4868526987860f3c75052678086112c7fe51cf8b02473a92bc40501b611ba8a1c6752285491e2c985950e2d475e2c291d6a48716147e9523f8cbe0ac27aec17f0a250ec603283b09b1336241e883c51eb936266c583bb1b1148d60eb81bea437176420e52158b360eca030c06103c5482e70882791ce147be06b81e285170a3414581c0a16b41fc10681352169471e888826ca267151c06c81e2911f147c2a5488d911a223c2b9510f89c625f2144c2550511351e30085729a7f1c3c2384d39813a08ca698c7090e1e1bc268cc7270d3d340e42691a718eb150c8994c6d818a40fa62bc6510d492ad617b816895572aac23e8ab692b3079c0d14747884a117c63746b3893e34fa343cd35098e340a218c60f04ad0e7e13e8cd680a3204c1b481db0a86151c2d38051094a0e7c3598cb91a6e02c401a80ff095606fc69f81990d0e2ad42188d2f098e105c68080891a8607b411c8447016e2a8c54f83970e8d10c627b843115451a1e2d380b11a7e066434346b380a212ac6738813078e0e7c02881db0a321acc2608959096206fc55a85450a86149c28f8c74956b15142a18aa10a362ad24acc4c10a3215140ed8c5712b212c40df4c57898215142a18383189f147c62b495987062a52359c051094a338a1cfc051094a204c255839f198e15142a385491a7234c46a3860708be1304644439f80a212ac69f8cc71a5e) (ReplayFast.packedGroup 6 0x191c6a3549d8cd61c5aa4dc4f125d1526603385a30765525e33884daa2bb0c4c8ae54959c1209f47345493a22209a28a9c17122a6442230ec6210c3a1c5aa48c66d0e2e188426e548f8b3208327d3cfa70db91f863f087c48c2b185c30a8716a6b31afc9ac548d8c1e03ac218879f06d9522e35e832684a3034c12854898cce19942b954878e560bd4a3f54858cba13a434750e785e2439aa41c6690d3d5206334922187423fdc0ee84729faf48847eb9218a5e704bc27492f2a8ff0d341b1547d8b7616f481252c78e4e1bc288bd2c71c9915362a69117016951ee012841a80f319a426d407780f2000403b539d875e4e74a3cc59f0e2d51de82e81bea8eb16b457e5181897a460425a54738b5a1a3aa38c2371d3551be29e86f8a58b050c8a18fdb04124b12a36c6550df151163248d1880a3014467454038b2e0f942e153e79f5e340a796d3e71e520eec7964fbd806a3ef29c6c5db28894bde16e92f6a65b19b499651cf8066473a9a0c6bf268112563368494a5af19d496b514b8d86452a8b3c34b22cd3ede1b88fb6a04f14c4813439786d20e5a86dc71b21b544ee89f913aa24301ec89052c380ba4b0a969d38d28052a662d785b318be147c54c52979daa08447214dc3887e10946e15293a5264b4c94b5469a8d2320a6f7cdad1bdd3706a368437087e3702a36cf2b08723722a35c7230a9551a62778a209f7308447224c7f9f7231fa00ac015003a021a887d469221e2252a34c4ef09c22232a33cf671d3951962c994638b0a170aa30c50303153ff62268ffca87b36a411c8e52971b2e3423e8b929ecf517ca1e4def9bde109c21c8f669bdf377c2108deea8bf08ec11b8da0a87b50f46d3545d964e1204590537fa6fe3f6aa2dc48308fe11e46375459802e007c0434f419ea20f3c7a0521580ba4852a2bc5930c0951561d09142a8a7016ca07545183ae144aa27c0a7289b142c0c54ca199421f02a25d43715b151266cf82351c654fee5278b1706622b420e3c1c7165b120459653f9a7f24feaa1dd43b1dad511e4d284ef15b55106a208e8aa847508c6b2459d8b3a081a982d305137613844da530589de4c12a22c59d0c09510e30780370aa9510672782391b4903360668b86a87f3a2c6b4820f1c9150f611c823b1ca150e6a1c8d4aa877396c11c8db0838f071c59d54398472354aa1bc47d15a52cb623e8b2c9bd310fc2128de8a837506c6b454359af20f7479a543383f21ea2a18cb2308fa2c9aa17d3711429310e6218c46a3db025c8f6542d9ca608d46d4542b94da50a623e8a66a84f0d3c40c503380a640caa12cdb50426367aa11cedb04263912a10c5811dc5507e2718c88a83b2cbc27189b0919721b427188caa83739241098ee0a83301340278e3ca82f00cc93954159c8e359c6a882111aad391ea0a8215041e391aa0ace3704263a22a09c57f0af63b82a08c421086e3b1aa07c59d204150360198554a0bf183482f4d6f8c1a183c6b7540b8c1a18daa04cd591d36084c71c5407823e059aa02c47f090625aaa01cb2909c22c929c6c4eb27195006387870926db0d3c9b653ff8c02404c9d653fd88ee31429fdcb2909de26ba9fcc4eb09da26ea42dc1f910b54fde2d985b119053d0e72f82131c6535fe7a18d85079e35fa7a1c3dd07a23d0a9face1102923a129f9c46b20454fc67d7816aa55f20b401992aea5bf07d496f53ef807215529f6c57f20754e560269394a6bf19549af53eb8bb618129f4cdc9084e3cc29f3c3cf07863c829b2c2dd26c94f965ca84ef13914f8e3da879724754f8600b802501914f7e110923aa7bb05cc28f8958988711f462153db89b6284a9eccc1d08fa30629ebc22104991ea615987a904994f564158608a7a7192c35053d18c961a8a9e7c9d109da2e229e6c40108dd4f2e05e80c31f614f260ee80e4a51313bc94453ab86e20dbc1f552e181fa12e2879c6b102e243cc36f5179a7564bd23d1c59b25c10a263d182889bab075c0ee80ab1f5d212691f81cd060d111e29786f0888737548bc8849088e110c7b352db825e4b6c8be53c7824a07129e2c12526a13f4638d84ef1fa14f0e27480ff02a94f0617184ef259d4de69bc9108a77f421c2b947a98f2e1ea29ded32f14254b7e96f802ca70b096c9c28322a7770eb40344d178a5a345a9a1c7112686351a9dccd63078a3ad29dbc4e317994ed61d2806895130cbc5444c798c1e31e29b8c48326e14a8638a8711059e078c96f92a0980f14a460352df8e2a03d496f53b392c213b444a527f86ae49fa966d2cd09de138451853b19c2a09f473b53af8c3609aa9d6c0d908dd4eae240847d18e14ea606b8068a74f125c26c4d919b22362e1ee83c31b1536466c883c51eed4e96293851b157530a632e865f18514e8e5f9851d17d94e862a0849f0a2d4e7e8a18a12a73b166c1d7539981ae04fc03453978aae4e5a997d33f265d189630d862492bb4e6427584e112b94e6e26f8ab8a73325fc26f8962a72f156430253958afe01ca9c9c09b0132078a9c8c5db045d4e3e12a913ca71b137c5a1538b814a078a9c4d3891936137c632538989d6138462c530989c204c49845387835603229c2c1d705954e0e1ba836f09654e06008801b0191189631284b8a57b0dd495e537f82861894167537d8a5a143a9bdc71b09de14942a553799f4e46da93fd27f111d)) (q (ReplayFast.packedGroup 6 0x416a3ebc3bb08be546c3eb92188e6f1cdc1bc557f823e12e2abdc17d063d42660f4909891cf0dc41b98ec11d6a117cab888e6a3371c7c8cd44f786de0dc46c484f6a9eb096c16482c70e1a53d27cac36f06e6115227bd3ab09ee3e546b1957b0aba4eac2b285c2aafb07e4721557b9daa23144a3c2131c8513de6b184f705ce4eac74288c50aba159410a85c31da924de25c86ef096913de9d5891b0ade00ac1b983751d823b2cabd893704d639c412a894709ee3b4cabe8e852af239c413d920b095e3b62abec2ab1f2a390aabdd3ab1ac6246cabd93ab201a221416f88c4aaf73a14462855d0aca428c1778e430b8a084c76a557986ba3a5a948c57f252155de2c09200aaeb1c3438286a2a7a31c9c9e855738e1a1bcaab8c37106e64eb20e9c33303a555be2f48e9caadb1d74401946aaad717a46b4556989de138c4ba955912e1251e1b98375128e43ec4af556786de0dcc3ee51b78bd246daab2d41b28461b5ca04555f8ade15741b78375096a557c259556386a220629bcc33526f1558676f8e7304ee3a1a915c37306ea48aaaafc1250cb155761b883752ab704e426b55598cd24cfaaabc6492705537e1b7837129be0fa2aaac1d70381554e74c86fb8df63b72145c325063e1c14145947eaaa311a47e680f90bed553e177866b05960b240ef813f281e1c5a805c17103ce1c8c270888f10061ffc400883d0f5e1d9480581a304ea09f48be554d85e244b2aa5c1e91fa245ac97b554983520a9aaa3cac505ca268a55ac13915695516aa28e1704f6380aaa2c279050a39e2aa1c9c109da2d82aa0c4eb09de279a3f0c7e109090c56951831520a554fe1769094977305c42938331015e2ee2a9ec47d16454f9e03f93e6aa77029c20e55398b3e19a48ee45098a1212eaa4ad4951d5d44ee296913aa30713bc09682dd23054f0619d93c0a6ff0e9c33a937ea5d70b0497555378cd646aaa9ad52d13714de638f852926f13a8e21b84251d4547de2ac91f6aa674c5407e8fdaaa6304f4a8553a78cd24e9aa97c7110e121a9a208c0db0821504ea098ead0aee3aaa323c63b0c8e15ca7c5ced50d063b627c4cf8b1f11539e39594e6aa5b2d341718afcaa5713bc4e7552994b213bc4c65527936213bc59a55258cd219d417d521d8e524872a91c22f045654862ef8322aa3f02a422a551d8b3e19a41db551b887200dc1be4f6f836a4d526fdcf6f1bf63dbc21b8ddcaa33384c13c8e74a6570dc41d3932b0ae5545e27789b8aa2b036406a8418aa27183c12c55119d121a04746520f85fe483c1124411882211c2a87cdb50332384a0acc4e9025e05649794ff989c20b940978ff925e5543633486a6aa1719a426c504ba986520a36cc6d92096182298ac67526291e163c28dea9e0f0e84a584dcb9e7a3c1c6e555098d8a0c9aa83c32f232f09548a491972279477e02691dea9b7536c85251df841e477aa82c5dd0a0a106aa81c0a90bc208ba873c66b21cd51ce32e84e528e51cee096873b25ed54060b883350349072629181c8a9731caca5c54a38456036ca5154ff8956070288ac545222953f6888826ea9f705c418250ab8c1a03a485541838306126c28854f9885a0deaa7bc30d04dd492606c892707424f241f5844b2759489e91387be81a3492406854f583ae0c8aa79c7890f2553c637f8306a6131c8c98454ef841e084c34754ed8d7a413a121c0af0bda090aa75c22b219e008c6fe54e987424eb23c7c23f0f1e1822936c207040a158493648318f5a20c2783c2391e0d0a1e1978286a97b1caca5e538b845602849c547158e1e1c5438492472035539e177866b0d4d37f62b0856904da4d826f0d4e71bfa10dc6f04ddf9bbe020c1728af49bbf0b7c1718b3491132224443802c843716bc10d443d887a10ec6ef54a781d6529aa73c439087e3dc27b7c439087e3dbaa72c71128a60b32976d2ed03c5534621b94d0816b0f3c21c80b4a84315eca1040b587fe02d27bec43f086e37626f4cde91bee109c7be54e3a2ea2eb42f68ca2a9c315842ac85c0a9bf15942ae85c0a9bb159c2af85c0a9b73f6c7d554d9a286082496b54d784ba0b1aa6ac5850b2e0f842e254d3a23e06f2a1ed43d1d59534621c84351bf117d62e985f4a06707ac81954cf8a8a151c1f094b4a99b16641c185c2a997117c1e084c1189920b65f8882ca6231c7c98854c98072380a424c9b914ae041457e47a186ba399a143c2d704aa1ac431788490f420a1a424c7a50f5e2122144c2890f65531e29481e7213153161a2907c8fef19a426a47ed8fee1fb283bc2f520ed530e326863d0ae553061ae8e849773079c5dc54bf85263f92a5ac597075d52a60c394b4807700eca545127a24e1b72a5ec2ef06c5103635f8573081a1452a5dc1890d8e0c8aa5cc2f906c552de2cb91dc8757180c1d58472a4431c243839220a96b060c016441389264cb48b984d70e1a19c40eb8fb30ae6104c28b537d880e4df269fc1d703ba34fc28b54b389ae13540ee871108e551eea3d8572a1f7062487d51538442454a35fc6bf0d8615caa58c0d908e552be2ca866d0ae51fa63f48836a95b06ec93347d98fbe1f62a55c05d07c6021a40bc7f3102d52a604f802ca77f1fcc3e940998132027c238438586de0e149df54a78c26095aa52c07b02d5528e9bb823108e152860fc842f042e1dfc422549f8c76) (q (ReplayFast.packedGroup 6 0x21ac6eb402786e20dd401388e7085a37c42608de490d713046e943f786de0dc41b9837507ed0086222842b0041009e1b7837106ea3da42608f5e80430dc41b983751bc613046f34005800a5564aae8875119a00ac0108027003221ac446888890d7242c277853b10d5242e29d88b4919b0dc499f837306ea135c0eb870d0a2e0634466956691d713bc4b148cdaaba00ac01080270032233429c8888919b556429c888d89de25ba43ac00506e24cfc388837306ea135c0ee84752aba556443a84ef08ee25d243ac4771115130e2ff887486cb0d348b8410989da5574aac84eb112d00162b7855d0ad61594002897f12ba13bc0ba888c800b001408484c313020ca428c856f0aba15ac1b7856506e6233444681e911d60d9448f90890c52242c457853b1bde25a2485c1e90e3e14641b98375020a4c944bc90fb0a5a25344b481710d6243cc21f912691d7242c194836f06ea0d04a438651129a22bc25c88eb01fe454a466c4c306de0dd44668055123d233612990a112760dcc1ba8255129a43ec1a19566821304242618980821304244bf891b115e0014129856f0aba15ac2b28f9512d2233443384ef11192336365897f0ade15741b78373123e196419d862f1b4e3d1c2168f4c90cf047c179829e898714e44338968821319e448d88af0ade00ac2ae856b0aca006439594b9111a242c084898106c60bd4177891f02522334851893b067604140fc8e18821314e408484c29237001412980270ad614f448d8921123e52f449d8255129a05f4117831e923715bc2ae856b0aca25fc277891b1119248609286512111246e08d81bd2112075c32c82f302d1239e1b8837306ea3dec2608f7280ab1944abf4005800a138402a88671f2a25a2433c36f06e637ba1fbcf6109823d6a002c3f700aa001426184e310ce55c44ba4867a97255c444544c3aae225c21fbcf9500aa0014084c10907ee11dca5c896e87ef00ac0108027003211dc444410989c611dc4b44055800a0dc41b98375267e135caac955d0cb61c1c38687110256075c0ee851708ea015408482b10f560fdc44b898312ea130c45a81e502e61b868f18912898755641b8837509ae07741b9933f0e2211d44ba853b08ee25ba1fbc00506e20dd48c3955d267e1c1c26b805503ba0dcc388847503ae1c3428b856f00560084013801909de224444584c310d614ec8b883f71111130eaae84ef06e20dd426b81dd06e64cfc38884751116075c38685171122196c095810905621eac0f3817323c621d21fbc26b07ee39b2245c3f71fe904261b883752aba55648c3887d09de250202ac2d106c500161b78375000a09c402a95592aba0d9408486ef097104262b7855d06de0dd432c84b8819f19ac3514055800a09c42b7855d00aa19e406790890dde1962067c005095e0154067835d0ade09c4015826b02121a1473241098ade09c4015826b1e2e122c16b893a819f09c400c81b9005604a4257856f05da033c13692fd02120c2c9b189810c5e372c17088cc819f0bb4851909480ab0d7400282710ade00ac1b98375019e0154135826d21f604244bf95372acd04262b78271005609b418582fd098612bc370836f06e60dd42608ea51c1e3afc6d78e59077a10b4084848e898715bc138802b04da0c2c17e83750986219c2608ed090cf0dc475e44c389861b861b783711d4239546d5872f1d75130e1b7837306ea13047528ebf1b5e39642c0842d249e04263e08fc108be47b202ac10900a9122e1b883751e3a130478d4055819e368c457836f06e623ac0578054819f033c0028271065214642b7855d0ad615940dc85310a7a422432c8629091604244c0888d12f21c7caa686af12761b7442587af22920d0c4a6448b8ade00ac1a1826c819f0014138856f0aba051c1b290890c521bbc32c84e3019d0d96015801911cd033e0028271065214642b7802b06e60dd4067826b04da54dc87d898112f20d0c457810503ca089e38f9324819f0dbc7348005019e22bc29d89690872368a067c14704e200ac00c818d020a04a470f82df1199015622a8968800b015406781b9044e0d941488e79019e06e41138365091615ac2b2811f0aba15bc44684ef05220dbc73484ed0b02560c30686350aaa20cc0028cc88917033c02a81b90a32089c1b2811f052e0a4407f9559091622d4277886a891755647328341069e122c3428e788917225c4c5895303ca4d121b2c02b003204a4aae891e844f00640848291195a137c48d8175810a4eaa084c3712b06130473540cfa11201562b7802b0aba18a437784af29921964701826b04da0c2c177893106ea0dcc87d89210d5e0bf4aac891f10ce0ca428c836506e2042426084c3091605d473f8dab1c163ac472a8037029a024439785d71a3a21e4370874f02da439c42a8fbf0e5a01ac0fb8055019e089a0bac36f06e23a82084c37506e643ec490832906de3a9449886af0a320dcc1ba83cd124a419442a8e831b5e3afc70787bd029a00dca7c84fb0f9605d40844e03a0aa380aa64c2990526380a82ac56f0aba0dd414c86592ab2247cac284c11cdd380e1b78e692b065614a648e03077a0dcc7328da31cda347482a94f8ab0b0dc4735558386ea39baac0c1db0e2d239e0dc812889ef239c013856b045e13dc071943a8f371604307879b294d416e33582c88f3b03ac17f82590f3a) (ReplayFast.packedGroup 6 0x202c216890d113e05cc0ed891b0682245418f83210a461abc0eb870d0e0a0b3c1b188ff05a20bd41798359122221cc45d871b0cbe079409684610c5218ac31682a501fe16ac0d187670ec61d743d387f50e721dd40a892f722fe3fd411180950baa01b407592128b57076c0fa81f3085a227c48d85ab122911860fa81f3085a227c0ed8341063e0c84382836305e621cc0f881d70e1a0b3c47f891b122a0bd448888bb05a2202c486886508c216ae19e88da88c304b40f2865f0e360d64357852302e61b74992912710a22154425810302021e9c41e87bd03aa1dd497b917f0d163fd4111808b0baa184c2d5921283b707d40f9842d113e15c42af88fd08c2386c19089150e0a0cec1b187ad1d3e19640ed82f9020a21ca0edc1f503e610b42308e1b063e07640ed83210e0a0d8c42b8915113e23f419d8e0690af24543d6889f11fa0cec2b8855f002e3f1ca5c86591d3d1eb644f88fd067600a400b862f12220be443981290edb0414703446191fa07d40f9842d113e202c486817306520d1448a85230f5a21cc8ad876d06ba11823d6c8fd068a245419481f503e610b444f880b121a215c314862f12220be43d6846090af0d1448a81f503e610b444f880b121a1abc19494c710ae089c48880ff05f205b4042890f0906240a42bc80b121a05cc28f81e70ae2157c33c872309d613842778903121221cc42b888d06520d1448a865911b61abc9929127015e03fc4828383123d223647e857103ea157c0f98e1b122a196419d8e9e90af07d41a088668f5b1eb43b681f503e207cc395957520b61a8c19088ff0cb619a44758329121223f49ee813122ad1186405890d0d5e1c7c28f81f510ae1fec36e8ff50c521184488907111fa0d04150446187ea07d40f881f30e5655d482d86a3064e23fc32d871103b20d64381847108c2241a405c18911191d8607f87611016079c17a82f312223f44439476183ce1d8417382f505e623fc4888873025a13bc0aa491f83ea12e425e8487092614ec29c890d113e2454357817309f61fec3fa876d1096247c49088fd05460bd4179891109de21ca490c71f03ea0cec838915b12b21b74488887304fa0be4732491f8e3e07d416882a311fa0cec4ac82830db9246e0fa81f30692386a08bc005022e441c8d480bb01c9244e277932692170b9ca3f41cf844217f40e7860891f307948d285290f6e4d14403814d102923ae38388e786820d8a46cc3432319098e131832691ab001486c80c1223d10be391842e919b197c096875d0f4e20f40aa92f70d1a231607f9194916b0d4482748af98e211f497a40078c1e001c31a48a9800a1924386947d1a312296191831f1143177c3df47eba90a1fac979489b93e217a44fa48978cce1692449c541230122466b78d730c26363a2c8c591206521860198860911b07d40f986c7064d222e29486de911316041bf4885819611d2440c45f1d8921f639393d290f31c3c37a48758a721fe2435c66b0599205638f854a8f3b0d0c1b146e18e520d141b1456f8c5a18ac7ef428b82fa0a2a2b5c7e323911596196851f20151576391888e89ef15e48fe881489870cdc9774433a87235a2216c3432af50dd67b38ed686e30d74a33436f85be0b94041410983d24dea02ac0e308a900ae19a909a80331c141b1400589ee00ac1b7801906ea001402a933f2aba1c1c25984b502124974094410986ea00141b78055096a5564092955f00aa0dc41ba91870ade00ac135916702120dce168956282130dc41ba805509ae001499f955d0e220dcc0ee84750f3a1c34287812b0cb655648c38109112e25044c1808312a607a40bb825505621b843d5410986e20dd402a84d7000a4cfcaae871106e6077423a879d0e1a143c095865b230e13bc391887d112221e444083590d6a095491f87a70986203202ac42d021221ac002856f0aba15ac1b7856506ea138402a88b5096612d407f811f01061964915898308660cdc47c4433a7ba1d9c3d389130ade00ac46a90a302ea250409b82ed058e4bf440c417585a6467a02ac10910d605d402a889b114a228485182f921ce22a41fbc2d3200505d643583f702ea00141ba836f096618a425a80ff044e10cc4c4847d2ae225da113c51f03ce089a219c0052aad05d6084886b000a21d421981750e3e52e4324898506a921d6002938282eb10cc3248174886701544354175885a21ac002836f06e60dd425a817521f644fc28784331a0a05bc3558529214224c44ab894504aa04c433188d9060e0b4c98e87b282eb10b426f886b02ea257a219c0ff0c520dcc1ba90fb227e143c682816f0d5642844ac87630ed61ebc42a86dd1262255c8a38944885b0424435800506de0dcc1ba88af096612d431480ff023e247c0f3842d0c922604294871f06764c944bc90fb129a34149a290a104aa24ea216d4df12b90426435800506de0dd408d84b4800b04242168433000a138c26f8884800b0424219895d085a001426f855d0aca0be446285c32146038ca0a486b885a138c449957108fa1e76ab4888a88670dbc1b883eb01c60012084c371000a0dbc08480e307d50426084955d2ab223ac442442d86e20dcc4bd93ad08fa25c2013c6130f3900860eb8168800b0014010802680ab0dbc1ba805487ef0ca4a5c40279f2a25b4ab8847d12cd00861b7837106ea009c01083f70866))))) (q (q (q (ReplayFast.packedGroup 6 0xabc45c88fb03f21c743d6842d0642227435587051016228c46e8147067604140948e188f5b227c15788fb0e3a025442888b903f207d40f888e10d62202c3d688dd04aa3baa405c095117207e42fe835b0eb2215447b886f0cbe45048bf42af90a2227c04a81f1055e17a474e888d03f23922157c2af10a202540f881f311ae25540fc82211c650abe428889f012a07c415788d703f238e404a8851113e0abc46b81f903ea07cc21688b703e20cdca24892f01c61d6447e94dd283608dc7a142af83ea07cc19086ab085a202c15480950bfa07c438e85e9055e236c72442af812a0d6c0fa81f11dee3c640fc82af119e22643ba852310964562428c89f03ea07cc428842d121e229c4a188df11ff0cf4ab74851913e21444a188df11fe55ba428c095113e17f41ad81f503e24c544808851117223ec43788e111d21c7435888ab11ee1974406883d0b5e0b94a4248ab83ea07c44814851812a07cc428895504423944428895503ea1eb419882e7053e049445b4851913e07d42f48e9d0f5a214419982e7053e0494455489f812a07cc468898711e224340fc893d121e227c4a7490f83ea07c40f98321063e1c3497c490d83ea07c40f9890d129e10b4458833d1c71243604a81f103e608841998ee892130ccc483c2211e152416383836292070bbc82d490183ea07c4a9f48ff92860ccc49948fd83e2354246dc095111a0cf40fc88a6917707cc72848a3812a15c42af856d03e2159c47d8871297221541b188f70cb22374176862f11be07e4725489f866621ca446c1f503e622e419e8333118210b444c487384423942433d2971d0921961078e4290af21b484a88be90ab07d44334851866a0cf4470475983ea0bd43ac47bd8f7a2144470833711552146195832d11391ef646e89190662228a3d6c7ad11ba2464199892e8f5b1eb4197833911c11eb647d832b12a91e860fa81f1262a15c42af856d0ace425482d910e8ec304e403c475b8c921a92181c303055a0abc80247598ca20a8236fc38307d11a2ea128d4a88c3138ca1d41a583e650ea0d1c53b024a4d6a0a8c5310381025645d846110e61d8447f809512020b640a881a50d1623f40d186511d1906960a881a505ea1d6447e4151834a1b7c3d0876111fe054414c875a8f431d8447f8461012a240447e82fb0d1505462308873034a0d3c1a6891502a2227a3b0c76105de06941ae86de8ec3118443981f503e24c544848029002e416c16482c71222196c383871103ba0d8c3b089152ac60d3c44f812911fa04141718e048ec324440d281a3012a2404358871b121e1d843d088da8ec31184439809512020d5c428884b0fde1dd497985fb072611cc483446183ea07c4230953f11fd118604a89010ec223f4868891508c20be408c889f0f5a469446d855f03e2159c45d890f0bd250fc0428e8b1206170c15585b11df91eb604a89010ec223f486889150d62236c0d281a30f5e212c48787a18e3a17a436d476188c20be404a876112011186230875b117504660fa8119069a0a7a3adc91105b6243ca6e85af1d111a2e12a875a88c3069404a890103ea0bcc23088fc834b025448081a50f420b9c47f82f51222197c45d82f310e60b440d18095120207cc48794dd0e4216bc345883b0f4a4bdc17f8e5e8f430ca404a890103ea1e8447e82a1053e195448a83350f591e8604a8901065a0cbc44f9563122906960d288fc8347068c1948629012a24040fa87a111fa0a9446d83310f5b049444f47a18346025448081a58656236a0d1c1a511fa068c48a862f12221d640d288fd034624543178911012a24040fa81f120b623fc3b0c25511761d6e0fa82d31cc91d6604a890103ea0bbc47f846184aa1e820d1c1a511fa068c44f8095120207d41a886df297a23fc12a8e66834b068c44f862903ea0d3409282a48347069448a81a308c223f41a786df9176244448785d5a9ba16bc74d446188c221cc0d18911031a00a400b827105c6041409485ab9c0a0d747034461834624440d28915012a24040fa81f121a223f4230909511fe0b5c12a8e6488c3069448a90d111fa025448082ed11fe09540fa87a08347069448a862903ea118447e81a304fa04141418e6505f221ca0d1c629034a245423080951202063401480170346146428f890d0d761fe42d5887302520d742ea45ab834a2454314846111fa025448081f503e20be487388ff04aa399416988ba8347069448a81e70c52118447e8095120205c40fa81f103461d8c3d785ab05f2439c47f9149121a14bcab045ab8ec61ebc3b387a711fa02544808171031a00a400b88730252175416882ef11fe04b412a94f1056111860fa82f5069e0a820d2c09512020694230887303ca1b7c07f88db0a5200ac3b588550b56243a36fc18d0c52025448085d505ea0d743d645d583ea07c482d82a311fe23f416a8255020a387a230c1a50d9618a423045ab8e3a46da230c2f9297202540c6835503b707d408f82a2834b18a40fa89110c5e23f40a88873023e0bcc15141518a5222ec0f289110e36025448081f503e20b9446d81a502a223fc98a82e712120a8c09793c282a3025448089110e3607940a888db034a076c8c141a58d6205c43ac875b0f5e1d9441a9109034a08e436f41db8abe07c42b3835d0b82391a0a8c2e503ea0a843b082a4812b21940fa81f103e6) (ReplayFast.packedGroup 6 0x1c743b087a311d2198c381879904a2239446e87110902238c46fc4010f512376123855f0ace1a9c35185c3053a02140b647a38cd22ad414e86a28ec323ec478871d012a17f444e88e10ae200a4012856d11da1b240c588dd11d2151433481390ec21c5c0b591330f46485246ec5230cc64d2431481da8be7069417583f710de23841578095048e0d7c1a7835d11f623c448a86b10bfa1c7497d88e90cd2194435143f7855e069446e824706ba0fda157c1a503ea07c446f82af0be524560d288f705d6091c0f888f129ba16bc1ae8ef090df0d0412347a18cba405c3ac42eb8f4202540fc82af834a091c0fa81f111be24444789315055e0bac1a688e910de23dca6e889d03ca0b9439085af1c8e2172175c1f503e20bac82d487f86ce546c01b89f290f721ec4b084e112b521ee27584df12f91e8604a81f9034a07d40f888df0be74c544748911212a416c43788f706de13a474242af83ea07c41749094834b091c1ae8095034a07e43d0809503e217cc11082af01c650fc1238341069e253c2f489548be702540d281f903e207cc71941a5834a07d40f89095055e157c2b381f310f638cc2f98e4f010a170c48c487b848e0254110834112651e860f881f308c10abe0d281f503e2244484a8095055e1e84a1f891d044221ec1fbc09503e20fda43dc247126624f41a2887e8f430abc0d281f503e2244484a80e3010a24541698935090624f2157c1a503ea07c44889095012a07cc48b81f9055e505407184619b3e118472442af924607d40f89095122e157c2b381f30b860214a1f9059055e17a4a45892e8e7715fc42f42af812a07e40f881f31c6e38cc16982ae834b069439d891110f6038c3d08931122921ee0d2873b12221e8443d491d83e207cc2f98e329237367c230c2391c6506960d2873b122211840fa855f03e2159c07185c120b621ee04a81f1287e21ec0fc892d1c6d21ee123809503e6245c49e887b0bd20b7c4a18e4f068a088449945f383e6393c10785f28e77091c04a81f306820d3c1ae891b01c62454a1d87a10e7624740fc8221127a250c2f48e609237091c1ae834f0682118404a81f50abe07c42b3943f0b82416c39d81f9127a21fe2f489428e7702540f881f31c6e38cc110891c88c3091c1ae891b012a2484110873b048e07c40f9941501c60d044a5846110fd246e488809512420884492891b126324b443d82df122d24b616c82d310ed24960f8941501c62452490c1f312222464727491f9e86354a48ec93305b221fa48dc1f503e2159c0f9905b058e4d840eb870d064e2544172887e923307c40f989188e77091c1ae873b03e207d498a824706be543404a81f1123607e471b836f1239246e123887b127e0dbc27794c08e772444123835f2a1a244400b801f03e250540718915010e07d498a873b07d20e8448d82d9123b0b6c44a491b927211f449e473b83e2091c04a801f03e6005c488941501c6021c1c1891506821cec11089199c66084472f491583e65102488c35d048d243e04291d4921b038c22d430186021152481c03706f523f66da8e5f04723b82439c1e710e518962ad86248a43079c8cd448b8a42122a3ebc57f0fad236e395954e91831c84a3944478d76111a08cc2f30231098e0c08262917703e4a7b45338d7614ca45bc135294922ce3959076916304eca6b48a78a5a4d62451c09d22b910463008410913f345c25e48738e3e301a312c5630c4921a6291932490b71c7c98d485583d2436a428d3ff2961202e19d92ce8eb307947e845d581ba4ed2180c45b0a6a1072157c0951232088446e42498a923c22123c247060202540f9887310a1091e12385d5018a0c040fa81f3055e386c12445d583ea07cc1578e1b129e252418088e10bd63a72180c005048e0c040628851055e07d40f98e1b012a15c42af856d03e2159c394873b01c64064110832b28f61754a0087590f5253740e387bd1e86215447e430190a207cc7b382af03ea386c04a880b06021cea42ac2af0e52214412381f503e6386c04a894f11a20cac0fc8923121624f2428c8511016238a428c48111e1202e123892d055d1ef6240847d12c91ea606c84708e77253c24089488bab248c240891c86070b744668802860308844054249a8ce2382123c7a910aa091c44e81e703ea07cc1578e1b11c205c404a835b0f7a0bfc18090d10eb221bc47b872309de0c0c16882e711be197c466873b04922032181c2af03ea2142123c855113a079c0fa81f3055e386c47081710f5202541ad81f11c72399c123824511e21c9418188df115622e42ea88f690ab1ea442a8095044207d40f982af1c36253c0f88e39012a23040fc8933115617544a8485583ea07cc1578e1b012a08843de90d10eb221fc4a8872309de07d40f982af1c361d644a88095284e230416882e7129e16bca5089328f53215445c885503ea07cc1578e1b012a23c42fe88190f521ef445d47a985a20abc04a90d10eb20b9c43788f70f52237a42ac85503ea07cc1578e1b012a253c40c8725118222ec3de90d10eb20b9c43f8951126613bc42d485590aa07cc1988e5090ab07d40f982af1c36025445885fd11761ef48688759284e0b9c43488b305a2226445387a983f204b432f87a890a31954150480b83e639823fdc52322b51eb63cc87fa855f02540fa802903e207cc00b889f10a2)) (q (ReplayFast.packedGroup 6 0x351c6738547239e32a401e927d02c632b466f81b7077a546c6584efd850a33946458d0f19ba32fc2a38efd03c249f466f83bd1be13bf6008803d1dfa337c9478df083c3343c66e8285197e09e466b82711a8e339c6728eeb195a06dc0f04f1b856a41e20f0c1e101c93bae65491cf0f961d141ea8033028e261c68bc813009e01c2687c285102e32fa645cce3073f351c67384870942128c1cf4c5ba482343a5a1c02304650efe1df8cd884f32d0c13d82791e3a33b2615c3c91d892f361e38ec496871d8c66d4a2f802244da4c3c04d00e1205e6a384ad19cd1d8e1df835d19b10efe6728d4719ce1d8c25083bf130e3d342a38211041e33a46718ca9098249f466f43bf8ec6261c16982df05a2077c2a28713102e07dc16683bf02d227fa40bc7630c52261c16f82d11a8e339c0ef85450a86151c40b8f1b02d20ca43778a2f144e28d4357871f0dba212c3c8825113b9205e1df8763930e0b8416982d103be1c2c2a287130a86151c62d80ff0d46345c7ad8329102e322c64c8c2b15720b349ee81f70ec61e441288bcc902f316c7a18b43007a09c4168898705c2351c6738ce51a2e32b425684a31dd6338c66e8f4d1e8e205a7adc2d10e160d8a7a6cce30982204a68bcd4719ce1c2c0dc83629687261c654820f1026351c6738c5b0946338c17082df05a2077c38585450e263394351816b23c9261e68b8c5b1a8e339c67689871026128c67182d10e1615143898ce50d4613043428b429e873bac66b4d17930e351c67384a105a2077c2a28f1d01fe05a46728ce31026053468b4f1d9a8e339c2578cbe9a2f13044da498785a21c4c0ef81f7059a261c78d8d4719ce316c37784a104e233946718cbf029a09d466b861b04d600742558cdd1a2e160c77e903919be19e47a14d17930e0b4438981df19ca05a438585450d4e4c1262dcced050632fa4c3c2d10e260efc3858ce50d460b4438981df03ee0b341df8d4719ce128c78e8ce319da1a1456d89871e8e316a4c3c3bf1dd6335c676828119b609c48a2830b19aa261c68b8cb09e8f077c2a3814702d649f466f8f43877a37c49df906c9e3b0efc7758271102f33a434480ff0162351c67384a305a21c4c0ef81f7059a338c6588cd7008206dc0788cad04d6051c0b5923d0ac6337482283d32466337c40b906c877f351c1df4cc38522261a655c27d215d329e65580390066329a655ccc3006232aa78dccd9197e09fc66d4f1799c6482465f4f098d0a1604003c2ab000d3bf62a285471dd13bc60a6908a9dd709dc6764ee98b2e0eda762c4c11be2479c8e44e6da41a3492733c03d0251393606290ec9c8f16642e14e1f9b1e286270cd24b0839380e931837894ab147452a4df189821cfa6f3ccd319d6337c66e8cb119c6339441f8ca1898232826f2cb690a3a2dba1cfc5430a8a0e7c9068ce29bc718343078dcb9b96338a6ebc5d10ba633842638cd49bab15142a18d09241a34b2686c5450a8634349068d3a9b97490466b4d8f89c613b462e4d739a12117c6834d6f8b4e18226a3c54919c934660928a3a9a2f08e46754d0385f246aa551cc81155214745514c818a3e14a4640439f997e0e7c6764c85809a013c4094c718a72192484645098a0a1422605c7110e12180c300864f0d45301ea248e3891d70a64a5f488b8e3a0cf42f4888a80330b9c475801927092ad639583628c9f193c31f83f69423284451584e1144d2846271925493e731342718a10931714e48bb49898c1e15f436a85d30c6e20cc7df9041241d261e0788f6e8cdb19b409e84d6930b160c34d9038849f093c38091049307442c87a950093031aec95c497f8cd21a8a4bece4d047239da4bdc2391dc9215e04a81f503e2215a3fdc1730ff525e6864811b004125de25583f292eb025446349718926135a4b7c22127c6442a4b6c095117125a62b981668a6b14d40bf906a80c3019403049678b7a16ec1fb49658e5248da4b1c871037d258649881be92bf106c2ee86f685130a248a4495d9d3e09f4733495b8e520d4480c495981ba00b2174c2e92259255e29c86f892ab03040de495383ae06f44a7c0bb018215ca4a6c49322c214bc9ae466d89aa450c336826a9297112c80f90310d86499c81785310382129c7ae47d58faa0e72248c0e9092125262b385990b2e01a401649458d761bca4a1c09b270d1a86357851d0eea1ffc40a41178e221c24350410d821a045a4a0c0bd01c901d601880748eef166ca3c42018eee0802002c00527cd191e0028646927f0014825493d800a530a01dc00500751036002840c8d7f001435f4413800a104a49dc005295d24e600294a8926b0014a694933800a40b2498c005223d24be002947c925b0014a444929800a43f2492c005293d248e00293f09243001496f491d800a4f2a48cc0051ba9245e0029342922b00146a348fb800a340a47bc005125123b600291a691d300148d448e5800a3212471c00522c5238600290fe91bb00148074871800a302a437c00522411e8e00290268ec300148234621800a40922f9c0051f6115ce0028fae8a0300147d9402d800a00b21fbc0050ae50bae6658082855f1884280849c834b00147ea85df2985046614188250ea6415a04ac3f7055e0bac0d28247012a0d6c2b8855f0ada159c43788e10be60b4416c82db10e223dc08c88b306be23ec47886b10bfa) (q (ReplayFast.packedGroup 6 0x131c36886610559131e03a8581099a00e41bf87c7104a01446f18636855b151c0ef927d00ea33542638dd50fae337a0fec1eb00ea1604266803906fe1f1c41287cb0eae1f04820842b00a2183c1df80e70862202415682590c6e07941ac81fd031e442443f92230f6d07863a881e08cc301d42c084cd00720dfc3e587570f821f8c3e380550b4e10ac0ef806b00a203a43068fdd21764b649f78119032621720f0c0750b02133401c837f0f824104314854703be015493e8051091219843eb86b30e6a0aa49378dd5098e078467f475180ea1604266803906fe1f2c3a685ef811e08e4059405580ea00e4674870b178e1f1440f8055098e0db403a857b19aa32c4675856f8c0e3faa02acce100ea00e4674870b178e1f1440f87c30e621f2c3ab857b17b2133407f836700a2351c67387510b6a015440981eb19d6375c2f7856f19ca33b427784a11e2d015602a875199d2181c675405580ea1c2c1bb81df0a8e117c02a8c6e8e2701d421c843706da32ea215c42b099a01d401c871306f51d1e6a38ce71a8a128469b47138a8e107c0e3470b80ea10dc675442b88561c2c33c87128e171f0c39884cd00ea1c2c6748bd920dd1c2e215870b0e271f2c3ab8075007203fc0288d4719ce33b42508f17028e33942a293048e1710ac3e5875700ea00e40288d4719ce33b4250869b19c6339468e8cd88d6733c42638cee8857014426680751bc64fbc33c86290a8a12246728ce3260a49040a3842a8cc301d431484cd00a2349c2448d252482341c30783bf09de4fba266c07503be15142a383b907760f348c78d26891301d407f837716d90bde2448661099901d667286b31a8e339c0ef8cdd0fa212b41f387510e8e113c03a870b0e26171c35187db1a8248e4276926105ed1f6e0ef9251098234a465a8cc51f7a33323e8c7510d66337403a870b0e26151c674869f0d020e0c62947518e8e33746a38ce70d6611240ef925100ea15142a38d2b1a9234d41e084c108be31341f38ce90c0e32223a3ccdd1a8e339c24f8ce28d671acc66e81df23ae1c2c03a87130d3e33a42a387470c0e352434091788e8f1acc66e81df23ae1c2c03a87130d3e33a492885450a8e4b3497a86811a5635243a38d35198e49346a084c11a791ace66e81df23ae33a45ec925100ea351c2a185470d6635146938d371a860da430686070e8e34bc2638cc7082a340465c85cb04722b0c40d92248e9f158c2ad85c28d5313845f543d385ea1a8a03ac07519b90e7e231845f0fb61f420efcd4719ce0e7c65f84af073e32fc6548ce507b6077c0288d4719ce33b46f18685095a503466e439f995233941ed8d4719ce03fc1e9839f094249046428cec873f32a40ef8ce5029e0f4c66e803101fe0f6c0288ce31e2e03a485d839f0e9e153c7a68cc887a732a40188ce507b6077c0a7805107a6338c68e87510d52477c68b47538872217a215c3bf19ad0db66a38ce70a86151c92d41df99ca32a466c875306da322c2158cab0ea6322c0ef8545130e28cc0a58cbe930f0f6c0288d4719ce289c6538ced197e12840a58f4d1e2e1d443548986944f351c67384ab19d910ae66c836d085613843a98c8b03be15142a384ef144e332c1c1847722ed332e3a98c8b00a2351c6738cab194e33b4250828f19c63c5c66b856b0e9d32ae14d8cec83bf077ca034c8b80a2351c67381df0a8a020c6658167095e33b21b6ccd90ea601446a38ce703be15141b680831996059c2568cd90ea601441b680830a8a332c7758cdc906f0fac2cb85c086db33641b6828d01fe378c1ed80511a8e339c256880f19ae337401991cf0aaa1f043f184e123910db66f18c8b0c5212e40288cbf19c600c40a580e91e2e1d3c3aa87e3106e0db491884c11955333e260948c9957337ca678ce8991718a46a38ce7094649041ae82a4990b335c65f8cdd02960efa40bc55b0b811d4e17a8752901f351c6738ce3094632fa3a9c6790ea61a6c1ed805119da378c4078cbf281a205c66e480f80a2077c2a380ff0296059c4f5847d13e11d4e1ed870b0e261a7c78e814b1a8e339c2508ce900a212ac66e8ce31e3a15ec85d42f780a215142a38be905ee27ca215c3db19b21d4c17c842b05ea01442a2876389c62faa3a9c05103be15145098167023e2fac3a2c4e1010510ae02882f513cd0f4e6a3849f19cd0efe2c08caa873f01448ef87410e8a1d4c3e58d1d06fe15fc667427987e6284a0f0d24119f501463b1805080eb351c2558ce680a333ac0f08ce500a233a46a38ce7095633741e9857b1e3a00e41bf87c5103e336c6eb8607086e17bc19c85f080a3339413c81e11a8e339c03a84ab0a8e014493e839f19c6337c6758cdd077a37c42bf803923fd09e61df805100ea203c1058cd280eb3c740f040519952339413c8ce907be07840288213190a351c67384af095632fc03a87450f9620e466e427983c20efc13c82711a8e339c0ef85450a86151c34d8cd7130a14e425784ab19d633940b38cdd22ee10ac2228ce1206232c20f0cced03c2336a105c05b243d0786645860d077e09e41388d4719ce0a1466b8cbf01e2343c66e858103c233a40588cb1036e4d5467281630d0232a48e78ceb0f8e1b5492241e19a1e33741428cbf04f2335c1df8ce51e861f043e68efd19a6166415a921f041600440f04f438b0209e466b83bf04e2) (ReplayFast.packedGroup 6 0x27ca074ccbd198a03a47208daf1d660f041cf40e986d60bf407485911d7a38f46d58fbd03d600d40488e910e660c443c18deb1ca9337e76b8e111d6a3b042c88eca99bb10ac0024cdb8a8a09aa286c0050a1a10aa029c05308f2014c2418c008a1b16141f385c30ac2171c00280e30036475c22b841d0a1a3366395854699af143466ac5dd0839334e35f8514999b0c741194ccb8ba20dac2be860d1fe23fba664c6bb0315331e7e690bd24191646a6585d101d20dac7218db11db2024401a860d0afa1642662cec11d7e3b2471f8eb1197f0f0426080e90c1a47a46f84cbd9c1a384470794cb1c1532ee22f8fd68d5313ac3544cb991d200b424e80bd195724e420480aa800b00fc1f380871956171c002859517d30be465a4005995616642c9856707ce00fc043927d23ae12c425284ab0b8e1a6c32481690ae600141b647859b4a3a1c0cc8e04801f10242884005817a02242b3841f08ae0014204905305fa003c5f480cd07823adc6d58ebb1c16395401a81990f0932de6d58ebb047239525f4c54903db39746d982391db9014e5f7847d17d1003e76b8eb51d96396c7218e111b620da402980e903da37ac01a800e996b1cac3514cb3a66a2e242708b84952f14a428e8a96996306140c0802c99570f9ca314ca98b0a0f9c9b594b08b8b525c03c85c4994f029c20d4c8b83f20b6c7e54c8591d20392637c13703c5316e2fe93d692bb460c1e5949a83132574703400581c202a42628005010e10ac0c4823097b32f6424194b12a792f66593847929622cea5e3c93b265d00661a0801896db124c9be4523892614b48d6422382e61c7419e852322b2435411145c58b0a0f9c2e24ac3827205a255fc06300be078a551c1d9205e3e643008472905b00cc21c882c94670c5c0f14a27807a1d5a4c3c6bd068a1bd24b1c4ef0e464ba47e7918291bb02940f1487f8cd64c2a438c6b1066a531a431c17d068606f2427c813170e2e042f38b8a90274aec62385ed18cd203e20c84170bba144a404c1e312621d5a3edc67502864b14a99802d11d206140f147d78e22167c3d483b280c301843e8c7d1029e052c70247d19aae05346a64061a7ea358a005c00b00c11dde00587768ee7002c4b141a5801606923b0c00b29251d5e0058fc68ea3002c975474780164bb238bc00b27151c4e00594fc8e17002ca4846d18016471a359c00b27251876005861c8c2b002c30a468780164e72330c00b293917be0058fe08b73002c85a4553801647ba2a3c00b248d151600591108a87002c7db44cd801645ba263c00b11b903de00580f68913002c43844318016444a215c00b206d0ff6005907e86ff002c821437780161d821b6c00b1fa90ab60058fc284b3002c7e242578016218a105c00b0e2d078e00581e283fb48d40b441e18016187476141df925a1a8a08cce710556390a073c00b03563f1a058c00b00c20eca03ac00b0bb6069202ac5790c6a32dc2dc400d957e2a8a005c5471a8e339c0ef807506ee002c00680ad016249f465f8cdf09460eec07340518d0a1552006ccb100ea00342bf8cea801b01d40068ce9079e002c38583790f8e20944078cbf00a2351c6738ce5095e33b430691da801b01d40ef854724fa00341dd8cde801b151c0ef927d06da01d4006805b0e16337c670837908be1f047e091ed244e3352006c54703be49f46698cdf06da01d43858ce106f23fcc231400b80ea0034266800b06da121c2a381df00aa49f41bb80e7a1ca379a005c075001610dc2108d32801701d4006854703be015493e84cd007201441bd87c10f961f343f18757001634bc6918d1d1be232946888cf104163422005c54703be015493e80e719be01d40068039099a0dec3e087e31f821f34260845f00164b62073c075007213341bd87c10f9a01542a381df24fa349c23190e519e9003608c854703be015493e84cd00ea00e40288d4719ce07840fe857f20921f043e68fc104ae039c2508d251a5a117c23185d100160ff46798259001a1cd468582b50e8e3bc468940e784ae01d401c84cd03fa41243e0811903c234d469e80e718b5095e03a8039099a07f482487cb0e9a04640f083f506da095c34385ef1979095e6a38ce70942338a0fec1191a8e339c6a484a11a75039e07381190a8e077c02a927d1a56117c26680510f9a41047e08463001633e40fe82568017154c2a8800a84b3039c2a381df00aa49f469284cd00a21f34820846304ae33cc0fec2a90e69078603a8d4719ce10dc21087131a921284696411980ea07f408c843708421c4c0f08dd483fb18a42444119823234340f0c0750b02133401c837f0f8e20943e587570f824104028860f077e039c404825927de18dc1fd84ef10e5046603a8581099a00e41bf87c11f82151c0ef805524fa15142a181e1023207f40f685d3055a10ac1b68cb2885715142a18dd523da35cc22f8e6c855b01d42c084cd00720dfc3e388250f82410402a85a708560d9c028860f077e039c21893ef0c6e1dcc38d81ff109d07f60f080750b02133401c837f0f8e20943e587570f8241040288d4703fa183c1df80e71012096431b81e522c9002e1fe800b073907f66e5811980ea1604266803906fe1f1c41287cb0eae1f043f180550b4e10ac0ef806b00a203a43068fdd281642ec08c92d927de0794368885c83c301543a881e103fa)))) (q (q (ReplayFast.packedGroup 6 0x11e4464428797ce31246188c4b050e305a12fc25f063d42ee9058e96a16b140426c50b18a62070a4a2c94503153d0e25a80f723010abe15784bc943b3d0c26f84ed14393d0e7a18a0e9a4b349410550a3866a21ca84fc041240d426e05385e2a12b2afc810508b81760304016508983f22d7283fc1ab21b141de314946ea0e31aec1054d7b81c635ea837c0c5278941b68bd8154a0d70444090802c928f358c4a38ed4a0ab415426f84ed1399360e6c183dd1ea141a66ac820f1c71419673d8e9b042a356205ac0370169415e73d8e3904223a6a6e5c70d1b953d26021844f0135373621b843f1b9936060c088ec878b36041ed83c51e9141564e384e31709412e05e8de6a08f0f341bc50458cba2e3a6bbd03d1aed410e24b932d005a102c1fb503984120fc281bd289279d0f061e683c11e4140d61fe8206a0671d145b3502f81aa035c471502da62a08248c350278eee34da44bc89712793d1e29884168a13082c30e85091e8d40964e484e3171d4066053802c98c715e43a14a97952e2a7428f8c62a02f2cac2948a4ca01f091c0e181c5007a24c272ec9390a2136ce6d982351cb9402e0eb80ab0be5235612388d503813fd605d80c11fc13fce04c8de69fe30c6c07c826e9fdf0c940c08cdb06413f862f9802d03c603e41674ca79272329a7efc125126937b62108dec9fbb1c7c85848e1818a4f2486c80e50aa623826a2d0d9207e35127eacb4509c626f2672c42b19c93f4681492d29f9f0fc49cf4d99923a4f22622cc4509c23122385c70b292e0fda01cc0391b313f2e01f94aa892f04f424b4d218ce234827e3c2111c751cdea1087369f8b0c9c1aa4fc380ca04e41db4fbd87ba3e027dbc02d1f67096407b84b89f6315841db4faf845e02947dd929a9f2b0c840c54d539aa608dc6ac4f89a73e3a5a7c0d4711cbd1d0e10987429ef7519c6db82351cc136fea81943a9b7b36f411b8dbe9ef31074283845a9b2b029c49c841c9b1b36547bc83dd1b1936561e183c51b293dd61e18cb69bcf379c49147e1886e1f848244f738896490a6c0cd810782360a7b4c38322ed3d867218eb508be3b027adc043070603227acc5010be638fa6a8c0e31aa13d361d4802c8baf13bc929445f8bae117a719ce4f046e39ea231ce33046e38e222fc09708be47442314f478bba1b227a1c4e318893c762b9802d04b205a278cd3b907b60f046ae4f17a00e12b422b4efd8bbe433a1ddc3bb07820f347504ef9a792059a778c033235e01c248dd4410866083c48d943e9dd70014a6a8ca89d87177c10547d988be48643ec84849b87370c9f44ebf9b4a08ec73d4ebb842a23f275bc22b1a021c5a592c9af09c62c92759c30b06da0dfc15143bf9eb23d1471483bf1e31361e77b8d8704263d5a758ceb1047608d47824eb19e3e08e477f4e91960226f41718b509cdb3b5410a8d629cab5024a0d823b0d150abe15784b89c7f165433b4cdf8a3a337a718c6150a8a0a92165c66f059538ae337909e9c1f03a44da4497892e135a706c3e124ce4eb2362c6c50d82259a705c383097137ae2a3901a9bcf01040b64de38e421a3a6ebc58127da3b924a1c04112852aee04f85e291c3035447042238bd2088a318c6310a52147455d4dd58e221c24351448f87aa123a6e5c5e3127536ae08a802c98f331e43cf91c887773a9c1dd8eb499f333e438b4933817624ca6a1c5df1a85364e07a8cda88531b1c2144d75a4d24bfc75c4d739a5e19826a6c72b2a19352635980c89a8f06040f180f5064d340600d8d009a8b002c1db4d438626433a6a0c40508e1244e0f489129a7b1cac330487f8e5621fa69dc38307d934de00583b49a6b2afc1024d338e1a0c3c1674d2f8e1a0c3c16545238a462d02696d381028934ae39386609a5314a48634d2787fa0832336d0010cd9349688a867107ed348e70893371db134861d385a484cb099419386c507ed342e2b08d0a829305246a7814d1b2534767c68f889a2f1ddc1d9466f8ce619bc1fb4d138ad209ba688c93d261d343e2ee820a83531784118864f0351343688a90849a1715a433b43118622062a684c6930d32082a683cd631daa0f5c7534d018046051267fceaf0d023aaa67dc5451f4533e618881e299eb0f746ba487d99e21c3443e4cf3813a22941154149829e0524718409b81364cf2678c64b19df1c9c3794ced841a24c42f981e299d724c40e04ce999d2356c1ee8eaa99d30f3c1e88d6699cf06cc0f1448f8296123c81a807699cb05140f14ce38c8a0a9a670ce9b07ae35622dbc57b0b6e546a3a1c04d0b1a1d0a66ec2831d3d132e06f81e28993200c3ff87ef0fea132426586ff19b9337e357881510061ffc3f787f5099633760e684fa998b41a48f947859cfe1e147428e83078e34824f9c46904d204ec4f94cc18c421bc265fc57302d132f6aa080828f07029c0f145139272144a3aac4830f051d2e1418ed8816f00d43aa874b016d322e07a814493e721ac16685950b7d1e0e23c8c228e671a1466046a98a02135a2e2c0bd0059164649d84d48a1b1aa404141df927a077a1cfc65f191503a626f84e3135d016e395820a800b0f9c93e80050092016c28684ab093e12b48eb844f089201642e28cdd0a5a007400d853b0316337c074839f0b2238ac77c8f81197e3dca2c8d4cb1d750e7e93e83e71ef63dd41e0845f00f6) (ReplayFast.packedGroup 6 0x2f6297cc72b0d4d4bde2c185c30b2e3c62977d4d9040a08241038141292d4bb61ed8d5698d331a47428c69227d47ce6ab83df1d1134769fc8e8498d331a468e908da3e60dbc4e882e11381347663491ff1a3a0dbc69889e71f07120c4f84d3186de171c1708a17147a16c476a4d1d98d23474278c4f11651347663485c723fe34747488d31211a558c394820b0d764bac4dd89b9131a26dc2d6851f1f054bae24191149a3b4b844dd89b90bd23472970d11525bb17a476b4c6998d24b747424cd999b2170a96fc4df170a27b296ecc69227d4b662c292cf8b2e170a962c9af05aa2c1294ac2d5161527fe16f82d313f2137c4ff4c69aaea37549448c69258e4a52944c72b0cc24a2495ed2bd05be0b4c4e152bd934a0b5456552959baa55d494a872b0cc249bc95c8ed711364aee0378d62a573120c57e52958d4a3754aba8ed70e56198483c919110cb21946b15191a52a0b548c85295961e17a45894c6998d249d65c2905498d355d46ea86a5258e31a439586a30cc219a49379079242649d4a1f85e91136139c6044c698d4a1d3c6ea957518d24b1c39586a30cc2151c33490790b86161494a82df05a650fc951ca010bd2281294acb25097a12cc079849d2546409c947528993822b24943c2d916b949be5e889e705b22bca634cab50b8e4a1c9378e85206e4fe483283391aae544440c8c6900de2902943c5c723fe4a147c58082a50b3a5c1408ed8a4eb13b44d4526f8b8e32f42d98f34a4d348241365263a55a49d2663ccc72a0646328ffca1327f232f4a6c87bb86de0b848ff433f99b6400407884b6816f02dc3dd833e9bff367c0cb8dfea4c31b14190524d88723d1234cc6990c2a493265dd321144d00260048cbaa4bb116c22a850519a9491e92383b4a4ab147451b4f91a3ce04145404f419e820f347c850199dae49546d84de1832e38426edc3331fb910f6a68843d1eda10fc6ed42638852098c20a870f296121066f084372761098e193826320311df67d9889e8437086c2d7877d1082378a92dc47d18d5495611d8e96a4a73b2c3098e70a4a31a7c30e8966a49f17f4a194f7b824a24d27b3cf671ef549363648d08a4973abc13d8e68831355140c44ded887237b27ebc0371fad491e8298776848302bc12052458746100c1fb524188f22e6a91fc0c9213e4a1291ec6e70a8d09960c08264a473032404c81c6a46f03246808d48a46b194425e41b18362078a7ffc4c11ffd48ce904914ca16f155c85b519b8106466c0418aef05ba26a2918d28b05b22dea915c4771735489e904802c9a4334843105223880e062a90fcddf1361271e0bf89c6a22f445c7315219a33e24f28cdc2e52335271e29881be89e32bcc17189ae89cb271c27292dd13a1139627284f113992e265678b890b5e2e1a90ac4e31741484e4f884e31809484668784148ec71d8c4f3520fa75e482607c80f503c516ce04185b315e616bc5f745b38b6651d2623cc4727ee2ccc2d68b34a40f343c20d51ff85a6280a8fec36f05aa2c428f9cadb252a26922eec5d90bba0dfca70516f8d4a37548b750718e5241c28f7d3670c29343e2ec8d0e9a2317643018d10a2bf14b48af51e9a8ba120c59951e7a85e4dc423c8a28a3cb514ca5851e3922a52c2621d45b18852fd65fa847d17f543160ab81e921892bde57b847d15f9300623b8c00a3bf3f2c00251dba31e47748ebc6030f5147463308d26a38f459c82a51b7970246be2418b92a3531c443d4951ca34f03c497047db8fb607d498a519f8bbe176c684519b85b6278a5c2c72b12fd271e5c289c709d22e228cac48108ee507a716c92d27a137ce6f981971c59153618b920504dd067636b819d0a99461e2b085590b8546061519171a662227a508ca11259919ce33986750cde100c1db516f87ca52c201cc0370071459e1c19024a2cb1c34382869ea2b34564118516388e61c443878627122902de0cb80b6a2b352ec26251578dbe4f928a9d50308a9205e2b18816a29324b4313513f8a923a1a508c47d142144de5218add21462b32624c91508e5311e5908c490b5e311a54fcaa508fa2a7a896caa50b5e2a9a893d05307f9448699591429fd354ac5d64ca997262b442d78b9496bf2d9c27189c0905b297c5b7833516bd16de1e785b687a30f44416456f8aee15ba3a9c3d10ea5262613d8988926b091c49a4c81a6e64a1a5b6c5271901254e1238952928303544a04243867a090a312c5690c491b0e0f38fe8830f1b0c5b6400599520012083c61b020d003e0c3800e930f1ca44c34985851e26127f8c6231fe1447e1f294b6827b04f49d346d98e3a1b62441c883277944561b7952ca2274dfc8a140b58af602d2888c35926113df633a92c491ef091c47b48e5a69e2392437c24710dd21ce5ff8bdf10e629ea7b5cb9509c22e3a6fbcf7d1ed610e46fb510fa65a4a4a798c43708423cc27b0cf611cb5441e15191d9097143fe05080a50bdd43f625c84bd0a6212727bccf7908a943d622a841d21e714b422d48bb854622ec15350db82e2456a739c27b1ce51e7e908879f294d0b2e16581f1058d43562b0801b2041140e2a08503097124a69a7892899a7145c24f8cd291074ecc27784eb110535e60828d9a98974c1499784d907524af2464c8c91bcd30c6276806f1af1305e12388e890b3008c0c288588e171c2c50948c99186)) (q (ReplayFast.packedGroup 6 0x1b36240921482631b344e789d3139a270c09885a7137e41e44f146cd8b4e138c8bd9215174a2ddc392835916b241e42fe81f910623bcc15986cd2281278e38e85fd03f220c497d86cd1de524be48a87a8806300c481a463b9d7610ca018cbbb0c9218ec018815b0b762eec49789e305b22f545eb873d0c922f6c2f4943e925f18ec5dd869102b616ec2de872b11565364909892f0c7a19240ef889b287e27cc1b68915146f11f44f549f391561b145f0492f8062053c0ad8bbb115624bc38788db0c36259c2ed8433156a330c030492f91561a442dd85bd0e560db436281df00ea10cc323c0df1bfa2f84919463b977600c416982df0c7619244f9463b80620b7c5dd869102b616ec4558a370c7624bc32388db156a0d1497e8be1027621aa51bc8ab02b616f451b870f11b6186c4b389150bb631a451f88ab156a4b4465e886b287e246c2f6891d144132f655f90de98d330ac618c47d145930ae19c85e9287e3a7486f92d1157d28de348815b0b7a22ac31485bb06da1aac36286bf185628fc5048a3706721c7c0bb851d0dba212c3d7910513bd30ae0ad85bd0e5622ac2dd81df185617ac2f48a25156a23841aa4c2ba87e2f8686f801d1bf92eee39580312aea375435186610cd22eec9098bd517c231c4604c48113d12f86395866113c7226c4f14bd585b2138c5ea4bbb8e56198416982df14022eec2408c7113f52eee169872b0cc20b7c4f9ca01140a17a44f1d079287d00c64f18649006227cc5dbc89b1d1527ce4f989e29527437c9b08abf0c364b424f6c4a507e5278e01895751baa1a942d3872b0d46198432d866924262edc4f189ed02622eec55a834513aa2a4c4f24bbb8e4a226c41889d4976f1a9439586a30cd2484c32d95751baa19842d384e317aa04b45dd8c09156a0d145db8a9317c12eee096872509c617a44188bb69527088492748318bfa07e4304883105651cf67d592c900f100c681a8031067f0254549815b1d1616ec34b86911aae0ee449e8d0f1d0215242128e87095639f41f5873b041207ee0268e3680631a9404a815b0b7616f46ea957515261cac55a8661041641e4334892d1c6e172c0fd8d57009a3a341dc833f1c0a00c413e80711cca1cf466d90010f9a469c7418df107c239fa0fdc1ff03f6275a549c9f30d4a02543e8815b0b7616f46ea95750e562ad4330820b20f219a44968e370b96138c19f81ff03f62eea19fc1eb1d1a355c19f84ad094639f474183670b02417c8e7433f9aae0cfc7328a9307c2129c60dce7f18563a0a549c4b307d603cc7b78d4493e70c543e8476381be035455a94412722350c1b643158a9212bc743415b82b631a40ad831515921d8c95e872b29ce19ac97f86a28ec72b3c4d284ed1d090c560ad876313822d84618831505b255d46ea872b0cc22d723b1c76302b63a1418a92bd019f1cac067476382b6415433489f3196a193425093310fee4b3ca0a415b8ec6306c54993f902b6171c65e8f8b137532f660d876325d613c260dc7631a3a2a4e0ad8763152632f47428083197a171c7c54a938ec62a4c6988e8495271d8c54991ff25d92a4e3b1815b1526285c27885c72a212a4e3b18a1313e6171c4ffc7d1282a128c998415b8ec6056c9fc89ff23e63a124ffd3f909e23a120adc76313e627fc0ad8cbd1c8d056e1b782e105a6280c698815b142527fe3b189f31d0a284c25093310b8e50523b1c76313fe2a4c95c4bc38a722bd2549c9ff0ec64c6c5498bc30ec627fc6ea957505aa1cac330931c93ff2a4c3b189ff18364aec7c14c1b89da4b7a4ffca931baa55d43b18bc313e6306c3a58d631c22083c25184ad1c8627fc9474c1b8e56082c33092f695271d8c4f984ab256927fe9988a928ec72f0c39589ff29ce19ac3b186a293ff49bc96282d305be27e23b1cbc30ec62bcc4d782d5160a160c9b5874f0b860db42cc93088ec71d8c7238bc28ec72f0c39587632aea375435186610cd249bc4ff8b248ec72f0c4f9876318362c944d782d502b62c1260dc31517851d8e937815b0ec52f0e5e18e8480b719a402d4bc3a6162f0c592866923562cac4958b26978727cc5e18a151d1624ac2f58a190a72283a5e1d0c10d4a3754aba84e30e561a8c3308669183641e48018bc2a1834cac81a4c69a06e423474249f393e631a499a90c123fe391c8f9d2eb2635430699a90c123e650d299ac9f3266a13c6278836f142e0b844f3533598d227cc8608e8514264fe465e9415266212a40308a1705c244fa998cfdb1f56135426b85a1259143062e389f393e64302995ce850b06170c9959325266228542f4864914314cc63e893310b2e12a43fb533189c631642f486491b1d4cae593864912562caa985d2ed1d0927ce634831513e54bde33489fe862b391c97b872b206a160c348936b062a082c9859542862b025455a872b0b061a449b5874f0b864c9410585990b2e1b9c6a18315109e246c06f84cb017a030c6248d990a0227fc0294e479ac608541078ed51c86160c72353258b06170c2cc943ea5ef4bdc81ad41520ce1caca73903493e731a49928af3135e1cac55a82d5160a539c335858326d61d3c2e1820b0b3227ca992d32525714c9e3248b00a64b31a497f931b05aa539c98ec483161d4c6e24189b8a617160c2e185990e9e4af4984cab513e7416c18789f2a5ff160c9b585c30b2e) (q (ReplayFast.packedGroup 6 0x17ac2f290df1c6e013442f8e7d0b0a3da425383e10b2124ae91e901c90730e0474281a502b63a2c49585eb09c2289451a838308fa0fac1d08a2c87033a140d2803110720e024e6c539227d20e6ab189a1066e39ec1a28a0b13c208842408e4f14461f8e4a0822a870324ac52041a589de069212bc0df04ad06963e88839034a01d46ab806d09c6190425784b109523a2c73e8e830bd60e043e087e32392399468280f125fa53b20d2c8392ac6069441c49258706448a0d2ca2f00ea00c40ad87291d1606942f5917729b22f246108205200520e62778838923b17a4712483989c600c40ad8e8b125645d464e8c8724921e7e23e8c9680eb00c403a891d2a6a20e44928729139a1e7c19483628f3f558c52389a901060b7474b8d6327ea0d1437784a91a0a3b4c7658e710a3e1e7a4e6d563148e27341948331243a2bc24e6d563148e26a474b872901061c8c1a28af11772377c29c89cd1da5278e1a28af0939b147c2238afa924b2734a9a47018bd207a439185290eb20cf49898fdd100a1a0c38093d4907300c448e864700ea056c49289bb139a558c4c68337107253644da89e304ea3a5c73883450dde27cc4d649e393c638424f9c5652aa226da4f1c98d077212a432084af0962278c6b18ecb1da63a9c738851f0a4e00cc93249e381e2341497e91ad20a23d3a41cd5630e9620e24e6d2dd1d212496018891d00ea0b8c0ad89252ac6296419b8105139a12041dc8e971c220d1437784a9096234147698ed71d963a9c738851f0bca380a4e6c2e32ac6296408288399db209dc9428e111ce20d1441c4925a5c23a4248ec0751d09216e3038f369073346c656881707160fca39ec34523a501d603a803102b60a24378d1030d5b1204a93407580620cfc982807529b2191e32389bb05ae26aa323c2e323f90cfe04184ef135101d60ad803100ea1ca419f901d06ef151c3738362867f01d43949563034a549c2408289aa2e2d320d2c53907061bc437c84b326b603cc7b781292882004c8ae4075a172069427789b9137a18bc03a41a5969a04c64958b5080eb17a479e403180ea54bc833813100624a247424031826201d401881a515fa26a4352872b0d4e199c993872b0bd20a241948ab4851307a445e86292622216c294851d15ea291c57d914b0c9a077a0d2c0750d4a19240d2813100ea00c4a73873c834b04c403a86a50062056c32481a51e6d04c603a8031026226a42718d4d15f104c60188075026235342204131806201d4352864902621934352952f0e56539ca8686a70c2a2732098c0750d4a193409841a5a206498a098c0750d4a54bc018872b2a1a1a9c30a88cb125a27cc03a86a50e5654340188fd529ce138c5a085e91e7635f40a58e251f3e12a42588f151e663cac8e486ad107101d6018815b0b7a16ec19f8075026222f41448691034a0ddc4928af6851355d457e87250e560694ab18a47258e1bcc1a28af117722f0a0d2cafd25ba2c02098c28900ea0cfc01889e30c92056c018833f00ea0a244f1813113724b744de41318d2216ec39e934f02620db40d286c5127a191ca1d41318d224d3c2dd870f11b6186c4b385db2876037c55a81312542330c48e92630291278e39595751baa4a1435186610e7a558c1a287611a4628bca478119161e29245818725177231c4583473da3223b5a144ce8500eb01d419f815b0b7616f4018872b051222f44d48afd09c6053c57c866903be04f48d5856929b22c0439e8aef04d617a46b882ab1ad90a26395807502b616f401882890c92278a144c075067e056c2dd85bd00622a4c5ac828913712d660a784e316ee53645ac8b4096ef46446b44b59829e55ac7ea4a938e56278eaba8dd50d4619843328669139b232c49689f305aa138c5854075867e00c44e6807515fa19244958b0080eb2734324803100ea26e419f8763925626f2144c86d0c7a278c49e4075939a192427189cd067e056c2dd8031051223445a0893d027a01d4a208ab51ede0182144c9cd02b616f4314833f0b7600c43b194d91526235c5898d5702960a241b6891708fa2cfa144c8d70b7616f436286bf163e2d2c1958288952717a46be814b1c4a12bc2a48f388ec7232c7ea893d067217a403a8f1f1afa51040a58e25008206d43b18756939b056c2de80310e561a8c3328669119624b44e689f39372278e240847d136226cc201892e939b1cac35180310cd22734638941d09c612045a049878a32261a4e6c72b1aae052c0ad85bd0d4600c433488cb125a199419f8fd509c62d042f4847d1672104455a892f207e100c84f8e24867f056c0188ac9134a07a44e692bd0e5619ac35189e30c921cac33586a30c522b2445c8add13e6236c30d833f12cd27ce45c85bb0b7a1aac36286bf159a2b5c197935693c7536422049cd9d0a00c40ad88b90b7616f422086690e561a8c0ef863d067f343c56c88b90b7a24bca1b4031a06a00c47428865067e41e2418ce5b046e3a5a19fc15b0b7600c43358e850e561a8c43281318cd62a4c55a403182b600c4a0a912f29ce00c6018813110624af494389c082630cfc09848aba492464a418c1310d221cac0ad85bb006222aca6c863d127a343c41889cf115616f449791929063138c90a88ab0b7a24bc366c47d173104c639580312aea375435192890cc2196c334813118e240943668481139d) (ReplayFast.packedGroup 6 0x3e8410582c519f1016e02d87d0862b1cac330822da41209ba0d1c38b07063fec89f405b862a03a402d86390062045409394dd0b8e13bc74581a329c60a241168ebf080f02f4203422d868213b4277863929c23a2ca718291045a0454092812729ba171c05e83eb227e00b429688698316002a3b1c20907d5101e01683eb07520e945084289a8d217a464341a380b6205c1c0840680b700c432881a31baa55d414484e309da3a2c02d86ad98ba17a462c422d84e25104356834104591ab69f68762834718e414480e90062068c55a4311813a03220d1c115024a049c14886ad0de2042e08a8125024e07cc0d1852d0216027401683eb00ca0c44265410b8682042a3b1cd7706f21f1c74691c51cc9068e0f981a28de316f46ea9575288202540d184a31ffa178c3b141a383461142356ce8b024e16ec2de84e304461ab43784763a292259a378c72b06821a8c11886691f2e31dc2f48c7a8d5b027491f42239baa55d4a208095247e027c2f182228c7312b489f4633894e0e0c2f0d3311425153e2539331041212661f88a12870f0e1c0618046891f01046d5440780620a9c15080f10df2128c01882a10df23a2c2038fdb243a09ba203d2cd0bd6262a1c0c34f00610a2601886512aea0d3c67841a3870612cc1f5845b013e00b41d483a50346386424c896684fb18e42a7863284471cac0ef41a38ad2101c2f0849d28823ff42594131913e469c15140e9826203a414486f127f104c60748289260a4fe40188131137609f434282230d5a19541c1853903464a7c4c689b70a3e3b7a111c9bb0d0a0a2498293f9137a088c1c086ac844726f4a6e94e10b06170449d8597210e13548b981d7090e128425489b71476088c4c643818706107c2f487251b2e068c94f8f71131a26dc0f3833d091e21a213ec13101d20a2498293f900620e043568655070614e40d1929f131a09f44db438181d204c43b18288826303a4144930527f200c42778131029e0e043568655070614e40d1929f14b22d2428f8d64870355ac5a8413189de03a4144930527f200c409886ad0caa0e0c29c81a3253e29645a4827d8a3e3a1a074c031070209f407488c700620e0413e88aa870326e432884e3125509f6018827d27a219a46388481283909f613e92ad070227bc4f6427d806209f41c189ca84fb0e04271814f029a00c41c183eb123a492413e8b450bd2353a4f7c14f1ad10e060188c5700620e0407488ab118f22544da48ab89da2254592438191560e041f088c693db12044d848c78062231c24088d1107211dc59d48c79666231c41c8b2c870322ac1f5838113da12044dc49ed87d6138c2408b410742071a1c0cb3307025072455c383006222ac4dc89cb9396273623e89b293970fac636827d131a194491a85390a5a12e44de89b7090e088a455c8ab0296355a455c4e3006222ac328891d12572e145a0491d8ca211f45c28b3891570fac924827d168248d429c891d168909f692488cb04f9225633488778ca232d241ccc0b29610e061d08b2c84fb302c3d483a5080a056e0938daa80eb3da41f54031806201d48468e85006201d413e89cf0702056a3a5c47d07d60e844e54381a52622ac24093e484fb00c403a908d070200c403a908d1d0a09f4018807502b613bc881883884fb00c403a908d04fa0e067f48e8484fb00c403a908d1d0a00c403a929302b642343a594dd29c213bc1c0827d107312045ca438189de42345d883812662124c5d4851d0fa2128c7434381a87e179c5ca9249213909f613e83808e9720e456d41a5a962512a03ac031034a020c03a874b13e216bc0ad8877233624ac44a82eb1da924ae04189f10e4224ac43290910b063b5c44d85eb0e52558c4f48981132627bc0f3851f02e6223c40087651dea03fc29c935a9257466c4f882eb112b515451b4877834a1d2c4f8815b10ee440c60448779d0a00c4a7081a50e9627c40ad82eb176e21dc1c08c0890ef27c443b827d181120e62778e848e9701d4018836f1d0a00c40d284ef01050e061c192490a7212d44928451092602f420e427d8706492429c892511c2114405e80c3145e365489d841c834b01d401881a504fa0dbc1708a3c84fb069401880751d0a4b340ad8381147a09f4a0a951113da4cc213ec03100ea069474292cd070220e4a70874b04f920e651e8a3f0c5e3a3485c94152662128424992551d0d0e0674284ef07011d2eab1881904ae0d148679440870301840d280311d0a4b341c089cd28d21d2c29e8fad1d0e146c64f474b84ae2b040578da487030694018807500c23a14966815b19460e044ff91031d0e1494a3443818062069465183391cf63a14966815b29c242e47458e8d0bda1b4ca348e87070649240dc8257128243d20d2c075034a0b84018836f0702358c43282151daa205c84885831dae3b64942874b0bd209dc7088a411ce20d1468d4381806201d40d282e106de0b4c501889502b60e04ab18819068a53642408a2313163da44a089251b32114406f825709963d0c25a915f2899179623e8a2a870300c403a81a506de0b840ad8a410702164681c9414870317a440b90b91dca09dc6158e76834b01d474281a500620e042d78e891072558c2c8827d9c0a205ca70872910320d14867944101be49a4732827d12563a322c8c03129c201d404a8d571d0a056c1dc8a2f1d16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d1c84894dd29c2171ca1f805b051234e4a7a83530bd206a414f80610632082c394836a83530d240f740758b0617042cb85952122205ca7085c7052650fc1648353069e0d041af85eb0a8e1b248b98074824f011ca6e85c7005e03a401881a9062a50fc09382a7069207bc144c463041e354a093c0e903520c54a1f8047102e171c0188341024e0a2496b88b1259a17ac8bb8f6923010a2615188bb04de03d42654127808e00c407481a929ba205c14492d7024e4b32144c0e9005e06a418a8349006204540208047069e50fca6e85c706a617ac2f48407144a13bc1444349895a0d2218ac0e9005e06a418a805a86d74a8c16d8a4086a70d4c27782d918590d4e51e82db14010c5601880e9008e53840d48341219e246a163c66f0591049e96b8291024e50fc16482c70bd63d644a091768353011c0d4427d9aa635a20d4d0910b0a068e3b185c6808f2ad4023802f01d200c432895751baa068c151834101be06a202fc2a31baa55d41a9805f00c6132c18681a9870a0c520d1c1a3068247320d1c2912aea37540a7905b287e06d4020872b069e1a8c3328669246e068c0d4827d09be28c42f48a34835313b427186ac834702544b385e3089a0d220a7c29111b641e2023c0471569016ea1f90690476352c1078d9e808f00c432880e9005e011c02d8031029e19e4aba8dd503521d3c8c390ad256e068c1858314835303a4017804700b600c40a781f30cf20ee42dd81a3052206a422a414f80621944aba85850706336202dc04706d600bc0188651287a10cc1ea814f0cf209c41c091cf0f8e016ca0687f30522182c27984bf02610dae0748585299a246a023c0e90062011c6ea85930b060a4c31f836b03e6176c1fb436b8b261c4448d936120f1011e01780e900620dac02391870c6607cc378864b264a193c4098597251d1bc601880e9005e0dac0238633230e4c5c074802f0cf200c495b81a28c6750f421983d5029e4afc5074047806203a4017836b077216ec02381f30c660db42ef864e8c6707cc33c81a3052206a4455943f00c236b451085e9069e28920d1c2711156068c1c8c20f207a38d4a0b8e4a808f16f42dd86790866246c0a780950ca210cca1e83b904e20e048e7940d0f8e182c3f983f700b613cc14884bf008e0fac7d58067214a0974208802c80b70e04a1e940d0c1e25f402d43819b7225ec731436b8b0a0dac8c385c3200e19441c885990546004c916891a86d70f841b5950308da22ac1a480d1095a1f421b5c433029e52c406843498a9235941078e4480e300cc03841a39ab6352c6b594431aa9016e6dc8da9282e368a017c0e90062016c0d18633005e0e0474586f11e5a0fbc744834910fa0daa378c209282915fe2bd857f1e7518ce01785830c66171c2e0859707020faa319c02f0afb1944018402f834600bc153803086d728542d78a168347068c02d803106d60e047458d571cfa0f541f98a150bd2195450c4381895644fa1b5c1a300b60e04352836b1aad0e060d186a501d2505481c8a132662127c89f41a3805e00c41c081a30afa53841a08d388b53160c2e0457d813a4e444518eb32399068e017805b01d200c413881a30afa171c1dc85a9287e35dc2bf8633052638148578e648c6703a42d4943f0afa205c0d1802f00620a8c1a084b9220e03f496b92cd113e17ac8bb45a98afa171c0d187628afb068c01780310ca20a8caba8dd50e560d0425c866123b10d4e39591d083470e0402d858506a6171c9a381a3070602640684353870216140748095006244fc25581bb089e3d24a56957506a64e821c2c72b0a890d4e6ea957506a638b493385e28703016c0748031288222aca1f8da51aae38dc02683811aee15fc22283d510bd0e060748095005e3e3c02d80310b0a0e042e394e1102e53548568c49142203449e4838487030e04325863f0692259c2aac5db0bbe0db21c0c6790b0a381413882a32aea3754aa48e8d046215f48558e8323b234ac96b886b069248340eb85bb19a5088e7588dbd1b9100be111802f01d250541c090650c663a2a1c0c02f01d25054111805b00620a746ab854f06d739f41ea83f32a22285a111c02f18ae00c2017c031005e171ca6e8223021618e41b581ef822a0274020802d080e07ba1b5c2231c663a2a111c0310446045401786390082171ca6e805b069e101c0da909f1286027c265913f0946150469f80d0844700c414e805b01d25104455943f1b4a355c7468e370afa013431c87531aed00be0178ab483df250c2a9806507d5042e75f8e8a805f00c4017863903de042c8c387be821706d4020809d01920a7408541ef8c7200bc0da804103de00c414e829100b603a46ab811504463a2c73e83d504f9088e2de85bb0de2088a017c1ef00620a74148867900b603a41389441115650fc6d28d571d1a3994017860f06920ee431c85551aed0d26976827d942a17a450c41ef80620a746ea9575052219e4365835306924b1c9e88d2b0cd2128c0f7804118e248da0f7c271288222ac1188da51aae3a347328e811d0638dc017827d03de0dac04880eb009a16a202dc7d1006203a402d8c57282a3a2c1c090650c673afc11b8e4f0f7e08242b08fcf040d0e06074805b1d1600c42768c57282a13bc138829d0522355c036838129c60a243198e7d1d1a49cc73248ab86820d7c6a191e126ee) (ReplayFast.packedGroup 6 0xddc6ae8d611abe3ffc6b240319aae017c71b4007a91e50fc40b94e10772051c098811f04d6001c865891b06a6016a003c03127da0ddc6a88d5b1ad635543428277000d0dde1078e4b1c6a1a1413b808282630ee40988d7686a7350c1af81fb8416151c3024131a87e10dc6ab81fb0e75017e60d8e64806342e480e872906ed00be018805f18ae00bc1a98adb07aa00bc4d28ad90e4a017c0188131251600645668357284e2b7456394d90d6217f456a865d101a1fbc979839307e104c60988e8486a704c402f82788263017c0188c57005e4a4c02f944725de505202fc1310b8e017c017896d06a600c441c859707aa0ebc14a43d5959e0f462418ad886a70d4c2c294650b8616642cb829517b10d4e8c385c7005e00c40668d890b2e52d43278b84826300c409885bb06a60ebe3958ab520f219ac9b082930d450e168c989ce86a700bc02f829502622b642de835306d712045684353805e2b64392896d0062521c521944b18161ea41fa8403080238b456b8add111e449486b413182620d261508762834b2e5417289c8826304c4017896d00be0a540178adb069216141f0934703490d260178ad9134a2b5439185a700620fac1c985970fd64a2ca25848111620e94568814f01862504016413182624bbc02f802f052a4b5c56d89a525163a1218ac0c30b89017e017803100be415444a903680bf017c017803107c20c5444a91c7070625b441c8481242a034218ac05f005e0e0c9f284811fd1052621f8da482632254018405f829200c4017805f0ca249d202fc149062a0fac0a485bd0b7600bc4b680310ca255d46ea8b851a7a017c39581df02621104812927b287d04c62b494870ca216ec87590f30262102c2018115156a0edc1a0886880bf19444b6948700be2ad41a092370082441a02fc5bb0b7a1cac0ef8569290e19446ea957507d604c40208115156a02f41a0805f005a178c911800a862b00c41f58fab0cd621da0a4c02f2526171c1f594471fd20524104802f25ae48c43a54149829200bc2e39447252653841f58dc10b2e0e849f285c121ea15d404482091aee36941e88d568293171c0178fe9288e4a4ca70896d00620fac2cb83a90b8215d42c181490ec650fc6bb8481208e4f943e087c51d1a393c7e0881f0bea1b4c743844d1d0211f48f64149813a34e4247954880c748c44e882db1385017e1a087e2805f018c0188c5700c600bc018814900ea083402f943a829305242c2806300621944aba8cd900c600c40178149069250ec0f9829507c220e418a43498292161403183492aea336403183491baa55d40a4804300621caca4386a30cc219a41c19236869315f4031429590ca3a120a7cd4507d505260178031052a01d4031814f1d0a1a943258279041a0a741f98d07135e2c9c59585e90291053e018829500ea00bca1d802f00620a5403a8063041a017e3289575029e017a14ac02f1d0a4ad46b18ea71dae10dc14a42a18b0a424211acdf51ea208d478741a3a5ae0ebc1d8859f059902c603285011915018e017806328764064018834127921c5a031c031005e068c13c8e850692509c031834d255202c41c192631dad02c659389af16522cac3808a4c80c7068c018802f04f23a141a480df041a0d8c04e822b0f7e018c3838be50ac2071c04e8247008609e41c180e91b2202c41d78317216a1294150434987e6341c59389af1652509c59584810e024c7c59041a3834616149a390910b8e53540178e8510ca52c418ac383038d068e0178e850b8e0ee46b18ea71dae10dc0d1829590ca4e5472140e981d226ba145c2d905ca307a13cce6d1d0908364188ed6824f437c1f840e9960a0b745944075a4da006486790d50455018e00c91cc80c3027c66a4047964a13b4707402f80ea00c403186550ca209e402380e9012a00bca0a8061024e419414f825b05160e14018865114260fcc32884ab071628ec10689308517423c34484e105164cc460184a1133a3b6a145c99b067a28d2093c04700ea00c4031865111d6284c966812707e501d602380e900ea5052144c90509a901d67d5803100c61944322865504f2011c074806124da0a241f78a132662125c24984a100ea419414f826f05160d4a03ac341069a01d2144c651094a4cc424c427980c600c414a82891fca011c32884b104f10a2602380e900c650540188fab0ca212c425483ef0bc1018e0188063054e011c074941501d200bc0238315051200c403182a104b6094c83286a5024a423c271834906d60e16104914286d72ae464e88f918790d26a138030862b1a143448ee28513011c074941500c600c41538fab005e011c352806301d200c483282a101e249b41a483ef14260a2499881250946124c18a8353933a1bea1a4c0470d4a153a18ac6b712c9018e02380e900c65052144c4ed09de0b6460f425d93f20b6c50b41ef84161ddc33b41a980360074a30800a80eb0d7c03a801b03162afa031c0470d4a00bc074803111560d0403182a303520b0412e81ef05120fcca6c8a1285131acc0f88043005a08360338fce83df00bc07480470c7506a61a991d9266212e4509812789023da2031c031008e0a440318fe51426153c1f9406386be3eac2a783ef25c6018a03ac20d20a6349a031cfab03e208142ce820700c615843854047806203a40178047024e01d42c185c10b2a)) (q (ReplayFast.packedGroup 6 0x1c3c69047c5a24e40823ddc7070cdd1dde0bf85108ea73e8c135813302cd1ade35b8e988e97081c69a8ff107f903ee07d944e8e8b35ac77182131c9509ee6b5827b1aa91cee5ff8a7b066a2f7a38cc71904d24d9c3b04719864a3fbc0ec93670055009e7658e5b1d82009c738470ba842546a37dc6811b691bc626d89710e1a3e5205bc197016d1b4e25c900103111ade7398ede8d5b3a5c76c827b1ce119be38687111a49193e74c8e070332369a323cde11b6118fe53f8c0f066a2f8a2f8d30f19b606222bec57d0be118e610383fd0d7a18e231dc5570ac2158c68d8e2a8c73081c1028d3507fa006c00e8cc88c6706b484143198bbe0c645a187128a2f1afc28b460b886e109479f45fb8c421bca260c0a111b900c6260803101060b6c5ae45f581e21b42031c0632501043618c810c8b8b05042e245e18cbe175a2e2c0dd2775080610092588b733b0c69c4591a2a650ea2becfe706f915d60ee900a8a9f294419e8b3e86d72b241b58b0089e702a487a44999bbe487c4f482e11445123e6458a3288d71c342d24445822606ac005802c880f0cf41998a4a87230cc46204377867a0ccc547427784ee1eec8cd41a5834a2b421b5c33d148d0b5e2948a5484ef191c8cd42278b622eb20d1cad915ba179c568416b972a2b4416d8b72821b177c36440c9964e17a4595405b87fa4252017d499034500ae904826a800f00bc880802f02da032400386a526763e7c45b906720b252e4395829d0d4e199c0158327021900aea5c8649053a0d540f9893d0452238a003c0c9000e00bc015896d15b2120c567836b02da250413b83f2805700bc57f80e5005e40340b590d102da00ac1a2914520b234d4814800705ae00bc0b680c9000e016c74292a9044e04c202dc02f02da032400392d300b60fcc20384b12a2105ae0178aff01ca00bc82c900d1a6a40a4015800702d60b5e4698b4d1bce120405e8b3482d700bc0b680c9000e05ac74292a902620a747cf82278962123c1f982d7160905ae0648007005e05b4969910307e6498c2588f8c82633e2c742402b82620324003802f20b20d8c40c8705064a00ac7e8816b15b6290c5678add159a4ccc19a8f5082d700bc0038376805700bc1b187090056091c7f990ca805704c4003802f02da03fc82c900d20520d8c40c816b0e321c14192802b044e0dde7e8820c844f0324003802f044e0832015cadb15b22b4c5218acb15ba2b342fd81e70cbe14a4991802a844f05b408f805b22d242dc2588fc307dd04c6017816b026a0d8c384813115fe089c0b64277808a248a113c24720c2238a098c007289600bc0b58135205240341238131000e05b480c810b023e238c02d89410889053e2408b34826302746f3410d8c920d52064c02f15fe039401780c902d604e40868aff02da41640a78131075e09dc2394131805e03240868e0d044e4f840984227800e00bc06480bd1bce22640b58139026604340b68aff048e0ca42b880ff06ee113420088cf093a12cc3148649044e235a1bbc45108e212bc6ea40c9805e2bfc072802f02d605b4064814f836a091c4a740c9805e22dc0b581391dd2001c06488c9017a490c947945c819300bc0b68041116e05ac09c8ee9021a16f41f590ef27c20324258872b06ed04362e394dd102e5384017816d15fe001c806902902d6096409a948f021a164c9a385750b0a053c30283eb08d60e44742811f04d61264260cadb15960b5c56444999dae046458785eb160d123e08c8aee8723171c1dc8147023e016c1c88445880e10ce59a84811699101e27082d716150e466ab8e7d1e624aba086c02f02d604d457f816d29ba001c072810d0082379c4a0923880d30d7c6a1820a80bf0ea4034405b8e8a2be2003c391005e4164806872b000e419c2dc9414800f0e4401794b9201a02540b680070b0a0114491811f023612c4256957517d24b1c332892d06aa08a442c4007805e001c0b5839103ba016c1d7805f01c909de2cb8d3680bf02546f380bd01322e0a02dc02f02d604d4806948f03ba40a404a8391000e4164a1f805b1236379c05e809f00be1ea423785931a6d017e7518c4280b7461c0b58135201a523c0b6943f04ee077439594b9205219e482c8147098e350ca8190cf262e409c2a38345251e170c35688130aea160c20f84590946016c02f8d5d0982358202dcd7700b6355a1d7cdd50b064daa1c8c02f20b2403469a9415000e171a14ace591b5e08e4767414f82d604e4825814e84f3547c0164007805e40340b58135000e09e413bd48f0529001e017816b026a001c39582772a5e419c8e8941484ef00bc00380950e5605ac09a816d0b7a09dc022892309620dde0ee95751baa1a8c49693c9098e2aea098c5bd026109de017816b000e02549e485bd005e04c60b581350b761cac8148de7026215a40ef4131813e24bc9b4405f841e0e4472582771c69016ea0c885e800f00bc8069059000e34d4a0a4007805e4034003902902da047c81980310c7200bc0b69029000e047c8069033006205ac09a948f12da238ca1f80891aee016c6d28445107e00dc5f8405b805e05b4814816b026a25b4471809f12823cc47b5403185c20b4c5bd40078b2200bc0b5813502660774814900d02da4164a478095102e38fc00383e1008a0394086892324ce12b44a084b1023e129c13585110062) (ReplayFast.packedGroup 6 0xdc625584b10866112c4a7844b06e210cc25584b10b0e475403d807f018a4d444b082990ac9112e17c844a8ae306146c0444b85e6112a287d0632ab6143c337444b86e2161c32c8495086612ac25284b10b0e42dc2df86590c2e15c4225807b00fe144c437850d2316265c76d486f9da62a5c24186308897161c32c857121d2112a1b8c4ab096221bc1b8494fa8ee03148da48b9812a50ec45c486f929e0d440bd905d01c621ba225c0e5236a010c05e896886e3112c1b8450f8ce249c402e84030fad112e21984ab094a12c42c386bb0bee143c0eb81d920ba23ec8ea8567080249c4811809517b10dc632a8649086612ac25284b10b0e272c39488f914f22a547698edb132e418caad91b30e1a1c44338805d0fae0f642258d0d17123b74a2f8370932f4e249698cb30b5e16c44cb8a9a952b16cc76d4a798866192432a88f9152a16cc0418ed509d62fb428f8a78952b195425884a5095610cc324864105da2a5455b8abf09be418c1ae9118956f03840154a9585da46cc3a98abf09bf137c27584e11529137e26f8c8f0a3e4e6a26fcc6109be326254acc4f1529272e2c38fd323aa3be2219c4b1010a059c09a813320ba12ac2c389cb086607048648299211615962b882f90cb110ce4e5856509620e0c25582f9010a417457782f3010a42dc85c9095284610ca4e5c4b1010a4174255894f0aca19543248083095612c4042905d094a17dc1c189cb156e1204553899717292ade5d689971581272e4e58c7e8acb0bcc2c384b1095602141c1838b0aca2f5c270867920ba46cc32c90b70ae240444b48ab7001a42e484a9423168212045974bd78cf2417417986590ae240444b48ab7001a3b4a2b2c4b1070612ac25286550c82159255bc0bb21911596042905d0bee19e48748c6f02ce04cc08391b305a2161c314894f0aca198c55b868d1086201c5eb93a51da52f5e552855d18f92ade33c92b309c24e946028ab71742265e19b835d1d311596042905d129e17dc2b28abf132e3b4a55fd20b2af1159604286792366159424083908acb021482e8167236615924a7c351038115963948085090211f49e4897506ba253c679907d12be15944978abf04192ac63ae87ef21ba2ac49794bc38a522b725ddd0cf1ecd27fe4ff8a428ec743943b14841908252525dbd0eb174b540c7b34ac5a41a331c7e6499ba0120ae4a5d459f8b3e0eda1c8c99b01050dde1bb839115892e6656b851d15b910369a0840c96ef37345bb4b8386620cf461c491fa836247c11b940888d71bcc23585fa96ef49346e8466da28619b25acc6ad1f4626da407d24b1d1d1bee37d8db88acb2e3c5c88b7d0aca2992288c80f0a2106b60d68128968714e425e4b3993fe0ce452d4b2d8d62376a327c3370c9d2c9619b832b14952846008801d142115ae3e084bf0ad52c862078fe08c77438431d91bc95df45445778c8696171fcc03c45a58e0e1692582c5250a4e296a57fd12126092bbe8a8852715892b4e87f88e2957f13846354abd8e1e1452496c7210e3a2b12213cded084d077e49686a70b76077a55dc3a31891028e0518c4895734b2c71d486b8aea21aa489c2e312252aa68b4827e9193516c464454d814a153254ec17f2161099601482648adf10fc2b74989846e262206ec0dd226926be33889ae95270d0c8394a8b868a4872544c5db215929fe0538cd694fb14642214a5f98964fe252ad0ad1f5d1cde3148736919b07c467647d585ba23321b4c3690fa929463888dca92bb1c8c4ae4a3789d24b6a4afc09f12bd28ce7b48a1294634e441404a199422241250bc08309de2702508c3a51245280e6d98e988fe7075c0ee87f293ff0cec19b8adc93f30cb456649f39262070a4f7cb6f0a52297a4f6c013195d27769c8820a8fc7048c089802c893b07040bc817f09390a1607892830fc6099a140c319041509a65238ac906622bc207cc26b04d203e483a427f850a09fc66e8e0684ff0a0413f8e16850b39ec74682851c0920de41b83f29397149c28d8abc9387482413349b79d2e4ce470849af874e13524cecd8307b20f6c6c24997932e2fe24cdc4e117ed265e28d852714f90ed6238846f0c060ed243bc877152a138c4cb498b83b2329c237497d87b24c02236c20908d9036e06d891508e1133e274865d025e3fb4267497ba34e45c24b8c1ad08552566a108eaf0af23aaa495cb3716622cbc5838b172a0e2bd2491c0db08e5247604c9504920b00b406d8d4091f30be42e348eb91d6233c4f048eb89de4eda311c2670c460c92362c6c5064523762708c0490e72d442948a5890d321a443948cf89c213bc4ee468d8e461a32464cc4309024ff215ac2b523e911b6237846d01ba503a463c1d9037922ee80084b891572a6c2708a9491470adc15c831b2b02078a44ad1b9112a2a2454e489586760cb461a487d9d2e1a0474f40558b1a015243ccc6708fa315243bc4ed09be266a439caa9065e2a2a434c33b065a30e2432d04d13792166391871f0e4a328a302c6050415036e06d8958907f1cec4394839a4b631da418d3c901ca40bc0b3481f8e1221e2409d2090e25080e12381c51f3a3e4c09191a3040620222d2c7090b49009e0138e968cc730a46168663193519be33784d8901b06bc0f1460587fa18123f9c0ab0a01109e7b284271bb91f8e311916c8637078c18d92688fa3))) (q (q (ReplayFast.packedGroup 6 0x54bc44b4327804208e407081e302663eec2f7835f00f6021403f80fb000a171c22b88c9076a058c2b9840f1e86224c37786e9126e4344813920d1aea0c9c28688411889115e07081e31f76021403f800508aa540c23890c308ae15ca238c5c7076235d406688fd288219f4a1d43cd8ae615b487a423981f6001a113c10f11d105860b0849a820f0f0c1e78dd31ebe08e47864021820e00820b0cb892666089a083c0fb020d00860b090d9010a058c2b8802106a9058e04a9405118500860ec90d902c2021403f807b0042171c8c38d03194e1c4423888c8804303ec3ad90d903ae076467c8161010a01ec07d80050042238c0538def188e23f48db4161a1b20214002912306aa1e142b8410783ae46fa07dc35d048e0f3426f808511f20be417682f300fe05840b1800501c223ec0f191bd0ae2041c38b80fb1ece0f645b0882d1e810f6685d83d90bef546474d450b9ece10f422d850b0ab503ee320865301f614e47b385f70b6637ec2ad45f7a57e142a1ecc3d9171103ee12384b501ee03ec22980db11910f3626f82f3010a0be41768163000a0d7436985b3048e12f425c88f902c203840f191bd0ae203ec38b84270ab614e433783751d3650b41e688948ab72d8c57a8bb517a607e4603450f96720daa26fc35d09bd142e5aa8b9314ca2e545b98b7d172217f4392865f065a204226fc24710610d1e2cb8d4485d322a4677426b8456433c00d8fb0846340fc46441fd82ce04dc312875283b7081c31c90b6820f0764904810682632a0419b80cc801f029c2858e18800b076c08d8231000a038c0b640058462076c8808085000a046c03f807b126a003c4bc81690a7604cc09b91d50ab6157c65f8131068e4c0a098c16903ba021403d813083b7199c0718667010a076c0fe8231001e047c15382a323aa156c174816902660d0413741fd8cce0384118866700f601fc04281db23aa157c78e855b0ab20014007813102ba12b425385ef11f615c46538d1b03fa418c3eb955a83fb0ed426f413180461a940b48139026e09ac09883b52a061b5469181fd188a0986240938883b7199c042800500fe01ec118800f04c212b4224816903ba04cc09c8137076a143c15381db054617dc48c450f826e04e4099813103ea099c48c830b04fe014a098c6a5026214349808c530d125442130c667010a0e34130815d094e1c6483187070a1e1e1604a88c30906234238cc66704c20574118800f010a0014352838d00f6038438c81e289bf1a9409884df0a1904c6352813118a51c6678b80a711c607cc22bc87b117109863338085000a01fc03d8231001e05a425b8133027204dc22b81db0546476413095491971115e09b81390d4a400438c80950ae61e1420484568f0b04dc80081390d4a1e1428683268f0b1a9469184df89be558238cd2d3064d1b562d988fd0cdf2dac2418b608ccf08c400343c7878e36422fbc30b1a264c5a118c5f701c617dc03f823100f6046c32cc35d126917de118811b02ce0f261ae8952878f0f1c6b383c91d710e46176836107210f7e5fa8481180108c6118816306ba091c08e83df070620c40af8d4887bf003c11884ad06ba058c12388310df2047408788e9023e057c2fb86591a92199c17682f911f20d843a983df0e9612548c5942325a5199e37c8ed305da23e41b0837107be1d2c1068947173117de118816306ba091c418800f095a047408788e9023e129c0af86b311c617dc17c850d2662171402945f78bee08345f280528cb308c41ae800f095a188e35685490d6d185e1bf85c68bef1be45b789ef1f0a3e1c36a8f4e8b7f11fca2e43dfa272453a1c8c3711fe21c62118c35d048e08c40b3813321d2417463791b3001e0f7c0218969017a027417985bf03120e445b5848116c50e4610682f901060e4424088dc8b7f188c3a94565847636d2275cf6724da395224dcadb26662b3a1efc2311df10f1e6c583df078e3572120c5ed048110ce5c68481245508c6179823086e3078c904854c84630d7404280050462127c0b0800f05da0be41b891d50ab610cc3948ab7064e1bcc0c4870d20c61432219c24701c223ec2a0437185f20bb41ae8247010a08c424f8161001e14e41c6844f01c20d840f1850f0ae2270c38b81891ece20b46598e96800b1614002423185e6003c25b808502c20be4775835d048e0bb41189001031216cc04183271db61be42758a96864f348c2d98ed48463126c42688ec83fb25f4691400f8b0e12c4255837102da243c00780c503f9003e2c384b106e205b40428005121e12ac2528327001e08c4322829f0b0e05b4487807f02d2091c2b980bd026e04cc13783630e0a485c22b4231903216fa007c3270b0e12c41b8816d010a00144878169026e04e403f88b7095612941188655040a159400780e31d0a4a5c22b950328762f0c5214231864e161c258837102da0214002890f02d204dc09c813303ae22dc25584a5275e16fc2fb94c50dda1b9c07184571a4e409c1188565086600c426f943a8b7f05a40b6813903ae021403f90b70cb242548088565001e21ba2b2c5651d0e3ee476d400f827221ec8c5800f0ae515969698ed2889716cc2868f3488671e1474443278b0e12c41b8816d010a00144878169026e04cc25586510c9218f49d78ab520ce075c39580e30d4e0d543338327210a115a002d2cf0009) (ReplayFast.packedGroup 6 0x9fc040807d075e190c2c193470ca21c444948005005200b404a886d117e22f416a845b1d0a4a744654029805224f2321c0e1010201f400291df22de53747db43af81c201f404089210e1e1c44002835d0e2a091c7f0802d04b203dc152862712ce0bea13fd25701c211cc07185c70e9e4dac2c183af007a09fc17a835d05de2f94015863b83123d9c33746139c3a38946cd872f1c4118160f481530eba200c2a588150e4a2d3a1d7c005010e0384239842b01c600148ef845b0e9e00542e3870f24ae4f3429d818b04fe0bd41ae82ef17ca00ac190427f81c211cc1d785c684e70014138827f04e632b429d91b08bdf010400280c5025114ce29990bd06a9175659b8af515a20ce42ea45e1a442520430189170c0216f449f45d5966e00144d881e91226205459a8805105617540d18f3706ba3d4a2eac00513622cdc599871d05aa2c1c57294e70bfa068c6b745c58b8a14a428f8b4509262d2a2e2ca5314b6124c16b45bf957239f20ffc613294e07fc3b845b3857a081a2d2c075128d068e93181a282630aec15e81e314fe04c2087c2bd021d095e00282568b37279c5f993a3218e2faa2b9ca312a4515c6277909c8acf11343d444df8e46137a2afd25f1899143612387e28897177c11741219f3a41cc38b41118386044409081b887b30f642258b808a17020c4e08b5d13de17820ccc1991b3a37ca0ccce271b9e06647a744df8e4a2eb224dd07d2976150224ad16519dd11fe2308a6288e336fc6f4446b800a3e42230c48314d9059e4e1802b02fa1b040b3832488af02745f2444b89022e1a223c0c507990bce1d482f2881f220475c43d988fe46ba1e6d0d903790f2623c8c88877f359c0a58e12876b166c9f94391800a10cc1d09292870b01940a2407f856e01fa18bd315028601fe03f81e285f3538c64385e919050bce28093a8855b00141c2410d8a8a0434105428790d21cea13dd34b08d506e60dc8c17101909a685695210e2d098676a86071dad08e674984251d3905960b28af2845316ec9f5837e8063013401842278b7e47a20fec0a52b02177c6664163a802058a0edc5c50756081a0b6c813054505a6a2088fd042211820b1c64302c5059e3df8cf30ad200aa0b1c6e50dd607ba0afcdd7207505761348b2513f2290a09acfbd07ba3d5a099c47d161104c66878604823b4e5c9b540859516251203fc0a5062e4814934407b96ca11f45b54021a412089a002c11d01c6008409889790a7604740428163004204c408d89c712f214ec29e8169026e04cc08e807b00fe24d45618085000a218c1a6835f248e04d42e3874f230e43f43648547127904d66ba884f026a54bc49188c8826b0a1c1308ed68263047403f807b0042046c0718658823b008408d90bf079205b2013c0e506ba231a010c02101c6009a087d38d041503ee8bc84e11555009e806802101c6001c0ae8247004200140a380df021e0ee41f983eb1f56165c80d80fb023e057c08e82ad0d663524471841f009217541d482f906c20e4441b881729c219dc9cb87bf2b0229fc22884a3076a04c409a8ef104fa40cc01341359cd23abc75689891ca504c64078ef104f503ee01080df000a043c1f983eb0b2e406c7d983b902ba091c0a391b302ce4174157823905e60be41b081fd0da6229437980fb0c7e120439d40fb877e320407d8e96821f008406f815d048e001409a811f02be04740878d490d660ab420f88e300920be447c836119d20f640ed84951f460f342e2813100a5076e0a38229081e076c3a589592496217c13d4229810616cc5e88beb15e62ecc2868228881f05944a38cb3066e22aa1ecc00511f233a409a815d048e057c01086b311c6012408e8d49083e051c1da43cd9f5649b437843b59d1e3bc46ac43b18d7a21d209ac0052366059c09a839f00420574123823920ba0bcc17c88f903fa0814679945d128e247c659439f99d2472c947429f8c92255a11cc0bd018615ca114c723073d059656783371499057601080e302730d7400340fb91ba020a038c7bd12d500c603880332405008607d8021048e00c40ee80d501ae238c0708164806308e4010824701f600c409b8c6f02d215c408f808500fe091c1b187070c7641ea018c23900fe03ec45b8021048e0014a5c83631e3a1c1c8de803102723eec831916102d215c405284a3023e142a018c0fb116e08e403f8021048e3c7401191bd06c61c1404294b90b8e00c408f8ce3053e3aa432b816904de075c90b83250452476c2d283f6806303ec45b823900fe00841238f1d004646f41b18705103252e4042800500620ec40ae85ef15a623ec2b880a70fba142a1d8c5c70da647dc9d7926b17760f62018c5c70896143480c8030864f2dec87c8ba2844f00ac9b38cda820f46ac3248727126e1c4422381e0804308e403f802101f6041c09b890118de089c0b441078472021403d802101f603840f18fbb02660c9c08388c9076a540c0b183b10e9e447c62484730b0637521d8c6a520ce194432493af1f89041e010823901c2078c7dd808500fe001422a95030762430c2b985670abe02544b68d370b86230c08388fc8763001422a9503047201ec03f802101c217bc7dd81e302660c9c102808501f60ec41e680250816103c3a7889f0ca219349b583bb019a51040298bd905a64f621deccb728760ef4a1e440f8d4a)) (q (ReplayFast.packedGroup 6 0x2aa2137c005143a16ec49e80050aaa510481241fb84b206b43a3411d801e00e44ba805101c204742c1863d1892232402886970cd2003c01c897512ce15540fd411d80a22e1408cc0a704e2014407080e3000a0d7434d81190fee01e433681d70312289c25181c28233029c138800500a21a6c1ae80b7001e00e44ba91df01c22874040807d1f661b4c9ba8808816f029c1388051000200140708e8506ba1a6c4db86ad04b2289c33689c326ea1332053c00f007225d4028800101c2038c05b835d023a2fec2418be70b7a029c219811922dd029e0539440823b02dc1ae800f007225d4028800101c2038c08e843328820014395827f068225fc75b40b780a202dc0b5c2f5156904766058472816f1cd401c800f01c2038c2ad80a7aa0611bc1ef40a596a642245644051800a477c07192bf0002003c07185a700d600140288e8506ba40645ca8b9313921c844b181e916e621748a18b8e80a3000400780e3000a4f94028944100d30d747b34051801e0384a81846f0053001445784ef01a10006007800523be0384071803900d200a42e3881729c212641dc90e5034a0004a8190cf08de0d0408e9018800300140d2943b02be001424c827105a2549c8bb91eb27ca450c24b8f67287a32dc1a0837904de1f0415187cd0e7e029422e94b307360e6425180010aa201442a48efa814b001405b402980d2003c01c897505a200148ef80e12aea3754053816b143a020403e85bd1f6600b4052872b03be426c01440a585a20294395802882d70b445c240a785a201a46ea94b1000a477c07080a70cd219ac55a829519f23ecc9ba40a785a232d4034c583001e00e44ba80e1000a029c40b85c1268e31242ca8069023b549c05bc8af05ca0342034c005001e00e424c94e101c60a5403490cf203200640b540a7a1ca160c007803912ea0b4407080050d221a5c08e80a708e64eb4624870f0b2618049b58619016e020403e87f71316144c6728023240d029e14486970d22003c01c897505a200148f780a706da09cc1448295801e038ca1d84328513160c007803912ea0b440708ab50c7a312413f800f00721a5c348897523de0a2446481fb81c602044b38d0f1615047601c800f03f6047414484a10fed0a26002941d0ca20f7c16f80d084ff1a442aa8352823b07ec34b8691001e00e44ba82d1000a47bc053836d023a09ce2aa89672536457455a411d8d221a5c0fd80a706da1b9435585190c5200e4168800f01c60014a1d8ab513922e5c1949098814f439401c870f023a515c05383b90bb63d820fdc583001e00e44ba80e1023318f462440b7a69e0b2430d83f6814f343c0fd403981c600148ef92be80533754aba897f0cc23392012d15d13b9003e00291df01c6115414e811900520a2401280a704fe00e42dd80b7000a477c07084b91f66003ca5e8ce4816f24f434886971a1d00e6014829d0512029c13f807d004a02041dc84c50232107c00291df01c2038c40b94e12a7610740f180890046051465c8925113e42e41738f670c864a4c75382ad289600e41bd82e50f823b2c75a8ba3173a23d41cb8ba8814f00a414e828900fa009408c800523be038407180b7014e5384a9d841d03c6008c0a294e1102e249444f858306ba42e41499091058d029e05b8029053a00941448119000a477c07085bb04e6008c20580a7127a33944bd82af11b509ce014829d051201f40128081000a477c070921b19aa00b41b68fb2816f00a414e828900fa00940408273016d00962b6802508390a26002865684ff091c05b807900b20204139c5bd0b76410a05bd14300520a7426282950512046420f800523be038407185a70b8e53841dc80812a7610740f18089055612842698b4304fe2edca2b815f00c609cc1b082fb0a1209c417e830f1d3a385405b8db6861f0c3c1dd8e8f016e38221ddc5711bb10c3e01c83790f821f2c7df874d044a02cc6d04273800a09cc153850a844b174c112427fa9c2107c262841d000a477c5a1945702be171c04483b901c60d7c1ae820b0a120bf41a0830f04ee3a14a208a17292a445c74582ad007209fc2e98cc51af10aaea7094dd023200148ef84d51276160c25c429d8a5a0a5600291df12190a2600291df01c64c8213fc3ff1b490466002827f0512038c8ef845b09460a4414e829721ca09c4014841f052a0ef41dd82ab1db23b2c08c8e711d4e512c15682e50f350aae1e082ab1b3e38d47208e3d1f36240a1e0ce690b7e3a947578ccf1d410aae1558e6f1e123b42155c3c11cd63af415586850f350f066f887d30f9a1f9c3e08ca51206368a1dec3bd07763a1473f8da51c6e3a0c6508902877b3c9c7898eed1e423c941e08ec4852b001407191df0b22001413f828901c6477c22d84a3053a0a5c1388667083e11540af9503077a50f41bc87c7104a0e0439982948ccf1154a819440851309fc014800523be038c144829b007a038413f80e3000a477c014828905ea171c03e94e105ce0d84168824704b203fc035845b08aa146425195031b2a3d9c67284d50e1a1bcc3338571800a3fa42b882ac8ccf0ab442c90c48513001455a845b08aa128ca8182891ece190ca2582ad05ca2e7423e8bac8caf4a6c8c3841c87ff00dc1ff910c8c8751041d7d2931d0909fe00291df01c2038c65d4029800a477c07080e308e6495c87285930c02) (q (ReplayFast.packedGroup 6 0x27c9fc81231e0e0e8485989270e221764a0094b3265e45cc202812b2026171408e80ea8247005c14b82f5024a045406480050092027c9fc824711d20a6c09180e3038e059687789411e99048ea25800527f2091c072800100fa056c37c811d07061b7c259845309a21e0a08ec0052a52549c05781a30a4e37e204fc0c9002e0a5c123811511d20a34023809f2862512c80c80e3041a01d467984c703ae0ea49d4409f8192005c14b8247022a23a41738047024640fc0ed815b023a02f404f90b307b1048e00080e302ca0e841f484a72965032600b8297048e045447482f50092049414d80ff05a2001498281230191059680c8ace82471be4002811d134a2b545218d2915b9047680c84570419032617a8005260a0a34173829728964064106836119e64d343df8d0b03f901260648125009103ae56d82691349021600286051379012606482f5009201de392930680ab1ca4042404981920a5c17a80550a320b9c114816501fe0b440028049131a292409682688093032414b82f5051a01540758017048e045428c82e70452059403b84a3095a048c14d8271008e03fc08e81e703ae05bc28c80ad1a9202f40d0852d005a1d940af818b0092200417e920128d63a947348eaf09c231e203bc51901920a5c17382f50452005c08a812301d601541468271008e03fc168807702cb296456d833d09022d4429c8b3480ef091c47481e3025614640028269134e26ac4c6807706b617f40f38741104a09cc98285011282126c0b242738cbe51ac40187ff0f4e20f43ba82b1085e1a3430885790d9e18da134c4ef03d255b40aa4229800a26e45a68b0f09de07a4181946a82cb26344d683311349048e075805501920a6c14682f504e2001425684a31122358c6ad8d6b1ac23554a9493050b0212fc63c91c90fd20fea075c05501920a6c14682f505ce09c40238005000246f407184ad094605940918ecb1ce2494c7218ea71daa36c407580371112163421c87c10b6e1cdc82086070d96544c17e8333226d048e002816527f24c141f484bf0742048c67f86810df600dc4448e751a2a3b320b2ced91d5e36e47688e79260a15ac3854123969a11f459e405581920a6c17a829704e2011c07f82d1024612b4251933102ca000474a8e9f1c723a6c306887d00a905966ac8e9f1c723ed40269576824700149828e9681930d741238017000a019406482ef024606dc06f875681930324076c1b704ad0326002824700ca005c0b281290eae32b407680ef01b209a40648f670881059600b8005022606bc4748ce502390196002801709463f6c17d872b2a6219a4a8587f7025223a403284af21160394000869e8247001417d8519260a048c4f6853b0a7a12b46fb85d48247091c0238017000a17cc80c80c9159e036481f807d1011032680c944a814f1c5c18e81fd0bb649aa023c3b9014e129c25880470192038c1ae901907a1032605384b1095a0ee400b80c9022604740da80c50176091c37c9243034611146c6411d92223212023c00527f2011c395948325b21fda064c3b9002e0014064812905ea171c9fc92a88193007412c80ed01de03c408a80d907720d74134831f02ba0f14917899c814f0ee400b8005014e00042e382f5019228bc094813d073d0326053800106ba091c08980c9211606ac005928e8193029c089800106ba091c00b8c84814f005c674804587720014043805d1ae9005e009804106ba09cc80c811d014e005c1b0800527f2011c334804502460594114869f288a12bc80b80c91ea9011600280170026010401e835d04e6029c08e8045051226a4091827f13190a2602084ed203109fe19b8d7f0453461c1144273814e005c1ea40b783ae08ac9c8952308620a3415b802a814f029c00b803d008202dc56c903f286d09be225820a845308bc7b340b780260104022803d06ba09bc1f9401786ba00f40208013002202dc104801704523954137c34707423d9c117803980725382114c35d0452112c7b3422986c240fc68b4119a4ba1154811820a802f02dc01e8041002e0d1c01e80b704120114002894707e64152028c0052525005e00b80130022001408c86690cea014208cc03d008202dc08c83a12792136402280410026124c251845b082e110c5c6411d802e004c008815a823300f405b8209000a04642e39037128d046601e8041016e0d8400881192a16047481f922e830b13b44e9411d89521a7a08cc041007a4f2205bc041007a4f241ae80410026029c05b85c7230e1d3c17a82ef0d3601e411781079ece001482a8b590cdd02de053835d007a010400b80130022001405b80512286033c72a835d0082004c00892291ecd033e002816109ca3b5205bc0a706ba00f40208011000a0bbc03c8205128e13ac82a40a7807a01141f5405182b60bea01cc22f0bbe08a2007c0051bde4092000c00501c60384000927d07ca447c1d694030b8e1d3c8c380870b0600f4007835d05ea0bbc0158a550c75003e00083e5223e171ca01858317090006002800f0002014401c80a722860bbc05b8a1d1d0902de053805105de003c01c89750102029c02885bb0cd6038c05b8697127a155468790e510d502de02880cf014f003c01c897500a2000400291df01c2038c0538271016e046408e8a1d010201f41378fb319ca4dd4016817b127206144048893020e) (ReplayFast.packedGroup 6 0x10142ba94e48563038c15882c906de0b641878347987e0064616430f8562038407182d105920dbc16c809500fa02041a38a87069a51fc49a87050e12096418743478562038c164836f012a006415a8a8e863b310400c8c2e861f00b4240847d061e1ea44829217186d0c3e612801918750b265a68b1d14b22a4c240853b16690ac607182d100fa0ac44698b4d15d62b6c52c956316a21c741678519201e0d34240851d1bbe1e8c5a442b181c601f4040809506de0b2415880c885930b441b79427012a038c15882c8859f17f42f481d285930bf40028ac114ee0ddcaa3892d04421ac42f482c7839e084411f94f318b50ad6040807d01c60ac64988364855f249459a42ab8d621c848dd88271096182434186da80133b0475a8db100123b5a151cd0109810a76386870707fa16ca14ac7070572336a144c6b10e3e14747d390f084ff07e45df4273a0ce54bc8e84197832e0322124c2d1000d08c62cb83e10b8508a61738d34840f0014043409f800a09c404f818883fb03840f141e1810201f449a41dd8e0e55ca0bcc1d902f225220edc6bd25a906e60e1817b0a1906be29b86bb0e520d4437a419993822dac0cc848108fa2d8c5b281af0b5e2b220d7c0d90cba13bc0f4872310ba1fac347806b0726210c63693cd100e03244478b68833319e4846412386ea044a090c005002e1d5a08ec8a30055044e0e281990191041e30383cf0af903ce1ae8169166503ae0eb835d01d6038c0de40eb80b207740eb80650e8d033e31486a481930324002898e819311845318a6d01d6032423e848114ce299406780d91f522eaa075c47f019203cc53780eb14d23c1ca1540eb94860b9439180c914da16bc23e80ea81e72274393864911521ff4064872701e6082c521866114c20b643248a5d040e07e4777869506ba1252079c0c9113a13bc27184ed14de29a45318727115219a410540eb8fd6299c1c994b0819329b42418a630e22227453680f308fa299c1d080c914ca495c07585011fed03cea148a690bf229b452e835b0e4a0324532800501b2263c0798a6f148619742d782e5290a175c3f5884310760e4c3f88775279a466427c8a6a81e729b43848711113a11f40648a6714ca180c3008383127a4c3c35185bd0002259c168891721de229c534839327e603cca008b430a72095c22940f389c629ac0f48a711756337c99490c681d729b4075848314c503ae06180d901020392067c0c914ca1ea42008a6b080622740758a6d0e4a0014a588f07131e0e4c1d18a6903d2138c097854b100613243ae87ef090e4bcc537893d097203fc0aa815305a2033a075c0c907062992067c06b000d03262408a6c816f121c7ed40498e461c7c5d84045808a425c00780c9000a005c0678cad025203cc024804520aa19bc05b845a819f001400b8cad0eae03648ac8f668193005c002800f025227b465680ef2a4603245018549203103260028017001e04a40798cad0092011482a866f08a602de25886ac808b005c0028045013f003c3ab404581c208c4002801711ee04a465689ed01de548c3ab80d91ece10ca007c01706ba091c08988e900ca03fc1688005001e006c0bd89f310121d1c28c84ad095e14ec29e82ef056e01148bb92931bde02a47b34045a0321ab4075400f86ba2a74089809f06c2091c00b8045001e406405b80c90cde033c54984b3020e0bbc2e380e6820f001417d86490d261a64687845907b1033e0898247037212bc2f98d930d590326016807d190902de08984ad09622a4c36886ad11ee19ba007c35d048e005c089806506c2003c25684b1024202dc06482ef0d3e199447b81068193001447b8a12816f0004642400f86ba0194002800f095e04847b380c8801f0d741238017022600b4474809f00ca0d8400284b3035e06e4244800b016e17cc17d800f1ece1a541f79054808b0d740329391008a0474388809f06c2003c25780ce801f2a74259853b240e3d9c007411d895a033e7b38005019323dc82a404586ba1c3c9c8916d0e22091c00b8113005a23a454e806501fe0b440029019019249a402284ad0962207c3568b6716de37940674045813e01941ae80ff05a2001402284b30d5a146429e80eb96ce2dbc067d0c713810116032835d048e011c00b8715095e01144a3859d214e0bbc06740458e22001403e804525320f6417d80cd1a22114a064c113013e01941ae80eb096212bc7ce80c881d7011c3139145056a0bbc40b894700fa039e0b08ed48193158c00284b3203611a431e82fb059e429c067409f80ca0d841ae8247002e001407984a911d2049425384a3153a27cc0908ac503c2006c7b390d308b2110c5b190250d59019609280c901c60d74123809f00ca403a04fc0c90856016402e817d00f2027a064c01706ba091c08980c901763212064c01706ba091c08988e90a0241fc0f1409f800a3df417d404786ba011a024c13d205a0bea023c09f008e03245798b270092005c00280e7159e2b8c23e8b2301b21d5c5498121162a280c19582210491039e02380c9013e037c12c85ef28b90326123809f0092005c00280eb04b21d5c47b908b017617bc07380e30996111409f83f105f616f42dd80c9081a2142075c0d9038e012406f90968193001412c875711ee17bc0e3409f824a0a5c12382f50092005c07f82d1000a045447480c9097e))))) (q (q (q (ReplayFast.packedGroup 6 0xd141548857031e269c4dc89a9131a26b40b8822103261e4c62d923b03ee26cc91994a3059226c40578da083271e243d8830504ea08fc3038e12831f00140c782e113aa27c44f285af0442064c62d87950ef608620c9c2d103ee4b5c72f9503294609ac20789ea831f0ca40028a3d13c2282c110818f03ee084472f9503294628ac207831704d5063e1108c5b0f2a1e4c3bd87890432181c11f413b80ee0014168807d0102073c04a813b147a27844e88a41034a282c658818f04ee0d041b187050e120c94a8187a90bc9063e00280e1012a28f44f080e313a229040d28a0b1962078c09585fd06b61c742f482d10002006404185f306720c3c1a189a10eae08d412082110c121e3c6da8e13105e09140c9818f03a90906120821f047e53cc1264241a18602ac6558a2b07ea28e412887ad21ad08d600289d1148228f42f492ab1445069638e85e906661ac411082c6827700140e7807701c60b44070807d0102000417082db034a28fc50289f5003204ec1588a35046a0d344d18a0d0e42274c04a84e1177211f451282c9145908d64e985af09c230c4a518234834b00140e7809500ee038c16880e100fa0204120908d00c6273c00c813b055a120416481a48483001416882ab06c61c24382871b039e0b6c04a807700fa020412089d7140217f42f485af02ba18244fb882719620c943c8821f2a0648ec3d489fc84830aac0e78241067a0ccc158800505a20d8c38282e1012a038403e808100020abc658832500320c8c3a882eb252d0abe002809500ee038c03e8081055e3f7c4ca42418556073c04a807705a2038403e808100020c3c15782b504810c3e1b1870519620c94191875120ad0aae38d81cf05c2001404a807701c201f404082ab19620d041a181e3211a09dc4ea89f11136264c0a185fd0b5e1824417880705d61b0a155c329000a073c04a807701c60b44070807d01020abc1a6824100c603244e289bf139e04ec2fe85af0556069416482ac85630b44a6c42ab8d62179c29582ab0cf61b62120c2db000a025407182d101c201f404082b113be267c5048a010442442c4b7813b0f6a28a43c582c904822882158c71b05b600142f485af056227644ca85fd0c1220bc4148807106a14a436186850dc50ac62f4800505a205744eb89912146536446742af85c2001484689d513e205744f241cf80ee001403e8081134e26ec4dc89a5137a073c0998277055e05744d642af800a26f44dd89a71372269409989a90c5e0ca42f4886d01c201f40408cb10686078c4c68143136a079c29484e12621073e00289b9134e269443682d106c61c14384815d135a32c419295030f5227320aec5e90e4217f419986b1039d04ce2f4834d068226341a989ac80ef0b4403e808102ba0b9417182dd09de01dc15782b102660d341a08a4b16362b343808b1e8267038c16880e1048e0d8c382870902662c6c581813b09022c5c23e82c9163104ce1238cb100320c9458795030f5204ca158c00502ba0b94171807709de038c8468af105620d0c80c42b182ba4454172800505a20b8c03b82af1d2242342778701148d0abea1389e3103101de0ae84ef05c60b941688077055e509cab18a46855f01dc0ae82e305ca001407180e100fa020403582af0d621c6c158830f211a44541a38ade861f1c6c35882e5061e295c0648a45068f17a42fe81cf839e19fc155430f81c601f4040834d1ef50ac6194888d066642347ef8a42855f001446b8e9114b624c41a681e313e624d4095851901fe181203bc15d05ca0b44157942709de01dc198833515b901de0ae82e505a20abca13807705ba038c070807d01020ac418794d9067f0b74172800500c61c04587430fa9b22c4a158c2fd05ba0b9416882b111ae2d3c5898add168a2bb409d8bb90cba17f40168b3724fe2d2c49c8cab081214b477e851485630d5c17286b105622b645638ad50bfa1e82158c6b102e20b943808ae90eb21ee488242af800a038c0ae82e505c64454846833f09021c0424c89251d21057600280e301c20204158818d061e0bf41a3908d01060dbc88a875702ba04141b28e9109020aba1b2c6cb0bd20d547144347861e0ac40c682d1284e0d1c5a68aeb15b62d442fe85e90e3a21cc0e9434785a2509c158830f05fa038c070807d0102025416c834706ca30bc09d8481190e0b243cf4365810201f400280e101c60b44158830f284e025416c834705fa0d94031813b06da12040d2436d800a038c031830f05fa0b4403e8081059242721b2c2d9012a079416885e906ca0d4c5de436586da0bf409d836486db17a438e818d15de0b3c60880af17910d962f482fd059211f45e5835384424de21a3c2fd175a2f3c6518c2d0662442c110813b0f6a1e2c3cb82412476320c1648c92861f0c3c88a8b4d05b20d1a187c2b1000a0b44070807d01020c3c041827706de234c58e8cb103c604ac0a183530dc23a421a9c10503ca00140359305063b054c3ae88030d850c3e16880e100fa020418782d911a62c74658834106c61c14384848106462cd423e920914322cf2187c2d1284e0ac4002807d00020c74187820500c62c4460a85e9067a0d047ab82111ded0c3e03e808100320c3c2408c36861f03841689427003204ec0718951059211f461d42c9a9460b2209dc023116204ec63a88e50e0e1f12164c02d120a) (ReplayFast.packedGroup 6 0xbbc8a18a32801300140718fcb06ba000474b8ed51b623b5c1309019033a2e4c00484491da501d6002800301c63f2c00082f5011a01d404791570011023e00180e306ba4064002800305ea3f2c0468075275a0e0c014408d800a000c17a80e31f960d740008db51daa3a6c8ab823b1dc1022e2a2811c80f7091c75b82a31962123ca91406981c601a203ac00301c60d74a818f67070632a201acf6722cd000e03b8e8b000a000c7e580ab00ea01dc07180e100fa020400083b91cca369421f8e7f00f638dc74486070aee15bc01a8e8480f738dc7448e851c9e04ec0f980a9005a03dc5e68e82806b163440d881d0f9a1cc4246873e800701dc0718da501c601dc001944100ee000401a807b1d1500d600080e300ee01d473e83b90afe370401b837d0f861cc47448e370b1a16d433c950300ee00140718dc108aa51a4742400381c601dc055807501c201f404080010772000c01a808901c60384a818be508aa10ca01acdc102163cac7948133006a02cc3a4874d0fbe208c24291f1244a117479185cb09e610ca01ac1f31b8200d4710825904f22e4a001cdc101e6000c0448091011a022c0478f031dce33f472b8f011e0a15ec2c6837d016a181c08385b70f861f842e585cf0b9a025439881e708ba365401685b503c64534391812b0a0230a480240ab80ee001407180e100fa020400083b903ea05247e580ab029a51040798089244d04ce79586071e51042e2bf8bfc81e73704a098da517fa39f2055c00501c605247e580771b8207d403a80e100fa02040008455241200b409980ab0f52073c20887092a5e45dc1b1818f262e03ca055c1f5000a0384904802d1f96038c00081a5076e075c2b080ab219e11546e0830b021640940ea4133810207d403e800501c201dc0a48fcb01c611546e0807525ae0e840d287f30266077c185810a83bf038c070822d1386042c1488624826700040998e8a834b07d40f18cb1034907566e08dc51e6a3cdc7978f270af6174401b8106839f00140a48fcb01c6115403b8dc1000211741d087a92a5e45dc6e28f371e5e3f5c79341a5834a4b5c2cf82cc834b08b48ec85630c3e13641db414980ee038c070807d010205240a68dc3029201dc03e80810772000474480e1029a038c09d414d83ea02a4913414980ee038c0a681491d1506663038e8a831f216c79a414d80ee038ca2080011d161b7c099cb9300f7181c744407580fa01ec099807524521304936836321c20b0416287050ac249aca75413380f604cc00280e300fa01dc070808100020534111818f083e06647e591571d09066622a81991fca0eba0ccc1f124120b040c9c7830059020e041819916cd063e00280e300f601dc111813300fa503c0fb806b031e37042198ad117262e549f28f07208a086a0c7c00501c601ec03b822300fa503c0708fcb02db11cc219414d80fa081203dc07d040a07c403b80e301c201f4040835f21c20ff42ab85630b422aec6a1944100f6509c1a088e50f8a32ac219407b800a0204870855706be0ff407081f10ac62aec0718077029a1d5c03d414d9a865104876843280f74384071807d281e0d7c2d0855701c207c42b18abb07fa350c040856102da15d40c782c100ee51040a680c900f60d520c7c92520e2484203dc07701c65104870855701c207c42b18abb0ac2082403e808105fa098c1c1861300f60414156416d86360b2a0a6c1f12ac60d0c4b085050f8904ee7458da51cfe3a0430387d8826701f4000872b04e5045e1178168819f1cac08b887f02d9021633594eb06260c2c46d4077810a000416880770e56543403e8c5704e64a5ca73813317aa000416880770e5601f41398085000a038c62b929701025434099921329ce033c352863d01c200ac04a864d03be1d6c4fa89d5034a279465895092a06120487589e88267001403b800105a21a9431e80e129ce54bc3268085012a0b7c1698a0108fa12044fe89fb0f52491462440cfa57a2d7a042c00105a201dc00280cf010a315c56494e72579033e099800100ee0b4462b8afd29ce0b545874085810a0b4403b8ab50686521cab1813300021caca868329010201f400280e301c21a9431494e703f6271c09d82d516022bc456f80cf15f504ee5898b0315c22c34067c2210511021600082d100ee1d6c099800105a201dc395950d156a020403e800500d6033c7ea8a5b168a12040978b37027602140828c57160104ee52d88d70a32147c09d8b4a819f01dc39582d1156a020403e8001019e146429282d70a52293c44c813b98ae1a9435386df127214cc326863d248a5472067c5e90266000416880770e56543455a832900d604ec067814d09c6539c94a8af8829b07a498886050c5221fc986413b80020b4462b8076819f07a4168814d019e4c42099c00105a201dc55a8329010201f400280e301c221b44dc89a5026632c41a28343137a26342f48481136211f44d9813b047e087c861802d20ce351a09dc5290f16214c0679188826701dc1688ab5000a269c4d289b9010204cc0708001135a04ec0c74133800a26e445981331379063e4d6898d02e226944d38221065226a43ab81930f2648ec4d994a31cbe181c730413b800a26e4392886d2ac626f4167852510ca1e8c4d84077800a038c16880e100fa0204000806b00ee04eca1395631032423413b87570652)) (q (ReplayFast.packedGroup 6 0xc46480e300520d7403a802f00ef2e9422a402f89064902014c029005e01d400180050002038c03b929b1192116c0a086690d4a4a741d9856121e901de071802f00ea00a400188c903fa19a40008003000a4a6c03b84dd25860ecc2b08f7880ef116c25086a4805f00a40018077005e450a03bc00318a601d400291e70002038c043875505ba01da043c8c9019a50c4172866680eb000c014803f000a021c0148075000a3f2c26d4075805219d4338808f000649c4334871111920e3401f8001000a005494d9459040e54945ec80e306ba1eec2158089278a061c0558075094e1aa203aca8118a623248f382a504a615340468075019a0204aa5875480eb280c54c8074815700fc25286a8811f000c014867124e219a46298711000a479c04782e517b1023e00180290cd21c1c01f8001000a0d8c07180e1253651642808cf91d1251040b0408d8e221c3422485e2810f050404340898e1a1c1c9af402980520b44001918f000a479c000808900a60b7c1718bd92a5e314a044c003011200148f3808f09ce0234540802905a2463c0009427010202ac629833f05ca35d45ec803f0e22514c83d40ab800a479c055848308f21d5416c8b3a8157194443f408f800600148f3808d1502079401482d1011204bc000806b01560b7c172805318a60384459808f156a21e41a0831d01fe194406740ab800650c2046c029000600148f380ab011a50c2055c00311920314014918f000a479c000929b011a512c5ec939101433dd447e408d85be0b94029948718a50226044855e8053038c04680ff000600a4029918f000a479c000806b01420bd414b8c53142640640ab80cd02c21d7c0448f7710860e544608b9a8143000c0148053000a0004050408d800600a40298001000a0234050ce85011f315c509408d800600a4029800523ce0bd41ae8a132032314c06681610226022428c807d8cba175a014c00311920234062802901fe01f41ae935080fb023400188c9018a00a407f8863000a4a6c8c78001011e01f4066408f84565102014c08f1c0a0014001945925360054138803d091200a455a809f94263a12047c2710152023400188c906ba4d4a046c271000600140008a8108d6038c0708a27011a023c82a83370b55023e070808f06ba3812047c72b04e22ad41778021217502365098e231c5e0d7480c81608113120c1e4408188f2120c64a407d9d120f0c73f407b86fe001a03bce7d079e3a2203ad50f1db501260508a8908960dfa01acfc71cf900a607781ac8013500471840038012000c002836101c60d74070807d0102000403583e90726082401482e705de1f6c0548035203237dc0248455076a022c85d808280932b445c78b951ff2272201ad293176e4afc8bb4029800a000c014800100120fa401a804905ea4a4c1d08570809300a401a8003000200241ae824701c601f41dc8df7011200d4014808d00920014001800100120fa4104835d048e0d8407180e100fa02040f080c91b7601d41da82a524121c4c6588ce480930014040807d01c2000c1ae80e300f60bd4000800907d20e4c03b86290536048c0f0851902c603240f380490a96200c3f7883d25ce0c9a046c0e30052000c01a835d011a0a6c74b81e10c8e0322046c00901c6000c0148df7006a00041f483a1086611541ae824700fa0ee4046808982b6504c753808917fa36c2046c003000200241f4835d048e038403e808109723ecc268819280530014001803505ea000400483e901c60d74070807d010240647b3950300f611546f783a1005100d60028003000200241f4835d048e0d8407180e100fa020417d80351ece540c03d91a9074e486434f4035800a0384071800306ba000400483e9041202a40f0803505f60d84040808d261e1a7c0459525013e2d7a046c0e300060d7405481e10192000400483e90412023403a8dff1c710236001800505f61a4c070920f06ba02a4000800907d2091c1b0807d0102540c68783b51a12185404683a707463654a2281e3063e339468086c922be1062046c247127901d622a8def16e62d540fc8ad0806b40640648dbb014a26dc90790ba8013000c00280e301c201f404080011f96002420f8035011a11c46f49503011e0bec03a930f02d9023e20f800506ba091c070843308e618044c5870f2802078c19280eb01923a5c240919c811b000c00282e7015201f47e58009006a023420f80e306ba091c070808108e237a4047816d0e222c8421940a981c60384048c00f0241023e00280e30006002401a8de92a0601f47e5808d083e0d7412383610002078409184ab0a820e2413d408d86c2038c070940f237a11cc0988de8806b023c0028003011a0bd4004841f01c63f2c1ae824701c23d9c88783890069023e0028003011a3f2ca8193ad05ea002420f80d109de45e2046c009083e001400180e31f960d740708081011a0bbc8a1805105d6023c04f84b1095607843278f672a064eb407d408f80fe3d9a046c009083e001400180e31f960d841ae80e10102000417d8075261e11cc045809f07bd01d6002808100fa0384001835d01c600041b08fcb0012107c17d808f00f6091c2c3863d1ece00d66248432801300140018fcb06c2000403a8009011a0bec01a808f8cd211943fb4035800a000c03e8fcb0102002404680e306ba038403d8034811b) (q (ReplayFast.packedGroup 6 0x141c02d40f9826e461207ac6f70ca6188202bc05708e9028e9bb86d1004608aa046c08d153d022e002828f01ea186c39480a305de0adc07c85870116129425584b1005e3f6c827813b048a0e2c1c186b9021a35240898f6700a103e6329800501460bbc394828f0c36022c0178003106d022e0fa891501b2022a051c28f01ea186c93c80f905f6467c051403388c600cc7c04117819a33a413e9201009a07ea089d019022503d6149873d01ea045c16182b90c360a4c96881fd000d03d6376861b05261b9c1a2871104da007407a824906ba0b32126c001000d09261fe9020848b186c394836302760a3c88d826c8483037c499423f923e10ca0edc1db0b71045e37686e70415038635e8d1e816b0364499903e80530b4400282490002038c001929b005202d407091d50ab2045c1ec40e1816a038400180e300020904103805900ba10ac2668717154637bc11f4241800a000c94d8001007a218c95f822b047f05a48db40b58006043c46440298492000c002802919ee00fc11f402985a2092400280032536005407080e3000202540148be502d214ec05a87730e221c240eb82cd0d4e018a11fc00500064a6c07190e1021e15841804235870610ca119c5311eb908c66408b6b17f617b4607422581221674508417d82fa0d0c0e04223801648ba10dc003070d08668358955244e0a92108c32d21b5081609c8ab484071a6c2e341f782e20c1a0f9c3370ed907860f08da4806b00d475541e19b6a08446cf41cfa2c2124ca284149a6ce1872086c4c1046503c6a5c80f105e219ac0a4810d039e46ac1aa410d8e5604dc85082f10e1e0434aa641cf8e56439c17883fd21c218cc02d41498e5604dc87390a105e20c3469781e307fa42a2086cd730be903c609b91c081230824a0794b080ff0794978404981e20a340a4807f0d3a01240e7828106fe17d404882b71a65012603f85db0f7e0122048c69d051a0dfc2fa86bd051a03c40a48cfb0bea266c086407f851a078403f94e12159012614680490121078640b8fa283ab1d7c8364053807e014a0e8c93129fd073e86f801b053a09ba0ccc5850461059617192a4806f038c73e8da502ca0f3c01b8e8b03321f8422e802882cb0004744410f84124792069ce15046e3802066c1f31d59026e00289b8812f4a443c0809681271384a35404b8096024c3964097846e0bfc04b82248103026c2654073a07e00ba029c05d07c6081a019c04d042600cc1eb87430bd601ca017c081005e014a040c053001e0d741238361021e01d4040918701a603341ed827c8103091c002941b2812247c11d8165045e4e44225868b078e33a42ac820b0d0e3f4c227952528da5594040410f86c20d74123810f00a6003c0028f6701c609f403791e6821f0594936844b021d034e1238947041a461c066c165045d014e06688c906ba034c17382ef0b8e091c002807500a6238454081cf066e08247c440d3819a2324007835d048e0d8400281e103aa075c0698209053a46f493684db21b223841068a1310ee18e417a8e1f04ae0cf40e840d3848e0b44002807523ce238454081e501a611f45e08c190bfa07e40fb824d043e07ee2318e4883ef04b423e87950f261e9c41a82b322fe1bfc629888b053e31520f8c35b0ede4052069cc51178a30741ad80d303f204b40f841d583c2003c00281d518a228545e28c1d06b6034c0fc812d03d207c63b7825083c323241ae824702de01d44708a8102e205cc0ea8c5f186614b489c41d586ba003c46480cd1a6a091c03a88e1150200148f381d51ece083448f80bd0186132c2e38501053e23fc6c741d5848e059411795230ad2461c7d1941b128e181c1df419381c63d9a0b2c0050026008c94d809d1909003e1ae800f02ca071c123944b00ea11f44708b3f0a9e55ba007c00f06ba0d840c98165169d064e59d821f15d248ec3cc85ff2a061c7c0c981c708f243ac593419395d20d6ca81800501be4d3445091cd0416196c38186af168e52ec4cd90fb217a14c49048371092614b4696400f801e071a0b2c1f103c1003e0ea944b03260d7407180df001e05920f9ce53046e3a3a007c36103aa037c17a82ef0042512c0c981570d36003c57b4165841a091c00281c7260a0e0c0ab80c3106e05942c18fb283e314e40e341e186ba091c1b080050df251b437b813b0ca6192417d86b91dfa512c1068aff0325077e58b93fb120d064e0ef835d041a50c423d819283bf0d7400289b3164613b410641d586ba3d9ca2541d19c0e11ac02941cf9502014c0669431066e50220d6c2470a8222a40d2c64919dd06763c887a503a1003e1ae8189001e04820c9c005256101160228362831f00ac0c44187a06e19a482a416d8be6132a007c27100020d74177869b030e003c0db816d0c45061e138818183120f340b6c0df02cd03ce38280f282c7000c87741578006440a0a6c44b21ed0526388829482770d14a7641338302097a098c0031281048e13885f0823b4f1c101410b80821112083c71f0d4103ee12386c481e71c3c18c40ef848e17ea075c24724c1033e00289a4816b031463694b11f96116a059c4fb0fda4662055c6bd0a7a0d2c3fc40a3898208ba047c41b01461052046c48108ee2aba044c437086a10847bf408784420cc418440778e3a0b3a03ac003119201d401480e306ba021c03b80cc810f) (ReplayFast.packedGroup 6 0x3c00180d9207e115c70d808b1515021e5a6814f163a2b6c5a6809114b2120c23e8b29167a000c2e48aeb207e2d24056808681531aec297896481232d34241847d09022ca459e8b35000631b2014c80310021d743b28155039a068200ac9b1012203e40148015144a28844e485e9110e120c0688a0f01b2276c00180e508ae028c503833304423c2c1ae8f04814702ec06080d911b2133421688510be602c2048c9b1002a289451089c90bd21c740c6852903ce0cf424180d1141e03644ed800301ca17f40e9801d015a115c50380910392287c8c6835d287d00564d88a21002a16bc2d88a230146283a00ac0a9144622cc00a40a9802a288405482d105ce27ec4ed819d03f21de410b40a990320d3c00a40a38c92221c174805d800604e200ac9e9139202a4394811f002a011408b4015939227a40548819023e0054394805d02461af47b380e70146062429e89ec8247272439486f300bb26c451086e51a1237ac51185af00b9047e00a8729015227a44d88a211032048c08f84af0dca082c6848deb14460bec2d782b90bed047e00a8729015227a44e481dd1516047a091c0a9002a1ca44f489c9223204ec08fca070b720cac728822113b5045e0e2864f01f1039e3948a8b22521bca00ac0a921020054255934a802b02a40738819002a000c81f80d081cf1c3c05489e91392039c19b832b01f2281c9a6916c81cf02a440c872926963a3c38789b101c637aca048ce104120fb450740a993d227244d88a21068a0d441ae8a07015202b44ed822101ce043611587170026006c00f93c881cf393c73084990c0e039c47e8e01000228bc86f891a81530d4407c834506ba02a2073c2830c920e02054ca0702e20ca44f489c913b6088411e878d0f0e1dac3c887af01524f7ca7d81cb1436067ca5182751c9d0096012857281a752c403a40a98f221ebc08f4073800640fa034c4ed00d20ee40158e8480d30b7c1e8404d820a04b432f825522aa01fa019c171228d00be14e846d021a1134903402b8056171c026402b802a038c01780d906ba00ac17782f5040e19bc019806907aa00141ec80c50192251ca048187067651140c28b8a80d31d3c34d818e806700bc06c82f5002a00ac12c85ef07b10056039806905ea0bbc01980050002005401780d906ba091c1b0802b0cde02a409180d30d26415468783ab127d034e17a82ef015242ec907812280d301cc000804d8056001481b80e6806701cc000802f06c20d7401587a9275a475c300805323ba00cc0b0842708aa46da019c247127d00ae002802b005e036422b8be5253601ca015c35d032600bc06c80330e9e01a42e382f500561a6c039824506c20d7402680990f52185c10685492aa61134a82404d8e1e1bcc190820d256a1524aa980ed03122ecc5f98bef00ee2f72019c02f01b201a4103835d123e01cc01780d900d2081c1ae804700661ea40269267022d013622382268067011c039835d000a00cc223826119d25172019c033008e0d7403980d3005e03640348207000a045c130844f2aa642040cd90170906295a019c073005e0364034820706ba502402381512812001413e8e39009a00cc1318261089e554c8408135202d098e131827c806709f43879409000a111c8b68261019a504c674803315c6241c58a4261a36a4c3c130415186ba00bc06c8069040e502402380730f5209f471c804d04d6111c08b8fd30ab23e640a89012822f504c08b426b84fa499c131c0cd282633a4900420784121674239406986ba01a417785c705da081c48f8261a7f20832103c2ed05de0aec15e820927b6083202ece9b0aca3b8202bc05d00ad007e0018206803b004400f801d2702321212fc4ab106d093e6bd8dc68493414c2a341fda83610eca1141b1817617cc0d841cf967e2c6403b8ae681e70824a11407b83fa073c09280bb01be0e0c12483e707c2093c12382a5054e3c6c904908b273201ec00280f3086609f4069820d02960342079c0051c0e3a7474b843301a2052c6a9407ba72203cc03d94e10f7d093e0fe83e70271073e0fe83e7027207f41c193811fc6010c6a4824912960c440e78247000a07f41f08585095a127c15282a7056e093c0a241cf83fa0e0c9c08fe3008635241248247062200141f385850df2001c17a82e70b8205142ca81cf2aa610ca128cbc7265e1a54a70424f94a21352124c1fd07c252c42c985850b821c2438883d2848b3dcc2c2936b0f510876007836283fb00042e382f5000d019e2d18067119905b60d980c1017605b20dcc003190904de88d8247211606e40e2411f82e2088412741138a522e5a07cc1fd154204dc2708aa501f204dc0fe8aa10cba19e4527912d1bc6210c3f88721000a26648cc92f3090e0e4c089800303d2175c8fc8519011a03fca5893ad207e180c93383ed0b5212ea089caa501f204dc0fe8aa10cba19e4527912d1bc600144cc88450efe2a44037821c81f3044c07c8a82822704dc16d8a4e81f304dc0898999149e0b8453d811f01f1044e089813683fb07f45488483154907f604681f581b242cc1d08003207e499c1f54137915a2a9c09b80051332138c2768aa1152217840464137826e2a9455388ad05de2a0c52784831522023453982252af9073e28c800d039e124c4d786be826f2a9455384831522000c102411385ca293a086c46d0a0a)))) (q (q (ReplayFast.packedGroup 6 0x435c0498b7900322dfc43890a32376163c665409382e61abc391865d09c607a41ac82dd2222460c8bf895d085e041c233821304960802034c0b5175e00a45d080330cba00144e7812f017e03fc03482e715b22de404980c90eb214a440185d70eba1e9c0bd9182812703fc03482e716f202d45d780330e4600a45d08005139e138c0f48d19069a05fc3ea8ba7100614740494069817e02d45d780330e4600a45d08679000a273c27181e916d64f04317806902ca03248fd814f099e28dc0638b8681ff02fc07840c7908603fc28e839300d61fc45d38d3b23324d0486691a0817f00cc002804d139d02d60198005139e013405a8ba70a7200cc00289cf03d200a45d088f10252169c05f8b8707ba0f0c0ac40bf87061c8c27181e9022e200c44780c906a2446c1c19123116a031c8408451017e286466a4129816a2e9c019872300522e8432e8005139e07a4478885d0bae01ac28f88e1019102d6019872300522e8432e8005139e138c0f4812f0e52256c05480c916d6041417193190c522602019cbad02522ebc0198b7f068a0ec2019c129175e2eb4019812b16d500ce5d680b5019200a45d08005139e138c0f4812f020a00cc3ae819302a900ce5d680b501920cb400289cf020a04f437e8129175e1d9c3d993dd006607dc5d38b7904a61aec46d413d82522ebc5d680b501921cac0148ba1000a273c271813d16d619240a3851f13022e9a0a3c1e90a9640ac108413d975a04a45d7812b869e0a7a094cbad016a03240148ba1000a273c27181e9083e1c7c36185290ffe20043d78765106a038410883350d62469443890a32a0244247e4860f0c6a20847f540e18e562dfc0708b6b05ea239a070c029174200144e784e30326202a05ac72b01c22dfc05a879c81c3521c5b58005139e03840c980f1800a273c0148ba109c63a12070c0e1175e521c5b5802917420b441778b792a0e0d7429d8183174d0386078948716d61cac0148ba106e614fc324956312b603841778ba716fe465c5bc40f1a90e2dac3958029174200144e784e303d20ca455a94bd05a22de40788baf0a7e1924070881f16fe1d849c795450f5603fc0ea40f1865e2dfc05ac53b02fa0104549406581e22b62014c029000a273a026c2e515b100a60268bad005201945c3802b00d22dac1a68ad902c2171c172806f049e0f6405693c480cb00a447880030252019406c80b5044a017a032c003005223c40324129805223c4001814300ca02de0018c6d29d20e84551913280cb2384219404d809a00a45c3948700d22daa026c029030e521c5b58003000e1a6c177806506ba0602014c029175e03240a3871f009a02dc5d68fe90eb2200c3ae87a7107a04a4173812a825300a45d780c9009a02dc5d687590ffe1ebc401883d0f4e1d740a38fe90e3e04a4095cb7922fe197c8c194ef15b104a60c78fe4816f19a4328872b07a501360648029175e051c5b5833b020a4f045d6813d032601341ae8e07002e04a2026ce051cce001a014c02916d60134393864b05ea25fa026cbad009a00a45b580c909be02da03fc2dd00fd02de0958b7903361ffc3fa801901522dfc5d381710d6a147c05b84fa833713bc2ae8c03174d065e27788030aba02a45d3412b89de07944a68ba70aba200c1a787d4809b1c34383802926da2daa014c0c9020a064c026814711e200a47f484ed288a2e1c00088a902720692014c94d174e23c4742802b005222a41ae81a48053147c0f28bad0aba09a4014812b015a3fdc5cd8477124a2e4a026c10503ca051c33a866916f22eb426f8fe9025a4d9402682690c52261c5bf419385be2b620c7c25304b646945bf41878006055c1f883a10865061689e916b012503c617082d305be2eb45bc80f1139d05ee10a8213056505e60118013037105763058f4b08423d1205cc519083e05740bc83512ac61ca488c8183017201040e1817b240e29f41a8912a8173061428c815d02f20d44ab181832232091c394841f2aaa0714359895f0df2420405c864903b6010c106800514bd061628c815d02f20d44ab181830a362b5a0c1c17f223a01040e041798a4a12045a7415d8a4e120452b4151870604fe29690e2824b120456c411b9032042e0158073001d03be07781bb1981012600c815d162901060da81b72236091c02088e90356046c09281b5048e078c09f81ab03c6054408d80e3036a06dc88d94bd0e560124a41838507e200aa024c10b094e06d439594bd02a206ac08d81b722360494123804101fe1614a37817907060f8402491630c460f7a024c049050905e62c280e3048e0b441228fd31ee64dac11180bf0eee336c3548f190c46166a085c0bb036a038c123810b07d600aa0a8c1ab0236038c0da8125096205440f181790d360fcc0154179848e04fe17d82bb057e04fc7fa4151836a06dc88d8247008223a20a7c4e122fa424c04941358476065a019c32d0065048e19d87fa80bf050402f411183ae044206dc55701b5047e0f581fe822f13a4558408585de0212008c01105e504460bd817881cf04440de40db8ac62aea058c22d054902462008183114e036c1c78450810f2d340438b510122296456d833d0e3e21cc0f385e90902120c23e8b3516522cf4098800301b240fc22b8aeb015a030c03b81c9163a2d2446f8401085203744904087810e1ca41a283630056) (ReplayFast.packedGroup 6 0x37aca7091130b2e1aec37292cd011e01442f5955308463b1a00ec5830d3600ec20f8001001a1ca4101803d1bd6538441b86bd07163e9418880e4801b1a6c85c86450076107c1ae82470d36160c00085a929c2165c00691e32a2a0212006c69b040616a405784a5135e0e2c055803b083e0004173898506ba091c01e801d29760d840068deb25260174aa9401d86c2092400e8e5c815f1a6c2c18001106e080a055c69b015e080a01dc2030d3616a42cb81630076165c80d403b8d3600ec32a917722860bea01dc03b094a080c00083ea807700ec4c2803d01f2080c1ae82470d36160c055829b096a0e2c51984d509ae104c38681d716da0c8c74c8b8327c902ae34d90cd265a45da01dc20306ba091c01e869b0b061284255854122ee26bc996849709ae075c0a08517210a0fac01d8f6727c900f601e80ab0d3614f485c403d86ba1a6c2c185c101561a6c2cc82fb007a446c23491a3023a0104aaa40ab8d36171c14c829b0156071434d80af8b06000412f40ab85361a6c2c180010b8220dc02184ab022228ea054c24700860742051cf63084a3db204dc15d20622dda049c005284e1262042d01f01c901fe17380b080d7010412b405d8546112a02dc0bb0182140405b404f86d6143c4ff404d825a303201ec17d008241ca00cc03d14ae01345a7809b00520cf402d871f009e2ad404393c109de1d645748afd10061ffc3ae87a7107a1ebc8858b1b00322c3c32f807f230645fc97482dd0d1a040c0358cf518c5013e02d804d169e00f452b8029067a017404d81e5000a011c703884905ea021c277804e80bb00f452b804d0a522d3a02dc029007a295c0268b4f010a14a401e8093009a2d3c52b833d00b61d94400809b007a295c0f2804d169e2054276805d164d016e002803d0682212457e809b14ae07940268b4f22b6048c0d381cd02de2d1c05686c706ba0d7c9e0805b010e028c361880b10060b543ae8b0f02a619ac166806b2791028e04d84e30a45024e574804d169e00f452b833d0136079458d86b122161edc3d7880710960d741af871f0a5220543ac86dd09c6021c314897f168102160148ae9013600f452b81e5009a2d3c59980b9015e02141a089831635021605c804d169e00f452b809b15fa130c3b4878b048500f60428343163600a40268ae9044200f406281bb239a2ccc0d180b91e2100f60428343163600a45748221009a043401e81a31cc100f6002808506860434014804d069a2d3c46888e10a7600f429a8b470a3a07b2042c04d169e026c0428ab500522ba404980a301522c6c086833304423bfc8379114815314ec54940a3810a026c55a808709de07a401483630e121c140268b4f1666068c05c8b2d163645b4a8187a9038d024e0428ae901362ad404384ef03d200a41b18705009a2d3c06280bb0182037c59981a30172042459687ff16361e4493b821f17ca48ec59d40858056000c023804d169e00144688361043a2ba40148447079a03640d184570146242458d404d8e52013452b895b06a2558c29e811b005604dc10e80c500d30e94428404d809a2bf4014809b066e04140348819008e381a034c09b009a2bf4082800506ba01a401e800680d300a41a28b1b15d208841ae804d15fa026c702911505aa2c3c0428e0080cb076406a80d70fc606fa02bc71b03ca1d642778302809f0b9c587804d169e1c8c1818814809b5004002834f284e22cc08d800f005600a406f8f0708ae4b04106403d807a007c4b88a2e80972c5c13f8c128067540c9c88056805300a416880330006081400289cf009a2eb2019c03307b100a600289cf00ca07940198b9300522e8409788f311de138c293806901262ebc361871f1a52200c3ff8801020604043ae87af106a43740278bad01c20d5c3588871234a44240b883351fb23f248e1804b1065013e0f284e30d86200c3ae90dd0ffe1fd441e87ef1a521c7c32e88550c5618b48cc92f3290a013c1e5858b015212443f287cf08ee0e72054d0d709160fe41b4409380d22dac03280331726149c0148ba1000a273c27181e5025e1b2c0548ba701262eb426f865d029e065c2eb875d0fde4a3497982f7009e0f2c23b84f6812701a44598b6a80d301940c680331726149c0148ba1000a273c271812f04e2202c0828baf04d22eb421983d90c92000c06c8007024204e44db406580662e4c0648069175a521c5b58065175e19240d7956306a22e9c177851b0a7a02ac88d82670d6d019604980c900d22eb4a438b6b000a273c0148ba103d2138c40a88030f4e019407882ef15b22de40ba8b5a80cb03240348bad290e01945b54093806614945c94069819200a45d08033172600144e781e90e4601a45d7837312b60d445d3851b20ee053a034c723000a273c0f48029174213a40198b93025e04242928803107a05945b5834d00d22de416e818504d223140a74069800a273c0198b93021200a45d084e90e46200c41e816516d61fbc97983930ffe1fd429281e9025e00644858b7f0e120d5c0348ba708ee13f40bb8b9b07ea221439c406980522e8400289cf09d21c8c0198b930212200c41e816516d6242c38287ef2332121c1194033816a2ebc019872300522e8432e8005139e138c0f4841f11de01a428c853b0a5a51ac0648ba710061ffc9e086af02e602cc3ae87ef0f4e20f43fa8b6b25e6)) (q (ReplayFast.packedGroup 6 0x122017c01f0002000c09d91cd0e5200ac004938106ba01cc37c800d009e08fa004c035005e002428c80b9166e03e428f8b310d76004c8274009802600bc0e380d9044e00d400c801f0006001403c804708ae0d84aa98481166e005407c81f315ea5004783800328020b9c17a80090f520264a58950503dd00be01a801f000600ac01e83b906c20d74028805315ba036422b8003017a107c000827d2aa6113c017803e80a700f4001836106ba0144015815100b9014600f80512696159c37c40518a72013e001802b01b2091c06d80f4809b02441c6813e806b1b2c01a805d160a006400f8003005600f406c845706ba46340a881a315a2077c03b403d801e000a01ac01f000600d404e950327221ea40074035800600ac00083b90d96006400f800309020d740078035007a09f4aa98541089a113c236803f808a033495381fa807b000c1ae82d100a2033c064880b15920b9c17a8acb00ae021a01ac003008e1b2c00c801f015a00148c68035007e013401e8407066a2b3201ec0011ab200f4703404d80de032201fc063134900f600c8481029614840b78171007e2c5a00fc003021602540038001003e04e400d8179207e0394a7090ad1ece014c219401f80060d74001810b0066007c2528003000200ac81f83f1070610cca6d8e54806700041f98006803f000c00f835d0079007e00f80010006001401980e501ae40fc0158013048e05e408582fb06c23954219838321d6014c04985890ce6343a019c00121b200cc00182ef1a6900ce00980010006022c026804f05de40fc072868b09d6032c01480c9055a00cc23e8191032a04b40f88b56809b004c00080031d3601343038d8702150136000804c81170004009808b021a40fc001802b1ece2494219408b9516000486c800301165312049c00107da001a030c00100c1023e0068976807f14b401f40858176000400882408047008c5f2826480f30494568405d80ba0b5c5a5407789022b9201bc0c5006d01d606f80c102da06c4675406f94b6291403b8a4a80c7269c03b89ac80c31a2c21f941a804b096401240599ad601b40378e9f1c96083c7468ee51cc608dc2e9874504e20a3473c82ff00b201ec0af8eaf06ce025c7649049086e1f043e4886120821b5c08f8edf1da2177427f40599ad63b9473188471b710136a04801880931144030845a80871aec297904e800f00040158006807f100455e88de807b000c015803d1ece091c01f82f5008500fe01e800105ce13ac085403d807e00f4015403f800240fa01ec43300920a3401f803d048e086c0268e0a80a70e0c87a404d800203f46424049807e00f41528001048e005c072811511d100fe01f8001279243640738049009a0144a0d868b087e0004002802b05ea0fcc1c193e480a300a4002944b0882120c0fa8ace809b0004026941b02150136064802905a200043038e9b00a2079408580e50d16032c09a819100990146000903f055901361ac804c80930004173803f1596506c345843f16e600a4241815716e100fe000800700024364114403780020fc44644035a896006423e81ce806711f45ba401f8006000481c802a80270d74001c0070003000c015801f0026000ca9c800125f1007e00980012a5e034a009c0370026000c0008005003e038c01a801900a22064a138345211a043447e401f8026007c0018001006a35d41048032806b0014a1384f08067038c00081e1006a10e4891809280270004002807501b2038c009810f17ca00fc96b8049006e018c0b48032806f007c01b4049800a000c01f8075021e4b5c00f803701d20a2c12e403f80ea000c002809f142600fc0248b2718ca0b9450a4049800a000c278810f00024a5c0438acf15c62cac02480e8807f01d40878001252e00ce2418018803f001401f801f00b2014c009808501c601e4000807501a600cca7280a100c5021603c803f00060004002801319a2014c00f805901a61c44a72888310ce03a203cc0e3000a00fc00f805900a6004c001807501a600cc38884db1d0a510427240738412049a02ec4f505ae147c52d40518b5a16c4043404582be00f4a094043a9c200b611787bf02f100861ae801b956a008401e801b05de0bd445d872b003600ac01e82f505de0084a5c8043097200041f58695048e00b468783b524a100b600083eb0b7a16ec34a8247008a014410d8447026211440d4802d0232037c07b4045a9d201cc06c892f01ba03dc845838509961acc9b7404380561a5439580eb01f6075c053402580824d52010c16b156a006c3958247000200ac00b85bb07d601ac0228c851a8a128ca98401b8e56093417a801b00d612b4022401b849a00ac00d824d00021a54177869b07c241e4010955527522352010c0250e56037c17a82ef24ce4eb4010818907060f7a012c2ef0e56091c0bc90d9207e00947b3935b0865006e12680010d2a0bd4177869b29721cac123801b07c241e4021817921b24f241e6802500f23d9c01480c90902471c4db80a51b75010e17a82ef2972113c02180df093e1fdc91b853102ce2144028c18907bd006e015824c8027006c009801e807b0934006c00504061a6c2c193470b82165ca5894e1000200341ae8837046a00ee10687bf2031007610691cd2031003600e85830d36424401d841f001a1ca410186410caa0d7412382fb0b82) (q (ReplayFast.packedGroup 6 0x1481f80bb0006010406080d90016003c20f8851000e06ec0d982470a8612e40068032800f001c007841f0012000481f80690006010400988d4800b003c240800f083e005406f80112062002421980030176030400d800501a2002c0f48477191a146c00b853d0376339c0b68c9501361404611871f067246542a583df10060bd43ea92f4802f002c00780890145004600480150176030400d800b001e107c0bf85310a22150c00840158016003c20f80090002039421e8def01aa3d1a005c009000e000c000838b00164f2486c903f01ca154c00d80d50fc61962005c00312220024003800f083e037c00180410016003400a84b701ee02ec0cc838907160944845835d002e0d8424e8069029100560048007001e107c001800b001a01ec05d838b000a06ec04082470be6008417d400b801e107c003838b001200041f880150a7a127c255801d017606ec0d982470016037c845821900ce0094118941b0902006200ec00700020fc4007841f207e071ca6d8060802b00240008015207e039400d8064802b001c00083f107160054004800f083e037c05d8001038e019c0fe401b801e107c3de847712e500560048007074a004c09b400f800e005400740178012000c2988182802b3934004400f8012000c000800f2792436481f80e50aa601c406a87e3004d003e00380090006000406080bb01be005c0078067226200dc00882ef0541003e0048003002e003c00380710866001400a80851072138c001835d0002251c01d802129c1005e00480030082001c000801707e200cc1d2838900360d74054401b800e0e841d183a50012037c00180bb00820304168800112ea019c498908b00ea0d841ae81c12412008c07782190a62062449582312835005e00480df00060104003800d12ea036c00b8021102e17041c48fb321f9005e004800100b640fa008c00107d6001a004c00306ba000c016801f002e00ac017844f0ec6000c002802d0036002417d802f003e005c00094e10f7e205c12380bd018600ac00e80110fb50076123801f089e00a418a801d0006003406f8025800600140129209031100a6001800d000a035c517877c803b0014175820d01050026001801f002e00b4006802f089e057c2268001003653843df8817048e169c20f801d00560ee400482d105ce14e401a803902660c5402f80dd005207ec13e80cd006200f433185d7179e07e4616403d800607ec2d383b905a200f4021871d0bd23a747308ec7007e0cf422f87eb1509010e23e8c26807f30bc19e8a86807b07ec00281f911d60832014c00305a200a436682ad00fa427201cc52d048e007c05e8003005601fc12c815b0316002c0b1403581be007a017c01f002e00b400d94e10f7e000c00680bd003a00ac01780350006003400f807b048e000401c801102b612f201cd553000a4a4c76940358006007c035935a805f000c000802d00360d24015402d8006007c00b80bd003a00ac0008009005a03cc7ad8092805b000c00f80170056000422783f2802f000c01580010012007c017802d01b24e0422b835d00e600d42a0918d002e502448f8029019212045cb833516f9005e01780350a82000c015802d01b2007c9f080db06ba006c2e085850072132c01e801709463ff469f403d805a036400f8003005600bc01a93e101b60d7400d85c10b0a00e4265881708ae15048c6803d000a01fc17d92690286062411882eb1d3a20fc240863e807300f400f89430a0500d6001802b005a036400f800127c2036c9c0807306ba00bc00e800928463a64006801b102e53842e08585006a250c25e4035803e03647f19381000600ac00284cb006a048417381f5028900d600180d906ba006c006801f08ae554c014802b006a404c8c6807f09020a1a01ad3ad07223b4a016c00306ba091c01a801d000600ac0008009003e4e0421980732aa6508c04e8039005900d600280d1000600ac01a8013048e006c8bc94e1086600b4277820c806b0014068802f000600ac000800907e208241ae941b006a10cc17a891f05f213bc2d2402f80060d74021800306ba1ca4017803f009e1be201fc0030056007c1ae8729007a4d2c379891d0f5100f60018001011d00be001835d003e3f8c00e8433007a00d401786550d660154265403d82764734aa9402f803e40c4001835d005600049c0807327c23f8c3948005035a00d4173802f0caa4b940a287d10de500be001835d006a0b9c138800501a210cc046801f01be00ac000938100e64f8436583b90012003440b94e1151600b413e81fb00da00bc01e8045019a0dec3e3882500fe012c25180590662502c74a4035800a0344219808d003e03b401a403d8006003400280d1011a007c256807b006b07cc1ef402f80060034046801f282208e4066833700f60f7a00ec5190006002400f8549005e007406c845706ba025401a8481007a2eac064804d022500f60018549005e007406c801f08ae0d741064035841a00a200ec5490a32000c00f8035017a00f4014801d0c6100f6001801f006a02f428c847d007a032453a8ab30bd214741ae8aad227205344848a8c807b11f42a48519000614a428f8b9f192200760a6835d231a007201ac08d0a52149c639402f8e521464001802f006a0d7402840358a3200bc001835d003e02f428c80030e5200ac37b86bb1eb6) (ReplayFast.packedGroup 0 0x900060004002903f0082001c0bf853100260702003c0090002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34715 : (runProg 6 (evenMask 217) (s34715,get4 s34715 0) p34715).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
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
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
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
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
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
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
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
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h40 h48 h72 h82 h84 h86 h88 h96 h104 h106 h108 h118
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u96 (R u79 (R u72 Z792 72) 79) 96)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u72 Z1216 72) 88) 96)
  have u120 := (R u96 (R u88 (R u72 Z1228 72) 88) 96)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s34715 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3759,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z940,(R Z4988 u120 120),Z940,Z940⟩,⟨Z1899,(R Z5563 u120 120),Z1899,Z1899⟩,⟨(R u127 Z2846 127),(R (R Z7038 u18 18) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u72 Z180 72),Z4076,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1301,Z5113,Z1301,Z1301⟩,⟨(R u48 (R u40 Z2044 40) 48),Z5810,(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨Z3085,(R (R Z7230 u18 18) u82 82),Z3085,Z3085⟩⟩,⟨⟨Z460,(R Z4322 u87 87),Z460,Z460⟩,⟨Z1456,(R Z5234 u84 84),Z1456,Z1456⟩,⟨Z2327,(R Z6332 u108 108),Z2327,Z2327⟩,⟨(R u63 Z3238 63),Z7424,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4692,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1737 u42 42),(R Z5373 u86 86),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2549 49),Z6830,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3517,(R Z7817 u118 118),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3814,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1025,(R Z5026 u120 120),Z1025,Z1025⟩,⟨(R u40 Z1925 40),Z5623,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u113 Z2955 113),Z7108,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4132 u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1336 u82 82),Z5159,(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R u106 Z2168 106),(R Z5867 u120 120),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3119,(R (R Z7248 u18 18) u82 82),Z3119,Z3119⟩⟩,⟨⟨Z502,Z4404,Z502,Z502⟩,⟨(R Z1495 u95 95),(R Z5268 u84 84),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2356,(R Z6564 u118 118),Z2356,Z2356⟩,⟨(R u63 Z3269 63),Z7643,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z693,Z4919,Z693,Z693⟩,⟨Z1796,(R (R Z5405 u86 86) u120 120),Z1796,Z1796⟩,⟨(R u113 Z2635 113),(R (R Z6902 u18 18) u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3862,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1100 u24 24),Z5056,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z1941,Z5707,Z1941,Z1941⟩,⟨(R u106 Z2997 106),(R (R Z7182 u18 18) u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u72 Z284 72),(R Z4206 u84 84),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1381,(R Z5190 u120 120),Z1381,Z1381⟩,⟨Z2191,Z6108,Z2191,Z2191⟩,⟨(R u127 Z3163 127),(R (R (R Z7267 u18 18) u82 82) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4464,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u96 Z1527 96),(R (R Z5300 u84 84) u120 120),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R Z2398 u112 112),(R Z6680 u108 108),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨Z3355,(R Z7692 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R Z720 u80 80),(R Z4938 u86 86),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u40 Z1823 40),(R Z5465 u87 87),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R (R Z2695 u84 84) u120 120),Z6972,(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3885,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1268,(R Z5075 u86 86),Z1268,Z1268⟩,⟨(R u40 Z1980 40),Z5781,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u63 Z3030 63),(R (R (R Z7200 u18 18) u82 82) u118 118),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R Z4266 u86 86),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1409,(R (R Z5209 u84 84) u87 87),Z1409,Z1409⟩,⟨(R u48 Z2248 48),(R (R Z6204 u18 18) u82 82),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3202,(R (R (R Z7290 u18 18) u82 82) u118 118),Z3202,Z3202⟩⟩,⟨⟨Z599,Z4582,Z599,Z599⟩,⟨(R u96 (R u88 Z1650 88) 96),(R Z5330 u86 86),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u113 Z2530 113),(R (R Z6758 u18 18) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3439,Z7742,Z3439,Z3439⟩⟩,⟨⟨(R u79 Z755 79),(R Z4964 u87 87),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1847,Z5526,Z1847,Z1847⟩,⟨(R u113 Z2745 113),Z7000,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3763,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z4999 u120 120),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1906,Z5576,Z1906,Z1906⟩,⟨(R Z2881 u24 24),(R (R Z7043 u18 18) u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z194,Z4088,Z194,Z194⟩,⟨Z1311,Z5128,Z1311,Z1311⟩,⟨Z2095,(R Z5825 u120 120),Z2095,Z2095⟩,⟨Z3091,(R (R Z7235 u18 18) u82 82),Z3091,Z3091⟩⟩,⟨⟨(R Z483 u42 42),(R Z4346 u87 87),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1471,(R Z5239 u84 84),Z1471,Z1471⟩,⟨Z2338,Z6420,Z2338,Z2338⟩,⟨(R u127 Z3250 127),(R Z7439 u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4728 u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u106 Z1752 106),(R Z5380 u86 86),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6843 u108 108),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3528,(R (R Z7846 u108 108) u118 118),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3827,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1069,(R Z5033 u120 120),Z1069,Z1069⟩,⟨Z1929,(R Z5640 u120 120),Z1929,Z1929⟩,⟨Z2965,(R Z7126 u118 118),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z239 65),Z4140,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1341,Z5164,Z1341,Z1341⟩,⟨(R u106 Z2172 106),(R (R Z5964 u18 18) u82 82),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z3123 u108 108),(R (R Z7253 u18 18) u82 82),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z506,Z4414,Z506,Z506⟩,⟨Z1500,(R Z5275 u84 84),Z1500,Z1500⟩,⟨(R u48 Z2364 48),(R Z6596 u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 (R u96 Z3294 96) 127),Z7649,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨Z697,(R Z4923 u84 84),Z697,Z697⟩,⟨Z1800,(R Z5410 u86 86),Z1800,Z1800⟩,⟨Z2654,(R (R Z6907 u18 18) u82 82),Z2654,Z2654⟩,Z3577⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,⟨Z1145,(R Z5060 u84 84),Z1145,Z1145⟩,⟨Z1955,Z5759,Z1955,Z1955⟩,⟨(R u106 Z3003 106),(R (R (R Z7186 u18 18) u82 82) u118 118),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4222 u84 84),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R Z1389 u95 95),(R (R Z5194 u84 84) u86 86),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2210 u47 47),Z6148,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3175,(R (R Z7271 u18 18) u82 82),Z3175,Z3175⟩⟩,⟨⟨Z579,Z4478,Z579,Z579⟩,⟨Z1533,(R Z5305 u84 84),Z1533,Z1533⟩,⟨(R u48 (R u40 Z2465 40) 48),(R Z6712 u118 118),(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨Z3373,(R Z7700 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z727 15),(R Z4943 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1827,(R Z5479 u87 87),Z1827,Z1827⟩,⟨(R (R Z2699 u84 84) u120 120),(R Z6980 u118 118),(R (R Z2699 u84 84) u120 120),(R (R Z2699 u84 84) u120 120)⟩,Z3639⟩⟩,⟨⟨⟨Z139,Z4050,Z139,Z139⟩,⟨Z1283,(R Z5082 u86 86),Z1283,Z1283⟩,⟨Z1990,Z5788,Z1990,Z1990⟩,⟨(R u127 Z3050 127),(R (R Z7217 u18 18) u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4290 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1423,(R (R (R Z5219 u84 84) u87 87) u120 120),Z1423,Z1423⟩,⟨Z2252,(R (R Z6224 u18 18) u82 82),Z2252,Z2252⟩,⟨Z3213,Z7296,Z3213,Z3213⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4600,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5335 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2534 113),(R (R (R Z6762 u18 18) u82 82) u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3455,(R Z7757 u118 118),Z3455,Z3455⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z4970,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R (R Z1865 u104 104) u108 108),Z5543,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2768,(R Z7011 u108 108),Z2768,Z2768⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3773,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z979,Z5013,Z979,Z979⟩,⟨Z1913,Z5586,Z1913,Z1913⟩,⟨(R u49 Z2930 49),(R (R (R Z7048 u18 18) u82 82) u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z201 1),Z4104,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1320,Z5148,Z1320,Z1320⟩,⟨(R Z2108 u42 42),Z5831,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3099,(R (R Z7239 u18 18) u82 82),Z3099,Z3099⟩⟩,⟨⟨Z491,(R Z4362 u87 87),Z491,Z491⟩,⟨Z1481,(R Z5245 u84 84),Z1481,Z1481⟩,⟨Z2343,Z6464,Z2343,Z2343⟩,⟨(R u127 Z3257 127),(R Z7484 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z679,(R Z4906 u87 87),Z679,Z679⟩,⟨Z1761,(R Z5385 u86 86),Z1761,Z1761⟩,⟨(R u49 Z2610 49),(R Z6875 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3832,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1074 u86 86),(R Z5044 u120 120),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1933,Z5663,Z1933,Z1933⟩,⟨(R Z2986 u42 42),(R (R Z7165 u108 108) u118 118),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R Z269 u8 8),(R Z4178 u120 120),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1364,Z5170,Z1364,Z1364⟩,⟨(R u106 Z2182 106),(R (R Z6036 u18 18) u82 82),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3128 63),(R (R Z7257 u18 18) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4420,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1508,(R Z5280 u84 84),Z1508,Z1508⟩,⟨(R u106 Z2381 106),Z6616,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3320,(R Z7665 u118 118),Z3320,Z3320⟩⟩,⟨⟨Z705,(R Z4928 u84 84),Z705,Z705⟩,⟨Z1813,(R Z5417 u86 86),Z1813,Z1813⟩,⟨Z2666,(R (R (R Z6912 u18 18) u82 82) u108 108),Z2666,Z2666⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3876,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1154 u24 24),(R Z5065 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5765 u120 120),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u106 Z3007 106),(R (R Z7191 u18 18) u82 82),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4242 u84 84) u120 120),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1394,(R (R Z5199 u84 84) u86 86),Z1394,Z1394⟩,⟨Z2230,Z6168,Z2230,Z2230⟩,⟨Z3188,(R (R Z7282 u18 18) u82 82),Z3188,Z3188⟩⟩,⟨⟨Z586,Z4506,Z586,Z586⟩,⟨(R u96 Z1542 96),(R Z5312 u84 84),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u49 Z2515 49),(R (R Z6748 u18 18) u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3413,(R Z7724 u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z735 15),(R Z4950 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u40 Z1831 40),Z5511,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u49 Z2706 49),(R Z6990 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3645⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4060 u86 86),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1288,(R Z5087 u86 86),Z1288,Z1288⟩,⟨(R Z2027 u104 104),Z5794,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3061 127),(R (R (R Z7222 u18 18) u82 82) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4302 u86 86) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1430,(R Z5223 u84 84),Z1430,Z1430⟩,⟨Z2262,Z6264,Z2262,Z2262⟩,⟨(R Z3224 u118 118),Z7340,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z621 15),Z4628,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5342 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2538 113),(R Z6816 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3463,(R Z7768 u118 118),Z3463,Z3463⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4976 u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5549,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2776,(R Z7025 u118 118),Z2776,Z2776⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3799,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z993 u18 18) u24 24),Z5020,(R (R Z993 u18 18) u24 24),(R (R Z993 u18 18) u24 24)⟩,⟨Z1920,Z5609,Z1920,Z1920⟩,⟨(R u113 Z2946 113),Z7057,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4122 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1327,(R Z5154 u120 120),Z1327,Z1327⟩,⟨(R u106 Z2115 106),Z5855,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3110,(R (R Z7244 u18 18) u82 82),Z3110,Z3110⟩⟩,⟨⟨Z497,Z4374,Z497,Z497⟩,⟨Z1491,(R Z5250 u84 84),Z1491,Z1491⟩,⟨Z2348,Z6540,Z2348,Z2348⟩,⟨Z3264,(R Z7586 u118 118),Z3264,Z3264⟩⟩,⟨⟨Z689,Z4912,Z689,Z689⟩,⟨Z1786,(R Z5391 u86 86),Z1786,Z1786⟩,⟨(R u113 Z2624 113),(R (R Z6884 u18 18) u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1086,Z5049,Z1086,Z1086⟩,⟨(R u40 Z1937 40),Z5679,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R Z2991 u42 42),(R (R Z7177 u18 18) u82 82),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R Z273 u8 8),(R (R Z4190 u84 84) u86 86),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1371,Z5181,Z1371,Z1371⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z6084 u108 108),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u127 Z3152 127),(R (R Z7262 u18 18) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4438,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1518,(R Z5286 u84 84),Z1518,Z1518⟩,⟨(R u106 Z2391 106),Z6660,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3325,(R Z7683 u118 118),Z3325,Z3325⟩⟩,⟨⟨Z716,(R (R Z4934 u84 84) u120 120),Z716,Z716⟩,⟨Z1818,(R Z5429 u87 87),Z1818,Z1818⟩,⟨Z2671,(R (R Z6916 u18 18) u82 82),Z2671,Z2671⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3880,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1260,(R Z5071 u84 84),Z1260,Z1260⟩,⟨(R Z1975 u118 118),(R Z5776 u120 120),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3013,(R (R Z7196 u18 18) u82 82),Z3013,Z3013⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),(R Z4252 u84 84),(R u79 (R u72 Z335 72) 79),(R u79 (R u72 Z335 72) 79)⟩,⟨Z1402,(R (R (R Z5205 u84 84) u86 86) u120 120),Z1402,Z1402⟩,⟨(R Z2238 u108 108),(R (R Z6188 u18 18) u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3198,(R (R (R Z7286 u18 18) u82 82) u108 108),Z3198,Z3198⟩⟩,⟨⟨Z590,Z4565,Z590,Z590⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5321 u86 86) u87 87),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2526 113),(R (R Z6753 u18 18) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3432,(R Z7732 u118 118),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z748 79),(R Z4954 u87 87),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u40 Z1835 40),Z5519,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2738 113),(R Z6996 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3663⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4068,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1294,Z5105,Z1294,Z1294⟩,⟨(R u48 (R u40 Z2035 40) 48),Z5805,(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨Z3071,(R (R Z7226 u18 18) u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z449 65),(R Z4308 u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u96 Z1439 96),(R Z5229 u84 84),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2301,Z6292,Z2301,Z2301⟩,⟨(R Z3228 u118 118),(R Z7375 u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z645 79),Z4676,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1733 u42 42),(R (R Z5349 u86 86) u120 120),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2543 49),(R Z6824 u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3508,(R Z7794 u118 118),Z3508,Z3508⟩⟩,⟨⟨Z922,Z4981,Z922,Z922⟩,⟨Z1879,Z5554,Z1879,Z1879⟩,⟨Z2806,(R Z7032 u118 118),Z2806,Z2806⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3760,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z963,Z4989,Z963,Z963⟩,⟨Z1900,Z5564,Z1900,Z1900⟩,⟨(R u127 Z2849 127),(R (R Z7040 u18 18) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z182,Z4082,Z182,Z182⟩,⟨Z1304,Z5118,Z1304,Z1304⟩,⟨(R u48 (R u40 Z2047 40) 48),(R Z5814 u120 120),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨Z3086,(R (R Z7232 u18 18) u82 82),Z3086,Z3086⟩⟩,⟨⟨Z470,(R Z4330 u87 87),Z470,Z470⟩,⟨Z1465,(R Z5235 u84 84),Z1465,Z1465⟩,⟨Z2328,Z6348,Z2328,Z2328⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7431,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4704,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u106 Z1749 106),(R Z5374 u86 86),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2569 113),(R Z6834 u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3521,(R Z7843 u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3817,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1027,Z5027,Z1027,Z1027⟩,⟨(R u40 Z1926 40),(R Z5629 u120 120),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u113 Z2956 113),(R Z7113 u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4134,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1338 u82 82),Z5160,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u106 Z2169 106),(R Z5872 u120 120),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R Z3120 u108 108),(R (R Z7249 u18 18) u82 82),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4410 u120 120),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R Z1496 u95 95),(R Z5269 u84 84),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2358,Z6572,Z2358,Z2358⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7644,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z694,Z4920,Z694,Z694⟩,⟨Z1797,(R Z5406 u86 86),Z1797,Z1797⟩,⟨(R u113 Z2636 113),(R (R Z6904 u18 18) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3863,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1102 u18 18) u24 24),(R (R Z5057 u84 84) u86 86),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z1942,Z5753,Z1942,Z1942⟩,⟨Z2998,(R (R (R Z7183 u18 18) u82 82) u108 108),Z2998,Z2998⟩⟩,⟨⟨(R u72 Z286 72),(R Z4214 u84 84),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1383,(R Z5191 u120 120),Z1383,Z1383⟩,⟨Z2193,Z6132,Z2193,Z2193⟩,⟨(R u127 Z3164 127),(R (R Z7268 u18 18) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4466,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u96 Z1529 96),(R Z5301 u84 84),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6684 u108 108) u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3357,Z7694,Z3357,Z3357⟩⟩,⟨⟨(R Z721 u80 80),(R Z4939 u86 86),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u40 Z1824 40),(R Z5467 u87 87),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R (R Z2696 u84 84) u120 120),Z6974,(R (R Z2696 u84 84) u120 120),(R (R Z2696 u84 84) u120 120)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3886,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1273,(R Z5078 u86 86),Z1273,Z1273⟩,⟨(R u40 Z1981 40),Z5782,(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u63 Z3037 63),(R (R Z7201 u18 18) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R Z4278 u86 86),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1410,(R (R Z5212 u84 84) u87 87),Z1410,Z1410⟩,⟨(R u48 Z2249 48),(R (R Z6212 u18 18) u82 82),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3203,(R (R Z7291 u18 18) u82 82),Z3203,Z3203⟩⟩,⟨⟨Z605,Z4584,Z605,Z605⟩,⟨(R u96 (R (R Z1655 u80 80) u95 95) 96),(R Z5331 u86 86),(R u96 (R (R Z1655 u80 80) u95 95) 96),(R u96 (R (R Z1655 u80 80) u95 95) 96)⟩,⟨(R u113 Z2531 113),(R (R (R Z6759 u18 18) u82 82) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3451,Z7744,Z3451,Z3451⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),Z4966,(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨Z1848,(R Z5529 u120 120),Z1848,Z1848⟩,⟨(R Z2750 u118 118),Z7001,(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3764,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z967 u84 84),Z5000,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1907,Z5579,Z1907,Z1907⟩,⟨Z2912,(R (R Z7044 u18 18) u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z195 1),Z4092,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1315,Z5129,Z1315,Z1315⟩,⟨Z2096,Z5826,Z2096,Z2096⟩,⟨Z3093,(R (R (R Z7236 u18 18) u82 82) u118 118),Z3093,Z3093⟩⟩,⟨⟨(R Z484 u42 42),(R Z4348 u87 87),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1478,(R Z5241 u84 84),Z1478,Z1478⟩,⟨Z2339,Z6428,Z2339,Z2339⟩,⟨(R u127 Z3251 127),(R Z7442 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z669,Z4732,Z669,Z669⟩,⟨(R u106 Z1753 106),(R Z5381 u86 86),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2597 49),(R Z6851 u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3531,(R (R Z7848 u108 108) u118 118),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3829,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1070 u86 86) u87 87),Z5034,(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨Z1930,Z5641,Z1930,Z1930⟩,⟨Z2966,(R Z7150 u118 118),Z2966,Z2966⟩⟩,⟨⟨Z244,Z4142,Z244,Z244⟩,⟨Z1343,Z5166,Z1343,Z1343⟩,⟨(R u106 Z2179 106),Z5992,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3124,(R (R Z7254 u18 18) u82 82),Z3124,Z3124⟩⟩,⟨⟨Z512,Z4415,Z512,Z512⟩,⟨Z1505,(R Z5276 u84 84),Z1505,Z1505⟩,⟨Z2368,Z6600,Z2368,Z2368⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z7650 u118 118),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨Z702,(R Z4924 u84 84),Z702,Z702⟩,⟨Z1808,(R Z5411 u86 86),Z1808,Z1808⟩,⟨Z2662,(R (R Z6908 u18 18) u82 82),Z2662,Z2662⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3873,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1148,(R Z5061 u84 84),Z1148,Z1148⟩,⟨Z1957,Z5760,Z1957,Z1957⟩,⟨Z3004,(R (R Z7187 u18 18) u82 82),Z3004,Z3004⟩⟩,⟨⟨Z300,(R Z4230 u84 84),Z300,Z300⟩,⟨(R Z1390 u95 95),(R (R Z5195 u84 84) u86 86),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2211 u47 47),(R Z6152 u108 108),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3177,(R (R (R Z7278 u18 18) u82 82) u108 108),Z3177,Z3177⟩⟩,⟨⟨Z580,Z4490,Z580,Z580⟩,⟨Z1536,(R Z5306 u84 84),Z1536,Z1536⟩,⟨(R u48 (R Z2477 u47 47) 48),(R (R Z6714 u18 18) u82 82),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3378,(R Z7710 u118 118),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z728 15),(R Z4944 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1828,(R Z5486 u87 87),Z1828,Z1828⟩,⟨Z2700,Z6981,Z2700,Z2700⟩,Z3641⟩⟩,⟨⟨⟨Z141,Z4052,Z141,Z141⟩,⟨Z1285,(R Z5083 u86 86),Z1285,Z1285⟩,⟨Z2015,Z5790,Z2015,Z2015⟩,⟨(R u127 Z3051 127),(R (R Z7218 u18 18) u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4292 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1424,(R (R Z5220 u84 84) u87 87),Z1424,Z1424⟩,⟨(R u48 Z2259 48),(R (R (R Z6228 u18 18) u82 82) u118 118),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3215,Z7321,Z3215,Z3215⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z4610 u120 120),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5337 u86 86) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2535 113),(R (R Z6763 u18 18) u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3456,(R (R Z7761 u108 108) u118 118),Z3456,Z3456⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4971,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5545,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2769,Z7012,Z2769,Z2769⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3793,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z980,Z5015,Z980,Z980⟩,⟨Z1917,Z5589,Z1917,Z1917⟩,⟨(R u49 Z2932 49),(R (R Z7050 u18 18) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4112 u120 120),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1321,Z5149,Z1321,Z1321⟩,⟨(R u106 Z2110 106),(R Z5835 u120 120),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3101,(R (R Z7240 u18 18) u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u106 Z492 106),(R Z4364 u87 87),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1482,(R Z5246 u84 84),Z1482,Z1482⟩,⟨Z2344,Z6472,Z2344,Z2344⟩,⟨(R u127 Z3258 127),Z7568,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z682,Z4907,Z682,Z682⟩,⟨Z1765,(R (R Z5387 u86 86) u120 120),Z1765,Z1765⟩,⟨(R u113 Z2621 113),(R (R Z6876 u108 108) u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3842,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1075 u87 87),Z5045,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z1934,(R Z5669 u120 120),Z1934,Z1934⟩,⟨(R Z2988 u42 42),(R (R Z7173 u18 18) u82 82),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R Z270 u8 8),Z4182,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1366,Z5171,Z1366,Z1366⟩,⟨(R (R u106 Z2183 106) u108 108),Z6052,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u63 Z3136 63),(R (R Z7259 u18 18) u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4422,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1509,(R (R Z5282 u84 84) u120 120),Z1509,Z1509⟩,⟨Z2382,(R Z6624 u118 118),Z2382,Z2382⟩,⟨Z3321,(R Z7676 u118 118),Z3321,Z3321⟩⟩,⟨⟨Z706,(R Z4929 u84 84),Z706,Z706⟩,⟨Z1814,(R Z5421 u87 87),Z1814,Z1814⟩,⟨Z2667,(R (R Z6913 u18 18) u82 82),Z2667,Z2667⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3877,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1235,(R Z5067 u84 84),Z1235,Z1235⟩,⟨(R Z1972 u104 104),Z5766,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u106 Z3008 106),(R (R Z7192 u18 18) u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4246 u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1396,(R (R Z5200 u84 84) u86 86),Z1396,Z1396⟩,⟨Z2231,(R (R Z6172 u18 18) u82 82),Z2231,Z2231⟩,⟨Z3194,(R (R (R Z7283 u18 18) u82 82) u108 108),Z3194,Z3194⟩⟩,⟨⟨Z587,Z4508,Z587,Z587⟩,⟨Z1545,(R (R Z5313 u86 86) u87 87),Z1545,Z1545⟩,⟨(R u49 Z2518 49),(R (R Z6749 u18 18) u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3417,(R (R Z7725 u108 108) u118 118),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z738 15),(R Z4951 u86 86),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1832,Z5512,Z1832,Z1832⟩,⟨(R u49 Z2707 49),Z6992,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3647⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4062 u87 87),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1289,(R Z5093 u87 87),Z1289,Z1289⟩,⟨(R Z2028 u104 104),Z5795,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3062 127),(R (R Z7223 u18 18) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4303 u86 86) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 Z1432 96),(R Z5225 u84 84),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R Z2266 u42 42),Z6272,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3225 u118 118),Z7342,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4638 u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5343 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2540 113),Z6817,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3464,(R Z7774 u118 118),Z3464,Z3464⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4977,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1870 u104 104) u108 108),Z5550,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2777,(R Z7027 u108 108),Z2777,Z2777⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3810,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z995 u24 24),Z5021,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1922,Z5611,Z1922,Z1922⟩,⟨(R u113 Z2947 113),(R Z7063 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4124 u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1330,Z5155,Z1330,Z1330⟩,⟨(R u106 Z2116 106),(R Z5860 u120 120),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3112,(R (R Z7245 u18 18) u82 82),Z3112,Z3112⟩⟩,⟨⟨(R u106 Z498 106),Z4384,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1492,(R (R Z5255 u84 84) u120 120),Z1492,Z1492⟩,⟨(R u48 Z2350 48),Z6548,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u63 Z3265 63),Z7604,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z690,Z4915,Z690,Z690⟩,⟨Z1787,(R (R Z5394 u86 86) u120 120),Z1787,Z1787⟩,⟨(R u113 Z2632 113),Z6889,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3858,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1096,Z5050,Z1096,Z1096⟩,⟨(R u40 Z1938 40),Z5685,(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨Z2992,(R (R Z7178 u18 18) u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u72 Z275 72),(R (R Z4194 u84 84) u87 87),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1375,(R Z5184 u120 120),Z1375,Z1375⟩,⟨(R u106 Z2187 106),(R Z6096 u118 118),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u127 Z3153 127),(R (R (R Z7263 u18 18) u82 82) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4448,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1519,(R (R Z5289 u84 84) u120 120),Z1519,Z1519⟩,⟨(R u106 Z2392 106),(R Z6668 u118 118),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3347,(R Z7685 u118 118),Z3347,Z3347⟩⟩,⟨⟨Z717,(R Z4935 u84 84),Z717,Z717⟩,⟨(R u40 Z1819 40),(R Z5437 u87 87),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2681,(R Z6927 u108 108),Z2681,Z2681⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3881,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1262,(R Z5072 u84 84),Z1262,Z1262⟩,⟨(R (R Z1976 u104 104) u118 118),Z5777,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z3018,(R (R (R Z7197 u18 18) u82 82) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4254 u86 86) u87 87),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1403,(R (R Z5206 u84 84) u86 86),Z1403,Z1403⟩,⟨(R Z2240 u108 108),(R (R Z6192 u18 18) u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3199,(R (R Z7287 u18 18) u82 82),Z3199,Z3199⟩⟩,⟨⟨Z591,Z4566,Z591,Z591⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5324 u86 86) u87 87) u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2527 113),(R (R Z6754 u18 18) u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3433,Z7733,Z3433,Z3433⟩⟩,⟨⟨(R u79 Z750 79),(R Z4957 u87 87),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u40 Z1836 40),Z5520,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u113 Z2739 113),Z6997,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3665⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4070,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1295,Z5106,Z1295,Z1295⟩,⟨(R u40 Z2036 40),Z5806,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z3075,(R (R Z7227 u18 18) u82 82),Z3075,Z3075⟩⟩,⟨⟨(R u65 Z450 65),(R Z4310 u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1444 u84 84),(R Z5230 u84 84),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R Z2318 u47 47),Z6300,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R Z3229 u118 118),Z7394,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4684 u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1734 u42 42),(R Z5350 u86 86),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2544 49),Z6826,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3510,(R Z7806 u118 118),Z3510,Z3510⟩⟩,⟨⟨Z924,Z4982,Z924,Z924⟩,⟨Z1885,(R Z5556 u120 120),Z1885,Z1885⟩,⟨(R u63 Z2814 63),(R Z7034 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3761,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z964 u84 84) u87 87),Z4990,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1901,(R Z5574 u120 120),Z1901,Z1901⟩,⟨(R (R Z2855 u87 87) u120 120),(R (R Z7041 u18 18) u82 82),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨(R u72 Z185 72),Z4084,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1307,Z5121,Z1307,Z1307⟩,⟨(R u40 (R Z2053 u8 8) 40),(R Z5815 u120 120),(R u40 (R Z2053 u8 8) 40),(R u40 (R Z2053 u8 8) 40)⟩,⟨Z3087,(R (R (R Z7233 u18 18) u82 82) u108 108),Z3087,Z3087⟩⟩,⟨⟨Z471,(R Z4334 u87 87),Z471,Z471⟩,⟨Z1468,(R Z5237 u84 84),Z1468,Z1468⟩,⟨Z2329,Z6412,Z2329,Z2329⟩,⟨(R u127 Z3248 127),(R Z7432 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4708,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1750,(R Z5376 u86 86),Z1750,Z1750⟩,⟨(R u113 Z2570 113),Z6836,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3524,(R (R Z7844 u108 108) u118 118),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3823,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1048,Z5028,Z1048,Z1048⟩,⟨(R u40 Z1927 40),Z5630,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u113 Z2958 113),(R Z7116 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4136,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1339 u82 82),(R Z5162 u120 120),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u106 Z2170 106),(R (R Z5886 u18 18) u82 82),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z3121 u108 108),(R (R Z7251 u18 18) u82 82),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4412 u120 120),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R Z1497 u95 95),(R Z5271 u84 84),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u48 Z2362 48),Z6580,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7646,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z695,(R (R Z4921 u84 84) u86 86),Z695,Z695⟩,⟨Z1798,(R Z5407 u86 86),Z1798,Z1798⟩,⟨Z2645,(R (R Z6905 u18 18) u82 82),Z2645,Z2645⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3864,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1141,(R (R Z5058 u84 84) u87 87),Z1141,Z1141⟩,⟨Z1943,Z5755,Z1943,Z1943⟩,⟨(R u106 Z3001 106),(R (R Z7184 u18 18) u82 82),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u72 Z288 72),(R Z4216 u84 84),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1387,Z5192,Z1387,Z1387⟩,⟨Z2203,Z6136,Z2203,Z2203⟩,⟨(R u127 Z3165 127),(R (R Z7269 u18 18) u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z562,Z4468,Z562,Z562⟩,⟨(R u96 Z1530 96),(R Z5302 u84 84),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6688 u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3359,(R Z7695 u118 118),Z3359,Z3359⟩⟩,⟨⟨(R Z723 u80 80),(R Z4940 u86 86),(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u40 Z1825 40),(R (R Z5470 u87 87) u120 120),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R Z2697 u84 84),(R Z6977 u108 108),(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3915 u87 87),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1280,(R Z5079 u86 86),Z1280,Z1280⟩,⟨(R u40 Z1983 40),(R Z5786 u120 120),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u127 Z3045 127),(R (R Z7215 u18 18) u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),(R Z4282 u86 86),(R (R (R u72 Z401 72) u80 80) u104 104),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨Z1414,(R (R Z5213 u84 84) u87 87),Z1414,Z1414⟩,⟨Z2250,(R (R (R Z6216 u18 18) u82 82) u108 108),Z2250,Z2250⟩,⟨Z3209,(R (R (R Z7292 u18 18) u82 82) u118 118),Z3209,Z3209⟩⟩,⟨⟨(R Z612 u80 80),Z4590,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1659,(R Z5332 u86 86),Z1659,Z1659⟩,⟨(R u113 Z2532 113),(R (R Z6760 u18 18) u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3452,Z7745,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z759 15),Z4967,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1854,Z5530,Z1854,Z1854⟩,⟨Z2766,(R Z7007 u118 118),Z2766,Z2766⟩,Z3699⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3765,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z969 u87 87),Z5001,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1911,(R Z5584 u120 120),Z1911,Z1911⟩,⟨(R u49 Z2920 49),(R (R Z7045 u18 18) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z199 1),Z4098,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1317,Z5130,Z1317,Z1317⟩,⟨Z2102,(R Z5829 u120 120),Z2102,Z2102⟩,⟨Z3094,(R (R Z7237 u18 18) u82 82),Z3094,Z3094⟩⟩,⟨⟨Z486,(R Z4350 u87 87),Z486,Z486⟩,⟨Z1479,(R Z5242 u84 84),Z1479,Z1479⟩,⟨Z2341,(R Z6444 u118 118),Z2341,Z2341⟩,⟨(R u127 Z3253 127),Z7444,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z671,(R Z4904 u84 84),Z671,Z671⟩,⟨(R u106 Z1755 106),(R Z5382 u86 86),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2598 49),(R Z6854 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3533,(R Z7852 u118 118),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3830,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1071 u86 86) u87 87),Z5035,(R (R Z1071 u86 86) u87 87),(R (R Z1071 u86 86) u87 87)⟩,⟨Z1931,(R Z5650 u120 120),Z1931,Z1931⟩,⟨Z2976,(R Z7163 u108 108),Z2976,Z2976⟩⟩,⟨⟨Z247,Z4154,Z247,Z247⟩,⟨Z1355,Z5167,Z1355,Z1355⟩,⟨(R u106 Z2180 106),Z6008,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u63 Z3125 63),(R (R (R Z7255 u18 18) u82 82) u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4416,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1506,(R Z5277 u84 84),Z1506,Z1506⟩,⟨(R u106 Z2379 106),Z6608,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3317,Z7657,Z3317,Z3317⟩⟩,⟨⟨Z703,(R Z4925 u84 84),Z703,Z703⟩,⟨Z1809,(R (R Z5415 u86 86) u120 120),Z1809,Z1809⟩,⟨Z2664,(R (R Z6909 u18 18) u82 82),Z2664,Z2664⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3874,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1151 u24 24),(R Z5063 u84 84),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z1959,Z5762,Z1959,Z1959⟩,⟨(R u106 Z3005 106),(R (R Z7189 u18 18) u82 82),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4232 u84 84),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1392 u95 95),(R (R Z5196 u84 84) u86 86),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2212 u47 47),Z6156,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3182,(R (R Z7280 u18 18) u82 82),Z3182,Z3182⟩⟩,⟨⟨Z581,Z4492,Z581,Z581⟩,⟨(R u96 Z1538 96),(R (R Z5310 u84 84) u120 120),(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R u49 Z2510 49),(R (R Z6731 u18 18) u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3380,Z7711,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z731 15),(R Z4946 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u40 Z1829 40),(R Z5497 u87 87),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u49 Z2701 49),Z6982,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3642⟩⟩,⟨⟨⟨Z155,(R Z4054 u84 84),Z155,Z155⟩,⟨Z1286,(R (R Z5085 u86 86) u120 120),Z1286,Z1286⟩,⟨(R Z2024 u104 104),Z5791,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3056 127),(R (R Z7219 u18 18) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4294 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u96 Z1426 96),(R (R Z5221 u84 84) u87 87),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u48 Z2260 48),(R (R Z6232 u18 18) u82 82),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3216,Z7333,Z3216,Z3216⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z4612 u120 120),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5338 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2536 113),(R Z6777 u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3458,(R Z7764 u118 118),Z3458,Z3458⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4973,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1867 u104 104),Z5546,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2773,Z7013,Z2773,Z2773⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3794,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z990,(R Z5018 u120 120),Z990,Z990⟩,⟨Z1918,Z5596,Z1918,Z1918⟩,⟨(R u113 Z2940 113),(R (R (R Z7051 u18 18) u82 82) u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z207 1),Z4114,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1324,Z5151,Z1324,Z1324⟩,⟨(R u106 Z2112 106),(R Z5836 u120 120),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3106,(R (R Z7242 u18 18) u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u106 Z495 106),(R Z4366 u87 87),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1483,(R Z5248 u84 84),Z1483,Z1483⟩,⟨Z2345,(R Z6488 u118 118),Z2345,Z2345⟩,⟨(R u127 Z3260 127),(R Z7576 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z685,Z4909,Z685,Z685⟩,⟨Z1770,(R Z5388 u86 86),Z1770,Z1770⟩,⟨(R u113 Z2622 113),(R Z6881 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3539⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3847,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1084,Z5046,Z1084,Z1084⟩,⟨(R u40 Z1935 40),Z5671,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R Z2989 u42 42),(R (R Z7175 u18 18) u82 82),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R Z271 u8 8),Z4184,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1369,Z5178,Z1369,Z1369⟩,⟨(R (R u106 Z2184 106) u108 108),Z6068,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u63 Z3140 63),(R (R (R Z7260 u18 18) u82 82) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4430,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1510,(R Z5283 u84 84),Z1510,Z1510⟩,⟨Z2383,Z6628,Z2383,Z2383⟩,⟨Z3323,(R Z7679 u108 108),Z3323,Z3323⟩⟩,⟨⟨Z714,(R Z4931 u84 84),Z714,Z714⟩,⟨Z1815,(R Z5422 u87 87),Z1815,Z1815⟩,⟨Z2668,(R (R Z6914 u18 18) u82 82),Z2668,Z2668⟩,Z3594⟩⟩,⟨⟨⟨Z113,Z3878,Z113,Z113⟩,⟨Z1236,(R Z5068 u84 84),Z1236,Z1236⟩,⟨(R (R Z1973 u104 104) u118 118),Z5767,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u106 Z3010 106),(R (R Z7193 u18 18) u82 82),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),(R Z4248 u84 84),(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨Z1397,(R (R Z5202 u84 84) u86 86),Z1397,Z1397⟩,⟨(R Z2236 u108 108),(R (R Z6176 u18 18) u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3195,(R (R (R Z7284 u18 18) u82 82) u108 108),Z3195,Z3195⟩⟩,⟨⟨Z588,Z4510,Z588,Z588⟩,⟨(R Z1551 u86 86),(R (R Z5318 u86 86) u87 87),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u49 Z2524 49),(R (R Z6751 u18 18) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3418,(R Z7728 u118 118),Z3418,Z3418⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4952 u87 87),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1833,Z5515,Z1833,Z1833⟩,⟨(R u49 Z2712 49),Z6993,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3649⟩⟩,⟨⟨⟨Z165,(R Z4064 u87 87),Z165,Z165⟩,⟨Z1291,(R Z5094 u87 87),Z1291,Z1291⟩,⟨Z2029,Z5802,Z2029,Z2029⟩,⟨(R u127 Z3063 127),(R (R Z7224 u18 18) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4305 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u96 Z1433 96),(R Z5226 u84 84),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2295,(R Z6276 u108 108),Z2295,Z2295⟩,⟨Z3226,(R Z7348 u108 108),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z631 15),Z4644,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5344 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2541,Z6818,Z2541,Z2541⟩,⟨Z3465,(R Z7785 u118 118),Z3465,Z3465⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4978,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1871,Z5551,Z1871,Z1871⟩,⟨Z2778,(R Z7028 u108 108),Z2778,Z2778⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3811,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z996 u18 18) u24 24),Z5023,(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z1923,(R Z5614 u120 120),Z1923,Z1923⟩,⟨(R u113 Z2952 113),Z7070,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4126 u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1333,Z5156,Z1333,Z1333⟩,⟨Z2135,Z5862,Z2135,Z2135⟩,⟨Z3115,(R (R (R Z7246 u18 18) u82 82) u118 118),Z3115,Z3115⟩⟩,⟨⟨(R u106 Z500 106),Z4386,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1493,(R Z5256 u84 84),Z1493,Z1493⟩,⟨(R u48 Z2351 48),(R Z6552 u108 108),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u63 Z3266 63),Z7622,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z691,Z4916,Z691,Z691⟩,⟨Z1788,(R Z5395 u86 86),Z1788,Z1788⟩,⟨(R u113 Z2633 113),(R Z6896 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3860,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1097 u18 18) u24 24),(R Z5054 u120 120),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨(R u40 Z1939 40),Z5696,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u106 Z2994 106),(R (R Z7179 u18 18) u82 82),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u72 Z277 72),(R Z4198 u84 84),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1376,Z5185,Z1376,Z1376⟩,⟨(R (R u106 Z2188 106) u108 108),Z6100,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u127 Z3154 127),(R (R Z7264 u18 18) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4458 u120 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1520,(R Z5290 u84 84),Z1520,Z1520⟩,⟨(R u106 Z2393 106),Z6672,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3351,(R Z7687 u118 118),Z3351,Z3351⟩⟩,⟨⟨(R Z718 u80 80),(R Z4936 u84 84),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1820,(R Z5441 u87 87),Z1820,Z1820⟩,⟨Z2687,Z6934,Z2687,Z2687⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3882,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1264,(R (R Z5073 u86 86) u87 87),Z1264,Z1264⟩,⟨Z1977,Z5778,Z1977,Z1977⟩,⟨(R u63 Z3024 63),(R (R Z7198 u18 18) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4258 u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1404,(R (R Z5207 u84 84) u86 86),Z1404,Z1404⟩,⟨Z2241,(R (R Z6196 u18 18) u82 82),Z2241,Z2241⟩,⟨Z3200,(R (R (R Z7288 u18 18) u82 82) u118 118),Z3200,Z3200⟩⟩,⟨⟨Z593,Z4568,Z593,Z593⟩,⟨(R u96 (R u88 Z1643 88) 96),(R Z5327 u86 86),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u113 Z2528 113),(R (R Z6755 u18 18) u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3434,(R Z7736 u108 108),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z751 79),(R Z4960 u87 87),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 Z1837 40),Z5522,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2743 113),Z6998,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3666⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4072,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1298,Z5110,Z1298,Z1298⟩,⟨(R u48 (R u40 Z2038 40) 48),(R Z5808 u120 120),(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨Z3079,(R (R Z7228 u18 18) u82 82),Z3079,Z3079⟩⟩,⟨⟨(R u65 Z452 65),(R Z4314 u87 87),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1447,(R (R Z5232 u84 84) u120 120),Z1447,Z1447⟩,⟨(R Z2319 u47 47),Z6301,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u63 Z3232 63),(R Z7395 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4686,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1735,(R Z5354 u86 86),Z1735,Z1735⟩,⟨(R u49 Z2546 49),(R Z6827 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3512,(R (R Z7810 u108 108) u118 118),Z3512,Z3512⟩⟩,⟨⟨Z925,Z4983,Z925,Z925⟩,⟨Z1894,Z5557,Z1894,Z1894⟩,⟨(R u63 Z2815 63),(R Z7036 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3762,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z965 u84 84) u87 87),Z4993,(R (R Z965 u84 84) u87 87),(R (R Z965 u84 84) u87 87)⟩,⟨Z1905,Z5575,Z1905,Z1905⟩,⟨(R u40 Z2871 40),(R (R Z7042 u18 18) u82 82),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R Z191 u84 84),Z4086,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1310 u18 18),Z5125,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2083,Z5816,Z2083,Z2083⟩,⟨Z3088,(R (R Z7234 u18 18) u82 82),Z3088,Z3088⟩⟩,⟨⟨(R Z481 u42 42),(R Z4338 u87 87),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1470,(R Z5238 u84 84),Z1470,Z1470⟩,⟨Z2330,Z6416,Z2330,Z2330⟩,⟨(R u127 Z3249 127),Z7433,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4726 u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1751,(R (R Z5379 u86 86) u120 120),Z1751,Z1751⟩,⟨(R u113 Z2575 113),(R Z6837 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3527,(R Z7845 u108 108),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3826,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1049,Z5030,Z1049,Z1049⟩,⟨(R u40 Z1928 40),Z5631,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2961,(R Z7123 u108 108),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z238 65),Z4138,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1340 u82 82),Z5163,(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R u106 Z2171 106),Z5960,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3122 u108 108),(R (R (R Z7252 u18 18) u82 82) u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u106 Z505 106),Z4413,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R Z1499 u95 95),(R (R Z5274 u84 84) u120 120),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u48 Z2363 48),(R Z6584 u108 108),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u127 Z3291 127),(R Z7647 u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z696,(R (R Z4922 u84 84) u87 87),Z696,Z696⟩,⟨Z1799,(R (R Z5409 u86 86) u120 120),Z1799,Z1799⟩,⟨Z2647,(R (R Z6906 u18 18) u82 82),Z2647,Z2647⟩,Z3575⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3866,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1142,(R Z5059 u84 84),Z1142,Z1142⟩,⟨Z1944,(R Z5758 u120 120),Z1944,Z1944⟩,⟨Z3002,(R (R Z7185 u18 18) u82 82),Z3002,Z3002⟩⟩,⟨⟨Z291,(R Z4218 u84 84),Z291,Z291⟩,⟨(R Z1388 u95 95),(R (R (R Z5193 u84 84) u86 86) u87 87),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2204,Z6140,Z2204,Z2204⟩,⟨(R u127 Z3166 127),(R (R (R Z7270 u18 18) u82 82) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z565,Z4476,Z565,Z565⟩,⟨Z1532,(R (R Z5304 u84 84) u120 120),Z1532,Z1532⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6696 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3372,Z7696,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z726 15),(R Z4942 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1826,(R (R Z5478 u87 87) u120 120),Z1826,Z1826⟩,⟨(R (R Z2698 u84 84) u120 120),Z6979,(R (R Z2698 u84 84) u120 120),(R (R Z2698 u84 84) u120 120)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3918,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1282,(R Z5080 u86 86),Z1282,Z1282⟩,⟨Z1989,(R Z5787 u120 120),Z1989,Z1989⟩,⟨(R u127 Z3049 127),(R (R Z7216 u18 18) u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4284 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u96 Z1421 96),(R (R Z5214 u84 84) u87 87),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2251,(R (R Z6220 u18 18) u82 82),Z2251,Z2251⟩,⟨Z3210,Z7295,Z3210,Z3210⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4592,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5334 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2533 113),(R (R Z6761 u18 18) u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3454,(R Z7746 u118 118),Z3454,Z3454⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4969,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1860,Z5542,Z1860,Z1860⟩,⟨Z2767,Z7010,Z2767,Z2767⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3771,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z978,Z5012,Z978,Z978⟩,⟨Z1912,(R Z5585 u120 120),Z1912,Z1912⟩,⟨(R u49 Z2921 49),(R (R Z7047 u18 18) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z200 1),Z4100,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1318,Z5136,Z1318,Z1318⟩,⟨(R Z2107 u42 42),Z5830,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3096,(R (R Z7238 u18 18) u82 82),Z3096,Z3096⟩⟩,⟨⟨(R u106 Z489 106),(R (R Z4358 u87 87) u120 120),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1480,(R (R Z5244 u84 84) u120 120),Z1480,Z1480⟩,⟨Z2342,Z6448,Z2342,Z2342⟩,⟨(R u127 Z3254 127),(R Z7480 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z676,(R Z4905 u86 86),Z676,Z676⟩,⟨(R u106 Z1756 106),(R Z5384 u86 86),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2606 49),Z6873,(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3831,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1072 u86 86) u87 87),Z5042,(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,⟨Z1932,Z5652,Z1932,Z1932⟩,⟨Z2978,(R Z7164 u108 108),Z2978,Z2978⟩⟩,⟨⟨Z267,Z4168,Z267,Z267⟩,⟨Z1356,(R Z5169 u120 120),Z1356,Z1356⟩,⟨(R u106 Z2181 106),(R Z6012 u108 108),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u63 Z3127 63),(R (R Z7256 u18 18) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4418,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1507,(R Z5279 u84 84),Z1507,Z1507⟩,⟨(R u106 Z2380 106),(R Z6612 u108 108),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3318,(R Z7662 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z704,(R Z4927 u84 84),Z704,Z704⟩,⟨Z1812,(R (R Z5416 u86 86) u120 120),Z1812,Z1812⟩,⟨Z2665,(R (R Z6911 u18 18) u82 82),Z2665,Z2665⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3875,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1153 u24 24),(R Z5064 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1968,Z5763,Z1968,Z1968⟩,⟨Z3006,(R (R Z7190 u18 18) u82 82),Z3006,Z3006⟩⟩,⟨⟨(R u15 Z317 15),(R Z4234 u84 84),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1393 u95 95),(R (R Z5198 u84 84) u86 86),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2214 u47 47),(R Z6164 u118 118),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3184,(R (R (R Z7281 u18 18) u82 82) u118 118),Z3184,Z3184⟩⟩,⟨⟨Z585,(R Z4502 u120 120),Z585,Z585⟩,⟨(R u96 Z1539 96),(R (R Z5311 u84 84) u120 120),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u49 Z2511 49),(R Z6746 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3412,(R Z7723 u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4949 u86 86) u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u40 Z1830 40),(R (R Z5506 u87 87) u120 120),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u49 Z2705 49),(R Z6987 u108 108),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3644⟩⟩,⟨⟨⟨Z161,(R Z4058 u86 86),Z161,Z161⟩,⟨Z1287,(R Z5086 u86 86),Z1287,Z1287⟩,⟨(R Z2025 u104 104),(R Z5793 u120 120),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3057 127),(R (R Z7221 u18 18) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4301 u86 86) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u96 Z1427 96),(R Z5222 u84 84),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u48 Z2261 48),Z6236,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3222,(R Z7338 u108 108),Z3222,Z3222⟩⟩,⟨⟨Z618,Z4616,Z618,Z618⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5339 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2537 113),Z6812,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3460,(R Z7766 u118 118),Z3460,Z3460⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4974,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1868 u108 108),(R Z5548 u120 120),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2774,(R Z7014 u118 118),Z2774,Z2774⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3797,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z992 u18 18) u24 24),Z5019,(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z1919,Z5608,Z1919,Z1919⟩,⟨(R u113 Z2943 113),(R (R Z7052 u18 18) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z213 1),Z4116,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1326,Z5152,Z1326,Z1326⟩,⟨(R u106 Z2113 106),Z5837,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3108,(R (R (R Z7243 u18 18) u82 82) u108 108),Z3108,Z3108⟩⟩,⟨⟨Z496,Z4370,Z496,Z496⟩,⟨Z1490,(R Z5249 u84 84),Z1490,Z1490⟩,⟨Z2347,Z6500,Z2347,Z2347⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7577,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z688,Z4911,Z688,Z688⟩,⟨Z1783,(R Z5389 u86 86),Z1783,Z1783⟩,⟨(R u113 Z2623 113),(R Z6883 u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3848,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1085,(R Z5048 u120 120),Z1085,Z1085⟩,⟨(R u40 Z1936 40),Z5678,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R Z2990 u42 42),(R (R Z7176 u18 18) u82 82),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z272,Z4186,Z272,Z272⟩,⟨Z1370,(R Z5180 u120 120),Z1370,Z1370⟩,⟨(R (R u106 Z2185 106) u108 108),Z6080,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u127 Z3151 127),(R (R Z7261 u18 18) u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4432,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1517,(R Z5284 u84 84),Z1517,Z1517⟩,⟨Z2384,(R Z6656 u108 108),Z2384,Z2384⟩,⟨Z3324,(R (R Z7680 u108 108) u118 118),Z3324,Z3324⟩⟩,⟨⟨Z715,(R Z4932 u84 84),Z715,Z715⟩,⟨Z1817,(R Z5425 u87 87),Z1817,Z1817⟩,⟨Z2670,(R (R (R Z6915 u18 18) u82 82) u118 118),Z2670,Z2670⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3879,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1259,(R (R Z5070 u84 84) u120 120),Z1259,Z1259⟩,⟨(R (R Z1974 u104 104) u118 118),Z5774,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u106 Z3011 106),(R (R Z7194 u18 18) u82 82),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),(R Z4250 u84 84),(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨Z1398,(R (R Z5203 u84 84) u86 86),Z1398,Z1398⟩,⟨(R Z2237 u108 108),(R (R Z6184 u18 18) u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3197,(R (R (R (R Z7285 u18 18) u82 82) u108 108) u118 118),Z3197,Z3197⟩⟩,⟨⟨Z589,Z4512,Z589,Z589⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5319 u86 86) u87 87),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2525 113),(R (R Z6752 u18 18) u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3420,(R Z7730 u118 118),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z747 79),(R Z4953 u87 87),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1834,(R Z5518 u120 120),Z1834,Z1834⟩,⟨(R u49 Z2719 49),Z6995,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3661⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4066,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1292,(R Z5100 u87 87),Z1292,Z1292⟩,⟨(R u48 (R u40 Z2032 40) 48),(R Z5804 u120 120),(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨Z3068,(R (R (R Z7225 u18 18) u82 82) u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z447 65),(R Z4306 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1436,(R Z5227 u84 84),Z1436,Z1436⟩,⟨Z2300,(R Z6288 u118 118),Z2300,Z2300⟩,⟨(R Z3227 u118 118),(R Z7351 u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z634 15),Z4648,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1712,(R Z5346 u86 86),Z1712,Z1712⟩,⟨(R u49 Z2542 49),Z6819,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3505,(R Z7788 u108 108),Z3505,Z3505⟩⟩,⟨⟨Z917,Z4979,Z917,Z917⟩,⟨Z1873,Z5553,Z1873,Z1873⟩,⟨Z2779,(R (R Z7029 u108 108) u118 118),Z2779,Z2779⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3813,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,Z5024,Z1023,Z1023⟩,⟨Z1924,Z5615,Z1924,Z1924⟩,⟨(R u113 Z2953 113),Z7095,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4130 u87 87),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1335 u82 82),Z5157,(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R u106 Z2167 106),(R Z5866 u120 120),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R Z3118 u108 108),(R (R Z7247 u18 18) u82 82),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u106 Z501 106),Z4400,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R Z1494 u95 95),(R Z5257 u84 84),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u48 Z2352 48),Z6556,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7641 u118 118),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨Z692,(R Z4918 u120 120),Z692,Z692⟩,⟨Z1789,(R Z5396 u86 86),Z1789,Z1789⟩,⟨(R u113 Z2634 113),(R (R Z6901 u18 18) u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3861,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1098 u18 18) u24 24),(R Z5055 u120 120),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨(R u40 Z1940 40),(R Z5705 u120 120),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2995,(R (R Z7180 u18 18) u82 82),Z2995,Z2995⟩⟩,⟨⟨Z282,(R Z4202 u84 84),Z282,Z282⟩,⟨Z1377,Z5186,Z1377,Z1377⟩,⟨Z2189,(R (R Z6104 u18 18) u82 82),Z2189,Z2189⟩,⟨(R u127 Z3162 127),(R (R Z7266 u18 18) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4462,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1521 u32 32),(R Z5291 u84 84),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2394,(R Z6676 u108 108),Z2394,Z2394⟩,⟨Z3352,Z7689,Z3352,Z3352⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4937 u86 86) u87 87),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1821,(R Z5445 u87 87),Z1821,Z1821⟩,⟨(R Z2694 u120 120),Z6971,(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3883,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1267,(R Z5074 u86 86),Z1267,Z1267⟩,⟨(R u40 Z1978 40),(R Z5780 u120 120),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u63 Z3025 63),(R (R Z7199 u18 18) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R Z4262 u86 86),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1408,(R (R Z5208 u84 84) u87 87),Z1408,Z1408⟩,⟨(R u48 Z2247 48),(R (R Z6200 u18 18) u82 82),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3201,(R (R Z7289 u18 18) u82 82),Z3201,Z3201⟩⟩,⟨⟨Z594,Z4572,Z594,Z594⟩,⟨(R u96 (R u88 Z1647 88) 96),(R Z5328 u86 86),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u113 Z2529 113),(R (R Z6756 u18 18) u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3437,(R Z7739 u118 118),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4963 u87 87) u120 120),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1838,Z5523,Z1838,Z1838⟩,⟨(R u113 Z2744 113),(R Z6999 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u72 Z178 72),Z4074,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1300,(R Z5112 u120 120),Z1300,Z1300⟩,⟨(R u48 (R u40 Z2041 40) 48),Z5809,(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨Z3080,(R (R Z7229 u18 18) u82 82),Z3080,Z3080⟩⟩,⟨⟨Z459,(R Z4318 u87 87),Z459,Z459⟩,⟨Z1452,(R Z5233 u84 84),Z1452,Z1452⟩,⟨Z2326,Z6328,Z2326,Z2326⟩,⟨(R u63 Z3237 63),Z7423,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4688,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1736 u42 42),(R (R Z5360 u86 86) u120 120),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2547 49),Z6829,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3515,(R Z7813 u118 118),Z3515,Z3515⟩⟩,⟨⟨Z926,Z4985,Z926,Z926⟩,⟨Z1896,Z5558,Z1896,Z1896⟩,⟨(R u63 Z2826 63),(R (R Z7037 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3758⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34715 ok34715)
