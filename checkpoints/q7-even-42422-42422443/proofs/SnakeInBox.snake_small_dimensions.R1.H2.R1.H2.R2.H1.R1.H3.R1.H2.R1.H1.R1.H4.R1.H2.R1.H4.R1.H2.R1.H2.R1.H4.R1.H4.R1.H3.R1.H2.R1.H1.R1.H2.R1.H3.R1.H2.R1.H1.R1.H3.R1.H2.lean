import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s26263 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3293529) (lf 8707809066472044118084) (lf 155653)) (node (lf 127005875314855) (lf 136347495530520) (lf 127005875314855) (lf 127005875314855)) (node (lf 7047094281) (lf 76972189679628) (lf 7047094281) (lf 7047094281)) (node (lf 1135039063399416036) (lf 8707691942095406694412) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 92368641532036) (lf 107215269134360) (lf 92368641532036) (lf 92368641532036)) (node (lf 4094042125) (lf 9150666010240467468316) (lf 4094042125) (lf 4094042125)) (node (lf 16174948497) (lf 134153237332016) (lf 16174948497) (lf 16174948497)) (node (lf 139104933028053) (lf 765702100633337892) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10403094675) (lf 116561319460940) (lf 10403094675) (lf 10403094675)) (node (lf 1098979476094877844) (lf 9150539919346505515054) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 8120868889) (lf 630578718649188360) (lf 8120868889) (lf 8120868889)) (node (lf 114852565098911132447113276) (lf 828755793951522858) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 121506840682637) (lf 7896134284241535614992) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564859) (lf 1117009263874179148) (lf 1564859) (lf 1564859)) (node (lf 1892547) (lf 990866690986704904) (lf 1892547) (lf 1892547)) (node (lf 3326229) (lf 134148204068912) (lf 3326229) (lf 3326229)))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 8707854105766852788298) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 1135024762163740696) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928820162635) (lf 105013293056020) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040911023) (lf 891789699013197836) (lf 16040911023) (lf 16040911023))) (node (node (lf 42333143965709) (lf 837759151358033948) (lf 42333143965709) (lf 42333143965709)) (node (lf 1071961176664260774) (lf 9150422822457658785832) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6241820755) (lf 111057050353724) (lf 6241820755) (lf 6241820755)) (node (lf 16577880279) (lf 1098968476816900132) (lf 16577880279) (lf 16577880279))) (node (node (lf 14295408787) (lf 1117012567442522202) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651925142) (lf 8855392018564662329398) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 990912328639266970) (lf 6789140484234552836104) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 1056863) (lf 8707755008982864412714) (lf 1056863) (lf 1056863))) (node (node (lf 1319063) (lf 864776894657298456) (lf 1319063) (lf 1319063)) (node (lf 1597507) (lf 9298122896727891165262) (lf 1597507) (lf 1597507)) (node (lf 7852564549) (lf 936823496263729160) (lf 7852564549) (lf 7852564549)) (node (lf 3326245) (lf 7674728341350577111096) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074117765) (lf 3375485) (lf 11074117765) (lf 11074117765)) (node (lf 828755251310133384) (lf 7822203199355556839452) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 59928551661581) (lf 945846088077295652) (lf 59928551661581) (lf 59928551661581)) (node (lf 141303419347153) (lf 7453250299084138692628) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 9731956875) (lf 878307492130979886) (lf 9731956875) (lf 9731956875)) (node (lf 7583834161) (lf 8043708250025619996712) (lf 7583834161) (lf 7583834161)) (node (lf 64327672045589) (lf 1062957271447494724) (lf 64327672045589) (lf 64327672045589)) (node (lf 1153058410315284664) (lf 891802893152731172) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1677893641) (lf 7084252365015470014480) (lf 1677893641) (lf 1677893641)) (node (lf 16711622839) (lf 954868679756578880) (lf 16711622839) (lf 16711622839)) (node (lf 12839352759550854397980) (lf 765686706665242632) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 1153058960071049406) (lf 120952453562416) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 10805813393) (lf 981877083783626776) (lf 10805813393) (lf 10805813393)) (node (lf 1026937276495052932) (lf 9298239994716249522262) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911015) (lf 738667308729532428) (lf 16040911015) (lf 16040911015)) (node (lf 3391803) (lf 936856480001851452) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355901063) (lf 878301992559493136) (lf 13355901063) (lf 13355901063)) (node (lf 1053937981793255562) (lf 9150449837458353291292) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1071971074416623758) (lf 105014769811498) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16846315699) (lf 7748515297854340235284) (lf 16846315699) (lf 16846315699))) (node (node (lf 114908697059469) (lf 963877535123947578) (lf 114908697059469) (lf 114908697059469)) (node (lf 102816619585683) (lf 7084369475098456277038) (lf 102816619585683) (lf 102816619585683)) (node (lf 1098999269653250196) (lf 115455701016658) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16846250171) (lf 828753594928267302) (lf 16846250171) (lf 16846250171))) (node (node (lf 1286173) (lf 9150368766067990708240) (lf 1286173) (lf 1286173)) (node (lf 9224227823600260169882) (lf 8855401031261475225664) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832771233) (lf 74773770403848) (lf 14832771233) (lf 14832771233)) (node (lf 2105537) (lf 936859778536783920) (lf 2105537) (lf 2105537))) (node (node (lf 6778331173) (lf 1116992771199516696) (lf 6778331173) (lf 6778331173)) (node (lf 7047012421) (lf 74773166522376) (lf 7047012421) (lf 7047012421)) (node (lf 15906726059) (lf 828739301008605196) (lf 15906726059) (lf 15906726059)) (node (lf 3342661) (lf 1098993765584617532) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204357) (lf 3490139) (lf 9003002007648207601732) (lf 1204357)) (node (lf 8486322021408760414342) (lf 981897974504865816) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 50032947060747) (lf 882782499154460684) (lf 50032947060747) (lf 50032947060747)) (node (lf 138554573168868) (lf 936825693676208140) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 9597722763) (lf 116561319460888) (lf 9597722763) (lf 9597722763)) (node (lf 7315365925) (lf 783718699239850024) (lf 7315365925) (lf 7315365925)) (node (lf 102158438002440724053245970) (lf 101161445589048) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104664461525) (lf 765702103586127908) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14161207443) (lf 138551552344140) (lf 14161207443) (lf 14161207443)) (node (lf 31339772796967) (lf 9298239972726016966702) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398278219) (lf 8117197971152999383048) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067180253) (lf 8117396148228301717546) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 990879889489084564) (lf 8043735258429244735504) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 35738222010417) (lf 1117010363385823308) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925283) (lf 7305793433487435923464) (lf 1925283) (lf 1925283)) (node (lf 3440925) (lf 945853783786094642) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483101701) (lf 3482023) (lf 1098993765584797778) (lf 2483101701)) (node (lf 31338833158153) (lf 1135043453861691416) (lf 31338833158153) (lf 31338833158153)) (node (lf 42336231399437) (lf 105013293416468) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129722695761) (lf 909804097522712588) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 86321394720901) (lf 927848736091652124) (lf 86321394720901) (lf 86321394720901)) (node (lf 4362477615) (lf 7822284270745919422504) (lf 4362477615) (lf 4362477615)) (node (lf 51132995625029) (lf 12818645052) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577650871) (lf 882795691481989156) (lf 16577650871) (lf 16577650871))) (node (node (lf 954848892909928580) (lf 1135043458626453624) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35737953558569) (lf 9298276005921082507318) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810525) (lf 7453223270889304653832) (lf 1810525) (lf 1810525)) (node (lf 909407) (lf 9003074050948594499626) (lf 909407) (lf 909407))) (node (node (lf 1269903) (lf 963856087935844376) (lf 1269903) (lf 1269903)) (node (lf 680003) (lf 9150666037728258162766) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 1062924286098735112) (lf 15906676933) (lf 15906676933)) (node (lf 3457325) (lf 8707746009480191049784) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221798021) (lf 3506557) (lf 13221798021) (lf 13221798021)) (node (lf 101166412513416) (lf 7822239228152575868956) (lf 101166412513416) (lf 101166412513416)) (node (lf 1695823) (lf 1062939679261188132) (lf 1695823) (lf 1695823)) (node (lf 140753663525072) (lf 81367887380500) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 11745222795) (lf 981891932828155950) (lf 11745222795) (lf 11745222795)) (node (lf 62125695639569) (lf 8855392010868080934952) (lf 62125695639569) (lf 62125695639569)) (node (lf 121510330785941) (lf 990900776048754758) (lf 121510330785941) (lf 121510330785941)) (node (lf 140754200461496) (lf 8707800041680603316260) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 3959660571) (lf 9150287701274697891856) (lf 3959660571) (lf 3959660571)) (node (lf 16711622825) (lf 1116998268757835840) (lf 16711622825) (lf 16711622825)) (node (lf 14832853149) (lf 7305676339897124077576) (lf 14832853149) (lf 14832853149)) (node (lf 8658034801) (lf 891820483057057840) (lf 8658034801) (lf 8658034801))) (node (node (lf 1319057) (lf 819750793317302296) (lf 1319057) (lf 1319057)) (node (lf 6912925767) (lf 860264503768612872) (lf 6912925767) (lf 6912925767)) (node (lf 1108016365720617126) (lf 7674584201973245181964) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3350935) (lf 1062957271447273532) (lf 3350935) (lf 3350935)))) (node (node (node (lf 22541666230281) (lf 954870333050617872) (lf 22541666230281) (lf 22541666230281)) (node (lf 4094042155) (lf 963856087936237596) (lf 4094042155) (lf 4094042155)) (node (lf 62127843434573) (lf 105015708942384) (lf 62127843434573) (lf 62127843434573)) (node (lf 68727597867093) (lf 8117513229723985657876) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 114909770817677) (lf 107215269232704) (lf 114909770817677) (lf 114909770817677)) (node (lf 12416606357) (lf 7822257252446690033710) (lf 12416606357) (lf 12416606357)) (node (lf 135804116164759) (lf 1062970465587028060) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727732084829) (lf 936839987327369254) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 51131384569877) (lf 864770298393133072) (lf 51131384569877) (lf 51131384569877)) (node (lf 4094124061) (lf 9150666030031676768320) (lf 4094124061) (lf 4094124061)) (node (lf 140752254009504) (lf 801715507442368520) (lf 140752254009504) (lf 140752254009504)) (node (lf 3285391) (lf 945870276460675120) (lf 3285391) (lf 3285391))) (node (node (lf 15369281669) (lf 105558217064472) (lf 15369281669) (lf 15369281669)) (node (lf 5436399625) (lf 909801897895477256) (lf 5436399625) (lf 5436399625)) (node (lf 16846250155) (lf 909804095509233676) (lf 16846250155) (lf 16846250155)) (node (lf 3391821) (lf 134148204068924) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1204359) (lf 3277149) (lf 909835983359918150) (lf 1204359)) (node (lf 31338833174565) (lf 963886874261880856) (lf 31338833174565) (lf 31338833174565)) (node (lf 99740291233316286277107722) (lf 76972794044428) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7449731119) (lf 1098955282677465100) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476787339) (lf 131952334995480) (lf 11476787339) (lf 11476787339)) (node (lf 1433647) (lf 7084369471799921393704) (lf 1433647) (lf 1433647)) (node (lf 118211795902611) (lf 909832140437930040) (lf 118211795902611) (lf 118211795902611)) (node (lf 2023543) (lf 882795691481890852) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 1135020368882270286) (lf 1220629) (lf 1220629)) (node (lf 101717107957911) (lf 7822284278442500816950) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439179) (lf 6051198663690790535176) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445872513900345131228) (lf 891806189405831210) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 270363) (lf 8855419019271705673744) (lf 270363) (lf 270363)) (node (lf 96718788228421268288241696) (lf 1135026961187029068) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1876069) (lf 882780300735184904) (lf 1876069) (lf 1876069)) (node (lf 3408159) (lf 891813885987225656) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483200005) (lf 3277173) (lf 2483200005) (lf 2483200005)) (node (lf 57728186064937) (lf 7822176177757792567324) (lf 57728186064937) (lf 57728186064937)) (node (lf 51132727140421) (lf 105014366699556) (lf 51132727140421) (lf 51132727140421)) (node (lf 62129454063665) (lf 8707854071681992327180) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 85771571798154) (lf 1116999920441557020) (lf 85771571798154) (lf 85771571798154)) (node (lf 62125695688745) (lf 9150449844055423057960) (lf 62125695688745) (lf 62125695688745)) (node (lf 64327135158293) (lf 891820491177246788) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121131113) (lf 90166933291044) (lf 8121131113) (lf 8121131113))) (node (node (lf 5838921751) (lf 864770297587499024) (lf 5838921751) (lf 5838921751)) (node (lf 66524279136297) (lf 8855301948771138011194) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718605901) (lf 9002749773083725561864) (lf 68725718605901) (lf 68725718605901)) (node (lf 2105583) (lf 936849882931986480) (lf 2105583) (lf 2105583))) (node (node (lf 855771900466610318) (lf 783718697226534936) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1728707) (lf 9150548947436481200212) (lf 1728707) (lf 1728707)) (node (lf 15369543845) (lf 666609713886167052) (lf 15369543845) (lf 15369543845)) (node (lf 3277107) (lf 8707773031077955321912) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4764803079) (lf 3408255) (lf 4764803079) (lf 4764803079)) (node (lf 7181033515) (lf 7822257242551085383708) (lf 7181033515) (lf 7181033515)) (node (lf 100949364644900102929432590) (lf 105014501015590) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7718199347) (lf 990873288056373268) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892968591) (lf 1135002774548742190) (lf 13892968591) (lf 13892968591)) (node (lf 63225878470707) (lf 9150548923247225389096) (lf 63225878470707) (lf 63225878470707)) (node (lf 134705007206597) (lf 1098987173548294214) (lf 134705007206597) (lf 134705007206597)) (node (lf 8255135803) (lf 1062939679261524004) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537361547) (lf 7822176171160722800656) (lf 10537361547) (lf 10537361547)) (node (lf 32439015923739) (lf 8043708263219759530048) (lf 32439015923739) (lf 32439015923739)) (node (lf 16980353237) (lf 8707628889501600137224) (lf 16980353237) (lf 16980353237)) (node (lf 17249050865) (lf 990899676335603760) (lf 17249050865) (lf 17249050865))) (node (node (lf 319523) (lf 1080959575597105176) (lf 319523) (lf 319523)) (node (lf 118211393151111) (lf 738665112055087112) (lf 118211393151111) (lf 118211393151111)) (node (lf 8121032745) (lf 747674507984289804) (lf 8121032745) (lf 8121032745)) (node (lf 3473729) (lf 108858631045180) (lf 3473729) (lf 3473729)))) (node (node (node (lf 79790579942186610048679940) (lf 1116999919636250640) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 2885984269) (lf 1134992876326453276) (lf 2885984269) (lf 2885984269)) (node (lf 62127843434513) (lf 111057050353712) (lf 62127843434513) (lf 62127843434513)) (node (lf 13724936101522781798484) (lf 1062930883168501780) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 936836693155233932) (lf 981891934036115520) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 16443138197) (lf 9150449847353957941294) (lf 16443138197) (lf 16443138197)) (node (lf 135254360244374) (lf 134153237332072) (lf 135254360244374) (lf 135254360244374)) (node (lf 68727329366109) (lf 1062940778773151782) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127663781805736280076) (lf 8855301925681393827856) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8389140541) (lf 963883575726948428) (lf 8389140541) (lf 8389140541)) (node (lf 106994141370981130044981282) (lf 8117396129536604045320) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375377) (lf 1098992666072973360) (lf 3375377) (lf 3375377))) (node (node (lf 30239321546759) (lf 1080969471201902616) (lf 30239321546759) (lf 30239321546759)) (node (lf 663621) (lf 990866691188293640) (lf 663621) (lf 663621)) (node (lf 8389501035) (lf 76972793659404) (lf 8389501035) (lf 8389501035)) (node (lf 3457359) (lf 891820485338775620) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1335435) (lf 3162467) (lf 8707854103567829532742) (lf 1335435)) (node (lf 26940786663433) (lf 1135023662652096536) (lf 26940786663433) (lf 26940786663433)) (node (lf 1053955576127045770) (lf 860280997248581652) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194287) (lf 8117450174931155845132) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624500363) (lf 138551552344088) (lf 13624500363) (lf 13624500363)) (node (lf 96218744414351) (lf 8855256902879259574312) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929188018558074372242) (lf 1098983324787834936) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130803) (lf 945846087204601892) (lf 16712130803) (lf 16712130803))) (node (node (lf 10182981046450943836164) (lf 981902379597906006) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135801968418983) (lf 981884780365316150) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510733373595) (lf 8707529810309797806088) (lf 121510733373595) (lf 121510733373595)) (node (lf 1139548161054703836) (lf 7305793452179133595690) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 778267) (lf 9298275985030361579536) (lf 778267) (lf 778267)) (node (lf 140750441922744) (lf 7896161339924160348238) (lf 140750441922744) (lf 140750441922744)) (node (lf 7047258149) (lf 891787499989942280) (lf 7047258149) (lf 7047258149)) (node (lf 3178789) (lf 101162049568824) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000343173) (lf 3449251) (lf 10000343173) (lf 10000343173)) (node (lf 101716168335525) (lf 9150341751067296202780) (lf 101716168335525) (lf 101716168335525)) (node (lf 51132727140365) (lf 882795693293994020) (lf 51132727140365) (lf 51132727140365)) (node (lf 111225898279995991998988336) (lf 738671709728833556) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 5301739535) (lf 1134999476013858856) (lf 5301739535) (lf 5301739535)) (node (lf 4362477609) (lf 1080956277062467624) (lf 4362477609) (lf 4362477609)) (node (lf 7852433477) (lf 990899676537126980) (lf 7852433477) (lf 7852433477)) (node (lf 113643749955258445950943288) (lf 7453367401470543560740) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14429642887) (lf 1116971880478343184) (lf 14429642887) (lf 14429642887)) (node (lf 66524816023577) (lf 9298113878533520130106) (lf 66524816023577) (lf 66524816023577)) (node (lf 51132995575837) (lf 6789149491433807593480) (lf 51132995575837) (lf 51132995575837)) (node (lf 2056383) (lf 1098979471933243440) (lf 2056383) (lf 2056383))) (node (node (lf 4362346525) (lf 92364077334552) (lf 4362346525) (lf 4362346525)) (node (lf 125908377182341) (lf 9298276022413756923988) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047274535) (lf 9002677717688710758412) (lf 7047274535) (lf 7047274535)) (node (lf 3424567) (lf 8707854095871248138296) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355786375) (lf 95668450910254) (lf 13355786375) (lf 13355786375)) (node (lf 129205167055019) (lf 864776895462899740) (lf 129205167055019) (lf 129205167055019)) (node (lf 131405666967751) (lf 105014769451050) (lf 131405666967751) (lf 131405666967751)) (node (lf 16443662515) (lf 882786895388966932) (lf 16443662515) (lf 16443662515))) (node (node (lf 82209907429036952849072140) (lf 1116999922186387510) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12282388627) (lf 9298140890235679752232) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653364932) (lf 1062963868517261392) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16980598971) (lf 8707628905994274553894) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698111123) (lf 9297915697060171284496) (lf 14698111123) (lf 14698111123)) (node (lf 855786745484361882) (lf 7896161332227578953792) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 778331) (lf 882780298319101960) (lf 778331) (lf 778331)) (node (lf 2105593) (lf 936857579513495600) (lf 2105593) (lf 2105593))) (node (node (lf 1400995) (lf 100060658843672) (lf 1400995) (lf 1400995)) (node (lf 1035945575395639430) (lf 860285394489851912) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315742763) (lf 7231889365801174908940) (lf 7315742763) (lf 7315742763)) (node (lf 3178821) (lf 111057654333500) (lf 3178821) (lf 3178821)))) (node (node (node (lf 79174032212100) (lf 107214061027352) (lf 79174032212100) (lf 79174032212100)) (node (lf 7315218445) (lf 9150539909450900865052) (lf 7315218445) (lf 7315218445)) (node (lf 7583965201) (lf 12818645040) (lf 7583965201) (lf 7583965201)) (node (lf 139104664576213) (lf 747687702123823140) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3422724115) (lf 1135012670153392192) (lf 3422724115) (lf 3422724115)) (node (lf 16443023509) (lf 1116988373153185838) (lf 16443023509) (lf 16443023509)) (node (lf 712729) (lf 6051162634893771505672) (lf 712729) (lf 712729)) (node (lf 114852675792889672658419804) (lf 93465468076074) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 121506572230805) (lf 981863889644388368) (lf 121506572230805) (lf 121506572230805)) (node (lf 516155) (lf 1135020364117164108) (lf 516155) (lf 516155)) (node (lf 1876163) (lf 891787497708158984) (lf 1876163) (lf 1876163)) (node (lf 3522833) (lf 120953259130928) (lf 3522833) (lf 3522833))) (node (node (lf 100617059377319) (lf 116553870311448) (lf 100617059377319) (lf 100617059377319)) (node (lf 565257) (lf 1098983321566609416) (lf 565257) (lf 565257)) (node (lf 8389501005) (lf 7305739392490930634764) (lf 8389501005) (lf 8389501005)) (node (lf 3227987) (lf 8117477227315245695044) (lf 3227987) (lf 3227987)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 9002956971651933814852) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 138546787221528) (lf 127005875364007) (lf 127005875364007)) (node (lf 860169) (lf 860288693293219852) (lf 860169) (lf 860169)) (node (lf 131957302051044) (lf 882782497342455820) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1138699) (lf 10939367448) (lf 1138699) (lf 1138699)) (node (lf 7315365937) (lf 9298239962830412316700) (lf 7315365937) (lf 7315365937)) (node (lf 131955422773392) (lf 134148203995184) (lf 131955422773392) (lf 131955422773392)) (node (lf 16980582645) (lf 7231889378995314442276) (lf 16980582645) (lf 16980582645))) (node (node (lf 12013707411) (lf 117660831105100) (lf 12013707411) (lf 12013707411)) (node (lf 134152365310100) (lf 9298113871936450363438) (lf 134152365310100) (lf 134152365310100)) (node (lf 991257) (lf 7231754255613330292744) (lf 991257) (lf 991257)) (node (lf 114852675792886373586534460) (lf 7231952432688632627242) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121506572181645) (lf 8043708236831480463376) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564855) (lf 1135023662652096588) (lf 1564855) (lf 1564855)) (node (lf 1892515) (lf 74773770502152) (lf 1892515) (lf 1892515)) (node (lf 3424537) (lf 1099008059235991600) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1089541) (lf 3375473) (lf 1062960569982451786) (lf 1089541)) (node (lf 31339370061861) (lf 1117012562409111576) (lf 31339370061861) (lf 31339370061861)) (node (lf 44535388921869) (lf 882786897200971796) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040714415) (lf 8707754992490189996044) (lf 16040714415) (lf 16040714415))) (node (node (lf 5167521805) (lf 864780749122306076) (lf 5167521805) (lf 5167521805)) (node (lf 1071961176664260750) (lf 9297996775047603634216) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5704933445) (lf 114355585286204) (lf 5704933445) (lf 5704933445)) (node (lf 16577880247) (lf 828752495416639524) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537312389) (lf 1135026965952036954) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651826838) (lf 9150539923744552026166) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126020867820241050) (lf 738665109706276872) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 1007727) (lf 8707773023381373927466) (lf 1007727) (lf 1007727))) (node (node (lf 1319055) (lf 85767007469592) (lf 1319055) (lf 1319055)) (node (lf 565315) (lf 8855419053356566134862) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 945830695518486536) (lf 7852564517) (lf 7852564517)) (node (lf 3424553) (lf 7748515317645549535288) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13221601413) (lf 3391869) (lf 13221601413) (lf 13221601413)) (node (lf 101166412513444) (lf 8855220867485170778140) (lf 101166412513444) (lf 101166412513444)) (node (lf 59929625468941) (lf 990882084351082532) (lf 59929625468941) (lf 59929625468941)) (node (lf 140753663541484) (lf 8117333085738890510356) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9731956871) (lf 107214061273134) (lf 9731956871) (lf 9731956871)) (node (lf 7583703057) (lf 8855364989270316662824) (lf 7583703057) (lf 7583703057)) (node (lf 64327135043605) (lf 1098986074036666436) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153058410315284664) (lf 8707755005684329529380) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3825410069) (lf 702640711807500304) (lf 3825410069) (lf 3825410069)) (node (lf 136901614297257) (lf 963875879145537600) (lf 136901614297257) (lf 136901614297257)) (node (lf 12839492372788973043740) (lf 6789167505832317108232) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8658067577) (lf 6979813424) (lf 8658067577) (lf 8658067577))) (node (node (lf 12953329821) (lf 1080956277062172696) (lf 12953329821) (lf 12953329821)) (node (lf 1026937276495052932) (lf 9298276023513268551766) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577781959) (lf 7231862344203410636812) (lf 16577781959) (lf 16577781959)) (node (lf 3440955) (lf 945863679390810172) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13356032135) (lf 864780748316999696) (lf 13356032135) (lf 13356032135)) (node (lf 1053944578863022218) (lf 9298023790048298139676) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1071970524325265550) (lf 1062954526829281322) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16309182643) (lf 8117450179329202356244) (lf 16309182643) (lf 16309182643))) (node (node (lf 114908697059465) (lf 981891933633462330) (lf 114908697059465) (lf 114908697059465)) (node (lf 133603213631667) (lf 7822239238048180518958) (lf 133603213631667) (lf 133603213631667)) (node (lf 1761367) (lf 1062964968028889170) (lf 1761367) (lf 1761367)) (node (lf 16846119099) (lf 828753597881057318) (lf 16846119099) (lf 16846119099))) (node (node (lf 15944730714125) (lf 9297942718657935556624) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362575931) (lf 9150548936441364922432) (lf 4362575931) (lf 4362575931)) (node (lf 17181671632) (lf 1062924286098276360) (lf 17181671632) (lf 17181671632)) (node (lf 3162371) (lf 990902974870536240) (lf 3162371) (lf 3162371))) (node (node (lf 10773348921001831055364) (lf 1135007169977434136) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 4765294601) (lf 882780300131205128) (lf 4765294601) (lf 4765294601)) (node (lf 16040943819) (lf 76969840869388) (lf 16040943819) (lf 16040943819)) (node (lf 3162439) (lf 120953259130940) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335429) (lf 3539291) (lf 1062957271447568452) (lf 1335429)) (node (lf 8486322024707295297670) (lf 1080977167783411736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385855918146) (lf 891817738975625228) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1957999) (lf 945832893065166860) (lf 1957999) (lf 1957999))) (node (node (lf 10403029131) (lf 117658683621400) (lf 10403029131) (lf 10403029131)) (node (lf 7315169293) (lf 7822203205952626606120) (lf 7315169293) (lf 7315169293)) (node (lf 102158438020455122562727954) (lf 882810542673657912) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980549861) (lf 8707628904894762926116) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013756563) (lf 954876383787122766) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407855638) (lf 9298276001523035996206) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104575551798932480008470554) (lf 630578721601978376) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 141304224719085) (lf 828755796904312874) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 990879889489084556) (lf 8855391997673941401616) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 35738222010401) (lf 1135024762163740748) (lf 35738222010401) (lf 35738222010401)) (node (lf 1990851) (lf 7453367386077380771848) (lf 1990851) (lf 1990851)) (node (lf 3473693) (lf 97863514685490) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409392645) (lf 3506545) (lf 9003074072938827055186) (lf 1409392645)) (node (lf 57728185999397) (lf 6862945485923151052828) (lf 57728185999397) (lf 57728185999397)) (node (lf 59929625469003) (lf 81370840555540) (lf 59929625469003) (lf 59929625469003)) (node (lf 62129722695729) (lf 8707773006888699510796) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 702640716170477700) (lf 954870333855924252) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3288719377) (lf 7896071247040891846696) (lf 3288719377) (lf 3288719377)) (node (lf 64327672045651) (lf 6980100156) (lf 64327672045651) (lf 64327672045651)) (node (lf 9150697582724241866934) (lf 891802890870947876) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1237015) (lf 756683904919994384) (lf 1237015) (lf 1237015)) (node (lf 35737953558553) (lf 864793388137316410) (lf 35737953558553) (lf 35737953558553)) (node (lf 51133398294605) (lf 7674584199774221926408) (lf 51133398294605) (lf 51133398294605)) (node (lf 115457138689183988937637950) (lf 101159096746032) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1564827) (lf 1080949679992307736) (lf 1564827) (lf 1564827)) (node (lf 1614019) (lf 9298239990318203011150) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 1098953083654569992) (lf 15906676901) (lf 15906676901)) (node (lf 3359023) (lf 9002893914660080746552) (lf 3359023) (lf 3359023)))) (node (node (node (lf 7231862348606289805445) (lf 3539325) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101166412497032) (lf 9150404801462079504412) (lf 101166412497032) (lf 101166412497032)) (node (lf 44535523139655) (lf 1062939679261450276) (lf 44535523139655) (lf 44535523139655)) (node (lf 1990771) (lf 882786895388868628) (lf 1990771) (lf 1990771))) (node (node (lf 13892706443) (lf 1080971124630487086) (lf 13892706443) (lf 13892706443)) (node (lf 62126769446929) (lf 9150539916047970631720) (lf 62126769446929) (lf 62126769446929)) (node (lf 134704470319301) (lf 108864469794886) (lf 134704470319301) (lf 134704470319301)) (node (lf 2056315) (lf 945846088681275428) (lf 2056315) (lf 2056315))) (node (node (lf 6107144219) (lf 6420223621556246741008) (lf 6107144219) (lf 6107144219)) (node (lf 1116998273120780456) (lf 1135012667535753280) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 139103053766869) (lf 7453250292487068925960) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658034753) (lf 909834881834975280) (lf 8658034753) (lf 8658034753))) (node (node (lf 1581217) (lf 864786790262095896) (lf 1581217) (lf 1581217)) (node (lf 5839052807) (lf 860268901815189512) (lf 5839052807) (lf 5839052807)) (node (lf 66527500754985) (lf 738667311682322444) (lf 66527500754985) (lf 66527500754985)) (node (lf 3375425) (lf 1098986069003108412) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1677860873) (lf 963877532305375248) (lf 1677860873) (lf 1677860873)) (node (lf 3288686605) (lf 981870486714155036) (lf 3288686605) (lf 3288686605)) (node (lf 44535523155985) (lf 12818284592) (lf 44535523155985) (lf 44535523155985)) (node (lf 112434676557187077582389332) (lf 9002956945263654748180) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 114909770817673) (lf 927848738507571264) (lf 114909770817673) (lf 114909770817673)) (node (lf 16443187379) (lf 864786791067549742) (lf 16443187379) (lf 16443187379)) (node (lf 135254360342726) (lf 1098999268176199772) (lf 135254360342726) (lf 135254360342726)) (node (lf 68727732084797) (lf 91266444918822) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 51131384569869) (lf 7600923328666862616592) (lf 51131384569869) (lf 51131384569869)) (node (lf 8389107771) (lf 9298239982621621616704) (lf 8389107771) (lf 8389107771)) (node (lf 17181573280) (lf 7231952413996934955016) (lf 17181573280) (lf 17181573280)) (node (lf 3293443) (lf 990906273405468720) (lf 3293443) (lf 3293443))) (node (node (lf 1026913085091496068) (lf 927847081589604376) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 860231) (lf 936823495659749384) (lf 860231) (lf 860231)) (node (lf 15772246187) (lf 936825693676109836) (lf 15772246187) (lf 15772246187)) (node (lf 3490125) (lf 1099008059235991612) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1335431) (lf 3293533) (lf 8707773038774536716358) (lf 1335431)) (node (lf 22542605918217) (lf 981901273039798296) (lf 22542605918217) (lf 22542605918217)) (node (lf 129207314800843) (lf 1062954524816015372) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194347) (lf 7305793435686459179020) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624270987) (lf 131954482479128) (lf 13624270987) (lf 13624270987)) (node (lf 26941189349415) (lf 819747496258879528) (lf 26941189349415) (lf 26941189349415)) (node (lf 133605361361107) (lf 936853738202202168) (lf 133605361361107) (lf 133605361361107)) (node (lf 8121147447) (lf 891802890870849572) (lf 8121147447) (lf 8121147447))) (node (node (lf 46731190542357) (lf 963886881576763476) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802102669491) (lf 8855301946572114755638) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003542139091) (lf 6272559592575707807752) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153060609606975724) (lf 936842186350624810) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 270351) (lf 9150566924451595370512) (lf 270351) (lf 270351)) (node (lf 96718788228421268288176160) (lf 1117024657037197388) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7315726437) (lf 8707745983091911983112) (lf 7315726437) (lf 7315726437)) (node (lf 3473695) (lf 909828284765143096) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630683653) (lf 3309941) (lf 4630683653) (lf 4630683653)) (node (lf 57727649128457) (lf 7895963154052764991516) (lf 57727649128457) (lf 57727649128457)) (node (lf 59928820162629) (lf 860288694903832612) (lf 59928820162629) (lf 59928820162629)) (node (lf 111225898279995991999184976) (lf 1062926485121990668) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 85771370446980) (lf 1134996726765027356) (lf 85771370446980) (lf 85771370446980)) (node (lf 35737416622097) (lf 9298023796645367906344) (lf 35737416622097) (lf 35737416622097)) (node (lf 6241820741) (lf 891820484734795844) (lf 6241820741) (lf 6241820741)) (node (lf 66528306077753) (lf 1062939679261163556) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282159251) (lf 79169937670160) (lf 12282159251) (lf 12282159251)) (node (lf 66524279136281) (lf 9150449853951027707962) (lf 66524279136281) (lf 66524279136281)) (node (lf 51133398229021) (lf 6272640657369000624136) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105535) (lf 990893079265738800) (lf 2105535) (lf 2105535))) (node (node (lf 1318945) (lf 819747494782369816) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 9298122900026426048596) (lf 1613893) (lf 1613893)) (node (lf 1099008066820014244) (lf 666609714691473420) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3309875) (lf 9002920936257845018680) (lf 3309875) (lf 3309875)))) (node (node (node (lf 9597689991) (lf 3441023) (lf 9597689991) (lf 9597689991)) (node (lf 3959775243) (lf 8855274910680699322396) (lf 3959775243) (lf 3959775243)) (node (lf 114912858300615) (lf 1062954526560845862) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577896691) (lf 81370840170516) (lf 16577896691) (lf 16577896691))) (node (node (lf 1187857) (lf 1135014320159031342) (lf 1187857) (lf 1187857)) (node (lf 11289920813158002606098) (lf 9298122875837170237480) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 121510330671253) (lf 990902975072010314) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980599027) (lf 1098968476817358884) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550643867) (lf 8043537100045640073232) (lf 12550643867) (lf 12550643867)) (node (lf 67623924949035) (lf 8855365002464456196160) (lf 67623924949035) (lf 67623924949035)) (node (lf 14832803997) (lf 9002776794681489833992) (lf 14832803997) (lf 14832803997)) (node (lf 2105597) (lf 107759119401008) (lf 2105597) (lf 2105597))) (node (node (lf 417827) (lf 1116988373152940056) (lf 417827) (lf 417827)) (node (lf 1035945575865442498) (lf 860280996443275272) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1925227) (lf 8707610877302113878028) (lf 1925227) (lf 1925227)) (node (lf 3506497) (lf 1062958370958917692) (lf 3506497) (lf 3506497)))) (node (node (node (lf 92918464454791) (lf 89620666875928) (lf 92918464454791) (lf 92918464454791)) (node (lf 7315218469) (lf 7896134290838605381660) (lf 7315218469) (lf 7315218469)) (node (lf 7583965261) (lf 114355585286192) (lf 7583965261) (lf 7583965261)) (node (lf 13724936103172250566740) (lf 9003074038853966594068) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 936836693155233928) (lf 1080969474624847936) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 12416491669) (lf 954858784151928878) (lf 12416491669) (lf 12416491669)) (node (lf 1108003719927611542) (lf 134148204068959) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 68727329366077) (lf 828755793683021866) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85837127663780156267462668) (lf 9150449830861283524624) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723839311901) (lf 981897974504865868) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892581) (lf 828737105206640648) (lf 1892581) (lf 1892581)) (node (lf 3408145) (lf 990907372917112880) (lf 3408145) (lf 3408145))) (node (node (lf 56628540153895) (lf 1116998268757737496) (lf 56628540153895) (lf 56628540153895)) (node (lf 7047094341) (lf 105012488110088) (lf 7047094341) (lf 7047094341)) (node (lf 68727060930637) (lf 1062926485121531916) (lf 68727060930637) (lf 68727060930637)) (node (lf 3490127) (lf 8707755023276515573828) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1597579) (lf 3260771) (lf 1062958370959196230) (lf 1597579)) (node (lf 57727649128487) (lf 981902372551442456) (lf 57727649128487) (lf 57727649128487)) (node (lf 1053962173196812426) (lf 105013292957716) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943823) (lf 882782499758440460) (lf 16040943823) (lf 16040943823))) (node (node (lf 7453250302387237781643) (lf 756694358065217564) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384971431) (lf 9150404808059149271080) (lf 131403384971431) (lf 131403384971431)) (node (lf 8929206032956583854226) (lf 107764957872188) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130791) (lf 990882084149395492) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182981046451145187332) (lf 1080981571400237142) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 135801968320663) (lf 1116992771199696950) (lf 135801968320663) (lf 135801968320663)) (node (lf 138003407855819) (lf 6125057697579801018376) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153060609204256988) (lf 882798992432857130) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 778255) (lf 756690501989793816) (lf 778255) (lf 778255)) (node (lf 1153027620231119008) (lf 8043735292514105196622) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7852630117) (lf 8707754990291166740488) (lf 7852630117) (lf 7852630117)) (node (lf 3195173) (lf 1062950674377441336) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074084997) (lf 3539321) (lf 11074084997) (lf 11074084997)) (node (lf 92919941079177) (lf 9297915703657241051164) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928820162573) (lf 891817740586237988) (lf 59928820162573) (lf 59928820162573)) (node (lf 111225898279995991730552880) (lf 9002749779680795328532) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 5301723147) (lf 819750800632234030) (lf 5301723147) (lf 5301723147)) (node (lf 3288670225) (lf 1116985074618302504) (lf 3288670225) (lf 3288670225)) (node (lf 5704818709) (lf 107764958167108) (lf 5704818709) (lf 5704818709)) (node (lf 136905775554745) (lf 7674728330355460833316) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14429905047) (lf 1134986279256260624) (lf 14429905047) (lf 14429905047)) (node (lf 66524279021593) (lf 9298239979323086733370) (lf 66524279021593) (lf 66524279021593)) (node (lf 68725718556701) (lf 747672308961034248) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023663) (lf 107756703416368) (lf 2023663) (lf 2023663))) (node (node (lf 2214797329) (lf 927833887449874456) (lf 2214797329) (lf 2214797329)) (node (lf 125358554259650) (lf 8855419057754612645974) (lf 125358554259650) (lf 125358554259650)) (node (lf 7449927719) (lf 6272631652368769122316) (lf 7449927719) (lf 7449927719)) (node (lf 3506487) (lf 1062950674377801784) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11208351879) (lf 107212047581200) (lf 11208351879) (lf 11208351879)) (node (lf 129204361715851) (lf 7600923335263932383260) (lf 129204361715851) (lf 129204361715851)) (node (lf 1071971074416656582) (lf 882810541734133802) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16577880275) (lf 945837291111677972) (lf 16577880275) (lf 16577880275))) (node (node (lf 82209907429036952849072136) (lf 1135007172595253302) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16308953267) (lf 9150666016837537234984) (lf 16308953267) (lf 16308953267)) (node (lf 990909030104334484) (lf 1098992671106433104) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16846315739) (lf 828753594659766310) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550627467) (lf 7084333429808762830864) (lf 12550627467) (lf 12550627467)) (node (lf 1126004372998078634) (lf 8855392024062220468288) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 778327) (lf 891787497708060680) (lf 778327) (lf 778327)) (node (lf 17249018049) (lf 990900775847247920) (lf 17249018049) (lf 17249018049))) (node (node (lf 1466531) (lf 927841584031383576) (lf 1466531) (lf 1466531)) (node (lf 8486466157489704943750) (lf 860288693024784392) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040960235) (lf 7305676342096147333132) (lf 16040960235) (lf 16040960235)) (node (lf 3227973) (lf 1062960569982206012) (lf 3227973) (lf 3227973)))) (node (node (node (lf 756683911430455428) (lf 107214597963800) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 4094042149) (lf 9298113862040845713436) (lf 4094042149) (lf 4094042149)) (node (lf 16174948559) (lf 6980100144) (lf 16174948559) (lf 16174948559)) (node (lf 16980549875) (lf 747687705076613156) (lf 16980549875) (lf 16980549875))) (node (node (lf 5570207763) (lf 1135014321366990912) (lf 5570207763) (lf 5570207763)) (node (lf 101167016476820) (lf 7822347324439237607470) (lf 101167016476820) (lf 101167016476820)) (node (lf 8120885273) (lf 6272523563778688778248) (lf 8120885273) (lf 8120885273)) (node (lf 114852675792889672658419772) (lf 1062942977795948586) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 121506572230797) (lf 1080943082922934288) (lf 121506572230797) (lf 121506572230797)) (node (lf 516151) (lf 963886874261880908) (lf 516151) (lf 516151)) (node (lf 1876131) (lf 909801896486076424) (lf 1876131) (lf 1876131)) (node (lf 3178773) (lf 1062970465587003440) (lf 3178773) (lf 3178773))) (node (node (lf 96218610196615) (lf 117653516156952) (lf 96218610196615) (lf 96218610196615)) (node (lf 7046995977) (lf 860268902083624972) (lf 7046995977) (lf 7046995977)) (node (lf 139104396091627) (lf 7453313345080875483148) (lf 139104396091627) (lf 139104396091627)) (node (lf 3277139) (lf 8707773037675025088580) (lf 3277139) (lf 3277139)))))) (node (node (node (node (node (lf 1106053) (lf 3391835) (lf 990899677141106756) (lf 1106053)) (node (lf 6715398561535624495238) (lf 954876376337989656) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1663051) (lf 105012756185100) (lf 1663051) (lf 1663051)) (node (lf 138554573168874) (lf 891789696731414540) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 1006739467) (lf 13086851096) (lf 1006739467) (lf 1006739467)) (node (lf 7315267597) (lf 9298275991627431346204) (lf 7315267597) (lf 7315267597)) (node (lf 50033618231379) (lf 882803389875388466) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712114405) (lf 7305676355290286866468) (lf 16712114405) (lf 16712114405))) (node (node (lf 14161191059) (lf 119859854393420) (lf 14161191059) (lf 14161191059)) (node (lf 134152767963284) (lf 8855419035764380090414) (lf 134152767963284) (lf 134152767963284)) (node (lf 1549304248285167640) (lf 7305541231908302716936) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 139105067245805) (lf 7453313361573549899818) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 720662262378037388) (lf 8855364976076177129488) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1564847) (lf 981902372551442508) (lf 1564847) (lf 1564847)) (node (lf 1990891) (lf 1062924286098374664) (lf 1990891) (lf 1990891)) (node (lf 3375389) (lf 828760191998033970) (lf 3375389) (lf 3375389)))) (node (node (node (lf 872488965) (lf 3408241) (lf 8707854109065387671632) (lf 872488965)) (node (lf 26940786647049) (lf 1117024657037197336) (lf 26940786647049) (lf 26940786647049)) (node (lf 51132458688581) (lf 936853735786283028) (lf 51132458688581) (lf 51132458688581)) (node (lf 8855513644349823500462) (lf 7674755338759085572108) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5167620109) (lf 878307490923020316) (lf 5167620109) (lf 5167620109)) (node (lf 1071961176664227982) (lf 864783492532666408) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7852433491) (lf 115461539381308) (lf 7852433491) (lf 7852433491)) (node (lf 16577781975) (lf 828752498369429540) (lf 16577781975) (lf 16577781975))) (node (node (lf 14295474325) (lf 1117024662070427760) (lf 14295474325) (lf 14295474325)) (node (lf 9076653868811560468630) (lf 9298113876334496874550) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126020867820175514) (lf 7231862342004387381256) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 1007711) (lf 8707800044979138199594) (lf 1007711) (lf 1007711))) (node (node (lf 1564833) (lf 927827290380009496) (lf 1564833) (lf 1564833)) (node (lf 581699) (lf 9150566958536455831630) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 8707809033486695284744) (lf 6778560549) (lf 6778560549)) (node (lf 3375405) (lf 8117450199120411656248) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11074183301) (lf 3416479) (lf 11074183301) (lf 11074183301)) (node (lf 92919873962120) (lf 7084369465202851627036) (lf 92919873962120) (lf 92919873962120)) (node (lf 100344827939109294114947084) (lf 105014367158308) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507124990160) (lf 8707628896098669903892) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 11745239183) (lf 927848737299611694) (lf 11745239183) (lf 11745239183)) (node (lf 35737416572945) (lf 9150512894450206359592) (lf 35737416572945) (lf 35737416572945)) (node (lf 121510330785989) (lf 909835982755938374) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905708437688) (lf 8707773020082839044132) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 3825410057) (lf 7822122127965194256400) (lf 3825410057) (lf 3825410057)) (node (lf 12953526441) (lf 981890277923455040) (lf 12953526441) (lf 12953526441)) (node (lf 14832853205) (lf 765686707470549000) (lf 14832853205) (lf 14832853205)) (node (lf 8658067569) (lf 129749620326448) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319069) (lf 1116985074618007576) (lf 1319069) (lf 1319069)) (node (lf 1630279) (lf 9150666044325327929434) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 7305649320498383061004) (lf 16577781927) (lf 16577781927)) (node (lf 3473723) (lf 990899676335603772) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1122313) (lf 878307490117713936) (lf 1122313) (lf 1122313)) (node (lf 8633913991695749628042) (lf 927827290380402716) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1712209) (lf 1098983323848310826) (lf 1712209) (lf 1712209)) (node (lf 9224480056519836713138) (lf 8707745989688981749780) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88520417976457) (lf 1135009371618508858) (lf 88520417976457) (lf 88520417976457)) (node (lf 8929061901273685835922) (lf 9150404811357684154414) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5839151175) (lf 1098993770618060882) (lf 5839151175) (lf 5839151175)) (node (lf 2072701) (lf 8707691956389057855526) (lf 2072701) (lf 2072701))) (node (node (lf 33537050976269) (lf 7084369458605781860368) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738222026781) (lf 8855419045659984740416) (lf 35738222026781) (lf 35738222026781)) (node (lf 14765654176) (lf 1098953083654111240) (lf 14765654176) (lf 14765654176)) (node (lf 3187075) (lf 111057654333488) (lf 3187075) (lf 3187075))) (node (node (lf 11342749829) (lf 864793387331960856) (lf 11342749829) (lf 11342749829)) (node (lf 663623) (lf 891817738707189768) (lf 663623) (lf 663623)) (node (lf 16040943787) (lf 882782497342357516) (lf 16040943787) (lf 16040943787)) (node (lf 3162443) (lf 1062970465587003452) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1597573) (lf 3178845) (lf 1098986069003403332) (lf 1597573)) (node (lf 1384489) (lf 1117005965339246616) (lf 1384489) (lf 1384489)) (node (lf 99739700883462732043010058) (lf 945860934504169484) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584211023) (lf 76972793757708) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476770955) (lf 117660831105048) (lf 11476770955) (lf 11476770955)) (node (lf 7315365901) (lf 8855220874082240544808) (lf 7315365901) (lf 7315365901)) (node (lf 120410953392339) (lf 882806688410271800) (lf 120410953392339) (lf 120410953392339)) (node (lf 16980549845) (lf 828752495148138532) (lf 16980549845) (lf 16980549845))) (node (node (lf 14161240211) (lf 963883583041880142) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407757334) (lf 864791189114060854) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357961242) (lf 8707493781512778776584) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224653533) (lf 8707691958588081111082) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 990878240020267148) (lf 8043744265628499492880) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 96716463925156082222497824) (lf 1080983764853276748) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1990819) (lf 7674728314962298044424) (lf 1990819) (lf 1990819)) (node (lf 3490077) (lf 882803390479368242) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483134469) (lf 3539313) (lf 1062970465587101788) (lf 2483134469)) (node (lf 57727112224777) (lf 7084306414808068325404) (lf 57727112224777) (lf 57727112224777)) (node (lf 51132458688525) (lf 1062930883168428052) (lf 51132458688525) (lf 51132458688525)) (node (lf 62129722499121) (lf 936825695286984716) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 702640716170477700) (lf 963877533110681628) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7583703087) (lf 8043645199630836695080) (lf 7583703087) (lf 7583703087)) (node (lf 64327135158341) (lf 129755190755388) (lf 64327135158341) (lf 64327135158341)) (node (lf 2039929) (lf 909817289648865316) (lf 2039929) (lf 2039929))) (node (node (lf 3691192343) (lf 783705503086870544) (lf 3691192343) (lf 3691192343)) (node (lf 66524816023607) (lf 7600923351756606799930) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718605909) (lf 738665112659066888) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105595) (lf 882806686598234160) (lf 2105595) (lf 2105595))) (node (node (lf 1237135) (lf 1116978477548142616) (lf 1237135) (lf 1237135)) (node (lf 1630403) (lf 9298276019115222040654) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 9003074032256896827400) (lf 16443547845) (lf 16443547845)) (node (lf 3522863) (lf 7674737348549831868472) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1105927) (lf 3359103) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 7084387479601361141788) (lf 1400875) (lf 1400875)) (node (lf 100948774286038799349235726) (lf 860280998456541222) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7852679251) (lf 891794094777827348) (lf 7852679251) (lf 7852679251))) (node (node (lf 11745222791) (lf 1116988376039227438) (lf 11745222791) (lf 11745222791)) (node (lf 1466419) (lf 9298113868637915480104) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 108858631249990) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389615707) (lf 990882084955062308) (lf 8389615707) (lf 8389615707))) (node (node (lf 6107389979) (lf 7084306408210998558736) (lf 6107389979) (lf 6107389979)) (node (lf 1531963) (lf 7822347334334842257472) (lf 1531963) (lf 1531963)) (node (lf 121510733455517) (lf 8117333079141820743688) (lf 121510733455517) (lf 121510733455517)) (node (lf 8657969217) (lf 936856480001851440) (lf 8657969217) (lf 8657969217))) (node (node (lf 1335331) (lf 95662612267032) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768159698950) (lf 666607518017028104) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121098345) (lf 8707601870102859120652) (lf 8121098345) (lf 8121098345)) (node (lf 3408193) (lf 909835981346619452) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2751602697) (lf 1080953530431176720) (lf 2751602697) (lf 2751602697)) (node (lf 7315267627) (lf 1080949679992700956) (lf 7315267627) (lf 7315267627)) (node (lf 7583965263) (lf 107764957872176) (lf 7583965263) (lf 7583965263)) (node (lf 13724936103172250681428) (lf 8707854076080038838292) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 720655664502898824) (lf 954870336271843392) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12013838485) (lf 7822284274044454305838) (lf 12013838485) (lf 12013838485)) (node (lf 118211594469526) (lf 129749620686911) (lf 118211594469526) (lf 118211594469526)) (node (lf 70926889558125) (lf 1062940778772791334) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 85837127537679366701088780) (lf 7822284257551779889168) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 68723570860061) (lf 9298276011418640646208) (lf 68723570860061) (lf 68723570860061)) (node (lf 942181) (lf 7453313342881852227592) (lf 942181) (lf 942181)) (node (lf 3326211) (lf 114356189265968) (lf 3326211) (lf 3326211))) (node (node (lf 1368103) (lf 954868679756480536) (lf 1368103) (lf 1368103)) (node (lf 581641) (lf 945860934235734024) (lf 581641) (lf 581641)) (node (lf 9224444023324234301610) (lf 945832893065068556) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359055) (lf 7453376426261984362564) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1597575) (lf 3318163) (lf 936857581124190278) (lf 1597575)) (node (lf 57727112241189) (lf 1080980466318344216) (lf 57727112241189) (lf 57727112241189)) (node (lf 1053962173398212802) (lf 1098983321835044876) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194343) (lf 7453367388276404027404) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476885643) (lf 136352529055768) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943850287122169870) (lf 7822239234749645635624) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 133605361377491) (lf 945860937456959544) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986798647) (lf 909817289648767012) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182981046451145187346) (lf 981901280086278228) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 101717107859607) (lf 9150449851752004452406) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733439131) (lf 666607514862911496) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153060609606975708) (lf 93465468174378) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 778273) (lf 9150666003643397701648) (lf 778273) (lf 778273)) (node (lf 96718788228421268019740704) (lf 1135039055815114828) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7852597349) (lf 9002893888271801679880) (lf 7852597349) (lf 7852597349)) (node (lf 3490079) (lf 945857082320977976) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630814725) (lf 3342709) (lf 4630814725) (lf 4630814725)) (node (lf 57728185999369) (lf 8043537106642709839900) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535388872717) (lf 105014366797860) (lf 44535388872717) (lf 44535388872717)) (node (lf 111225898279995991999184944) (lf 1098955282677825548) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 85771571798148) (lf 783718705078321192) (lf 85771571798148) (lf 85771571798148)) (node (lf 62126769446959) (lf 954855485617045544) (lf 62126769446959) (lf 62126769446959)) (node (lf 7852499029) (lf 909834883244310596) (lf 7852499029) (lf 7852499029)) (node (lf 8121131065) (lf 1098968476816998436) (lf 8121131065) (lf 8121131065))) (node (node (lf 14429642899) (lf 981863889643962384) (lf 14429642899) (lf 14429642899)) (node (lf 35737953443865) (lf 9298023806540972556346) (lf 35737953443865) (lf 35737953443865)) (node (lf 68725718605853) (lf 747672308155727880) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056439) (lf 101162049536048) (lf 2056439) (lf 2056439))) (node (node (lf 2214830105) (lf 837761893560287256) (lf 2214830105) (lf 2214830105)) (node (lf 5704884293) (lf 9150666041026793046100) (lf 5704884293) (lf 5704884293)) (node (lf 1892455) (lf 666609717644263436) (lf 1892455) (lf 1892455)) (node (lf 3326259) (lf 936849884542795832) (lf 3326259) (lf 3326259)))) (node (node (node (lf 10134560903) (lf 3473791) (lf 10134560903) (lf 10134560903)) (node (lf 7181131819) (lf 9150422815860589019164) (lf 7181131819) (lf 7181131819)) (node (lf 131405666967755) (lf 105014769352746) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846332147) (lf 1062930883168043028) (lf 16846332147) (lf 16846332147))) (node (node (lf 82209907356971112272592904) (lf 878307492667850806) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 11289920815357025861650) (lf 8855419032465845207080) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 134705007206549) (lf 111057654505546) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980599019) (lf 9003074047650059616292) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698127515) (lf 8855193839290336739344) (lf 14698127515) (lf 14698127515)) (node (lf 94905178124558541550600218) (lf 9150512907644345892928) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980353181) (lf 828737101985349640) (lf 16980353181) (lf 16980353181)) (node (lf 17249050817) (lf 1062957271447273520) (lf 17249050817) (lf 17249050817))) (node (node (lf 1351843) (lf 1135002771930857496) (lf 1351843) (lf 1351843)) (node (lf 963883583311200390) (lf 105012487651336) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7449976939) (lf 765688905688498188) (lf 7449976939) (lf 7449976939)) (node (lf 3522881) (lf 1098987168514752572) (lf 3522881) (lf 3522881)))) (node (node (node (lf 92918464454789) (lf 107212852920344) (lf 92918464454789) (lf 92918464454789)) (node (lf 4093992973) (lf 8043708243428550230044) (lf 4093992973) (lf 4093992973)) (node (lf 5436448785) (lf 115461539381296) (lf 5436448785) (lf 5436448785)) (node (lf 139104933028083) (lf 747687701318516772) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 936836693155217544) (lf 1080971125838446656) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 16443187365) (lf 963865983540887598) (lf 16443187365) (lf 16443187365)) (node (lf 712789) (lf 1099008064269221996) (lf 712789) (lf 712789)) (node (lf 68727329235005) (lf 93462515286058) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85837127663781805736230924) (lf 9298023783451228373008) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8389107741) (lf 1080977167783411788) (lf 8389107741) (lf 8389107741)) (node (lf 1925349) (lf 8707691939896383438856) (lf 1925349) (lf 1925349)) (node (lf 3457297) (lf 115455700910128) (lf 3457297) (lf 3457297))) (node (node (lf 56628540203047) (lf 1135012667535654936) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436383241) (lf 74773770788872) (lf 5436383241) (lf 5436383241)) (node (lf 8389533805) (lf 1098955282677366796) (lf 8389533805) (lf 8389533805)) (node (lf 3539279) (lf 7674755369545411149892) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1335443) (lf 3309923) (lf 8707800062571324244042) (lf 1335443)) (node (lf 31338833174537) (lf 1080981565829988376) (lf 31338833174537) (lf 31338833174537)) (node (lf 8634058124478159274122) (lf 81370236190740) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943791) (lf 8707745985290935238668) (lf 16040943791) (lf 16040943791))) (node (node (lf 1155085) (lf 783715955829489692) (lf 1155085) (lf 1155085)) (node (lf 131403384971407) (lf 7084387486198430908456) (lf 131403384971407) (lf 131403384971407)) (node (lf 8929206034056095482002) (lf 107758515421244) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130775) (lf 90166933192740) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537312403) (lf 1117010368419266646) (lf 10537312403) (lf 10537312403)) (node (lf 7010591510958326464662) (lf 7822347328837284118582) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120410684874907) (lf 6272631650169745866760) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056891) (lf 8707746001783609655338) (lf 1056891) (lf 1056891))) (node (node (lf 86441664369572614215221262) (lf 819740897712504856) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 140750441922720) (lf 9150539936938691559502) (lf 140750441922720) (lf 140750441922720)) (node (lf 7315693637) (lf 8117477194329896861704) (lf 7315693637) (lf 7315693637)) (node (lf 3260709) (lf 7305793459875714990136) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221568645) (lf 3187075) (lf 13221568645) (lf 13221568645)) (node (lf 101716168335497) (lf 7084333436405832597532) (lf 101716168335497) (lf 101716168335497)) (node (lf 59929625468997) (lf 891802892548751396) (lf 59929625468997) (lf 59929625468997)) (node (lf 111225898279994892218925104) (lf 765693303735009300) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 5301723143) (lf 837765199141748782) (lf 5301723143) (lf 5301723143)) (node (lf 7583703081) (lf 1134999473396219944) (lf 7583703081) (lf 7583703081)) (node (lf 7852433429) (lf 107759119622212) (lf 7852433429) (lf 7852433429)) (node (lf 141303956283577) (lf 882795693897973796) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 963870385950048390) (lf 6198808649475800924176) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953526455) (lf 9298276008120105762874) (lf 12953526455) (lf 12953526455)) (node (lf 68725718491165) (lf 747672311913824264) (lf 68725718491165) (lf 68725718491165)) (node (lf 2023615) (lf 108856349261872) (lf 2023615) (lf 2023615))) (node (node (lf 4362346521) (lf 954855485616750616) (lf 4362346521) (lf 4362346521)) (node (lf 116561454579844) (lf 9150566962934502342742) (lf 116561454579844) (lf 116561454579844)) (node (lf 6912794663) (lf 738667307924226060) (lf 6912794663) (lf 6912794663)) (node (lf 3522871) (lf 891820483057057852) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13355835527) (lf 734172510832263184) (lf 13355835527) (lf 13355835527)) (node (lf 837765199679471754) (lf 7822284264148849655836) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 936862535504150670) (lf 891817740988891178) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16577880243) (lf 81370840268820) (lf 16577880243) (lf 16577880243))) (node (node (lf 82209907429036952849055752) (lf 864793393975787578) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12550824083) (lf 9298239969427482083368) (lf 12550824083) (lf 12550824083)) (node (lf 1098999269653364884) (lf 990907379560972370) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16846315707) (lf 91263492030502) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698111115) (lf 7822203192758487072784) (lf 14698111115) (lf 14698111115)) (node (lf 1126004372998078618) (lf 9150539929242110165056) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 778319) (lf 936823494652854280) (lf 778319) (lf 778319)) (node (lf 2105585) (lf 108858631045168) (lf 2105585) (lf 2105585))) (node (node (lf 1351717) (lf 954863182198259736) (lf 1351717) (lf 1351717)) (node (lf 5436399685) (lf 74771019038728) (lf 5436399685) (lf 5436399685)) (node (lf 16846266603) (lf 765688909446594572) (lf 16846266603) (lf 16846266603)) (node (lf 3260741) (lf 114356189265980) (lf 3260741) (lf 3260741)))) (node (node (node (lf 92368171745412) (lf 107214866432024) (lf 92368171745412) (lf 92368171745412)) (node (lf 3288637453) (lf 8855401011470265925660) (lf 3288637453) (lf 3288637453)) (node (lf 14027448465) (lf 129755190755376) (lf 14027448465) (lf 14027448465)) (node (lf 16443662549) (lf 8707610890496253411364) (lf 16443662549) (lf 16443662549))) (node (node (lf 5570453523) (lf 113262784528460) (lf 5570453523) (lf 5570453523)) (node (lf 134152768077988) (lf 8043735274921919152174) (lf 134152768077988) (lf 134152768077988)) (node (lf 991317) (lf 630578717843881992) (lf 991317) (lf 991317)) (node (lf 114852675792889672658288700) (lf 801734196187250730) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 88521223348365) (lf 1116971880478769168) (lf 88521223348365) (lf 88521223348365)) (node (lf 516143) (lf 981901273039798348) (lf 516143) (lf 516143)) (node (lf 1925351) (lf 936823494652952584) (lf 1925351) (lf 1925351)) (node (lf 3277077) (lf 1098999263142838320) (lf 3277077) (lf 3277077))) (node (node (lf 127005338443943) (lf 119852807847960) (lf 127005338443943) (lf 127005338443943)) (node (lf 860241) (lf 860277698176778252) (lf 860241) (lf 860241)) (node (lf 139104396091621) (lf 8117396131735627300876) (lf 139104396091621) (lf 139104396091621)) (node (lf 3293523) (lf 936856481612562500) (lf 3293523) (lf 3293523)))))) (node (node (node (node (node (lf 1138821) (lf 3473755) (lf 8707854102468317904964) (lf 1138821)) (node (lf 8486285992611741450374) (lf 963883575726948376) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 50033081294923) (lf 882810539720867852) (lf 50033081294923) (lf 50033081294923)) (node (lf 138554371817700) (lf 909804095509331980) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 5033271307) (lf 113262784528408) (lf 5033271307) (lf 5033271307)) (node (lf 4093943821) (lf 7084333443002902364200) (lf 4093943821) (lf 4093943821)) (node (lf 102158438020456222141603906) (lf 105015708975160) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712114389) (lf 7674611236765148987428) (lf 16712114389) (lf 16712114389))) (node (node (lf 12013723795) (lf 136352529055820) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 9150666020136072118318) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 7453115184498247565320) (lf 1794139) (lf 1794139)) (node (lf 139105067245789) (lf 7674674290458467172394) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 8117288054694580748428) (lf 7896161305839299887120) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1581121) (lf 1080981565829988428) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 1098953083654209544) (lf 1925315) (lf 1925315)) (node (lf 3391773) (lf 882803388063383602) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409359877) (lf 3457393) (lf 1062963868517335120) (lf 1409359877)) (node (lf 57727649128485) (lf 1135039055815114776) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928551710789) (lf 990873288258060308) (lf 59928551710789) (lf 59928551710789)) (node (lf 1974385) (lf 8117477196528920117260) (lf 1974385) (lf 1974385))) (node (node (lf 86321394720907) (lf 107212853313564) (lf 86321394720907) (lf 86321394720907)) (node (lf 3288719401) (lf 7600923341861002149928) (lf 3288719401) (lf 3288719401)) (node (lf 5704933397) (lf 120952655151164) (lf 5704933397) (lf 5704933397)) (node (lf 16577781943) (lf 8707691955289546227748) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295408773) (lf 1135043456478969976) (lf 14295408773) (lf 14295408773)) (node (lf 1515577) (lf 9150666024534118629430) (lf 1515577) (lf 1515577)) (node (lf 1126020317460381850) (lf 7305649318299359805448) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 974943) (lf 1062942977796407338) (lf 974943) (lf 974943))) (node (node (lf 1269911) (lf 954848888546885656) (lf 1269911) (lf 1269911)) (node (lf 614467) (lf 9298140911126400680014) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 8707854069482969071624) (lf 16443613413) (lf 16443613413)) (node (lf 3391789) (lf 882806689014251576) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221666949) (lf 3473789) (lf 13221666949) (lf 13221666949)) (node (lf 828755251310133384) (lf 819740899189112860) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 100344827939109294114897932) (lf 90166933577764) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140753663541456) (lf 828743699055116308) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 13892722831) (lf 963877534318641198) (lf 13892722831) (lf 13892722831)) (node (lf 62126769446953) (lf 8043735271623384268840) (lf 62126769446953) (lf 62126769446953)) (node (lf 134705007206611) (lf 945864779774967878) (lf 134705007206611) (lf 134705007206611)) (node (lf 140754200477880) (lf 936838889426518052) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 84626873552489231146975240) (lf 8855139796094808195088) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 16711688377) (lf 1080969471202000960) (lf 16711688377) (lf 16711688377)) (node (lf 16980353243) (lf 7231889363602151653384) (lf 16980353243) (lf 16980353243)) (node (lf 8658067521) (lf 134148203708464) (lf 8658067521) (lf 8658067521))) (node (node (lf 12953329809) (lf 1134999473395925016) (lf 12953329809) (lf 12953329809)) (node (lf 5839118407) (lf 9298276037806919712880) (lf 5839118407) (lf 5839118407)) (node (lf 15503777959) (lf 7453223273088327909388) (lf 15503777959) (lf 15503777959)) (node (lf 3506491) (lf 107759119401020) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1677795335) (lf 954852740864573456) (lf 1677795335) (lf 1677795335)) (node (lf 3288686629) (lf 954848888547278876) (lf 3288686629) (lf 3288686629)) (node (lf 5436465229) (lf 105015306240048) (lf 5436465229) (lf 5436465229)) (node (lf 2007157) (lf 9002893894868871446548) (lf 2007157) (lf 2007157))) (node (node (lf 114908697043081) (lf 105564055633984) (lf 114908697043081) (lf 114908697043081)) (node (lf 12416606373) (lf 7084387489496965791790) (lf 12416606373) (lf 12416606373)) (node (lf 135804116164807) (lf 120953259155548) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727732084845) (lf 882796790993616934) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 51129237020685) (lf 9150404794865009737744) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723839311931) (lf 9150566950839874437184) (lf 68723839311931) (lf 68723839311931)) (node (lf 17181671584) (lf 7231925392399170682888) (lf 17181671584) (lf 17181671584)) (node (lf 3260675) (lf 1062960569982206000) (lf 3260675) (lf 3260675))) (node (node (lf 15369314469) (lf 1135009369000722456) (lf 15369314469) (lf 15369314469)) (node (lf 7047094343) (lf 891787499385962504) (lf 7047094343) (lf 7047094343)) (node (lf 16846250187) (lf 891789696731316236) (lf 16846250187) (lf 16846250187)) (node (lf 3260747) (lf 129749620686908) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1138823) (lf 3244381) (lf 9003074065242245660740) (lf 1138823)) (node (lf 26940786663461) (lf 1135020364117164056) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291179273090748661770) (lf 105012756545548) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584210991) (lf 1062926485121630220) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624254603) (lf 119859854393368) (lf 13624254603) (lf 13624254603)) (node (lf 11068532865974057385996) (lf 9150368779262130241576) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 133605092925651) (lf 891817741928415288) (lf 133605092925651) (lf 133605092925651)) (node (lf 9298276040563618513108) (lf 90163980402724) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14161436819) (lf 1117005970372755534) (lf 14161436819) (lf 14161436819)) (node (lf 101717107957927) (lf 7600923349557583544374) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357895706) (lf 9002641686692668473352) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139104664527069) (lf 882798990016872490) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 990879889489035404) (lf 9150548910053085855760) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 96718788228421268288241712) (lf 1117012562409111628) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 8929278100447367282850) (lf 8117450172732132589576) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522845) (lf 882806686598266936) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630618117) (lf 3178869) (lf 1099008059235991656) (lf 4630618117)) (node (lf 31339370061833) (lf 756690504405811228) (lf 31339370061833) (lf 31339370061833)) (node (lf 59928551710733) (lf 860280998322323492) (lf 59928551710733) (lf 59928551710733)) (node (lf 70926084153393) (lf 8707800028486463782924) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 79174300680324) (lf 981891931620196380) (lf 79174300680324) (lf 79174300680324)) (node (lf 35737416622121) (lf 8855301938875533361192) (lf 35737416622121) (lf 35737416622121)) (node (lf 46734814781461) (lf 134153237332028) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528440393785) (lf 936838887815741476) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 5838675991) (lf 819734300642705424) (lf 5838675991) (lf 5838675991)) (node (lf 31339772715033) (lf 7822284280641524072506) (lf 31339772715033) (lf 31339772715033)) (node (lf 51133398294557) (lf 8707601867903835865096) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105591) (lf 891813885987192880) (lf 2105591) (lf 2105591))) (node (node (lf 1564823) (lf 1134992876326060056) (lf 1564823) (lf 1564823)) (node (lf 1663171) (lf 8855401042256591503444) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 6051198665889813790732) (lf 16443547813) (lf 16443547813)) (node (lf 3162419) (lf 891813888269008952) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2617319431) (lf 3383707) (lf 2617319431) (lf 2617319431)) (node (lf 3959808043) (lf 837755297698627612) (lf 3959808043) (lf 3959808043)) (node (lf 100949364644900102929465358) (lf 105014500917286) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7852679219) (lf 936830091722620948) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892706439) (lf 1116999921649516590) (lf 13892706439) (lf 13892706439)) (node (lf 32439284424723) (lf 8043744278822639026216) (lf 32439284424723) (lf 32439284424723)) (node (lf 134704470319253) (lf 1062958370959122502) (lf 134704470319253) (lf 134704470319253)) (node (lf 8389615675) (lf 8707854084876131860516) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537361555) (lf 756683907336044560) (lf 10537361555) (lf 10537361555)) (node (lf 33539064487979) (lf 7896134310629814681664) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103053766813) (lf 765686710423339016) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249050873) (lf 945863679390810160) (lf 17249050873) (lf 17249050873))) (node (node (lf 303139) (lf 954858784151683096) (lf 303139) (lf 303139)) (node (lf 127008023109831) (lf 860277697908342792) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584161833) (lf 9002749775282748817420) (lf 7584161833) (lf 7584161833)) (node (lf 3440961) (lf 936857579513495612) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2751668233) (lf 1080971122617221136) (lf 2751668233) (lf 2751668233)) (node (lf 4093992997) (lf 1116978477548535836) (lf 4093992997) (lf 4093992997)) (node (lf 5436465169) (lf 107758515421232) (lf 5436465169) (lf 5436465169)) (node (lf 13724918087124272316500) (lf 9003001981259928535060) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 936828446616682632) (lf 963877535526600768) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16443138213) (lf 8855301942174068244526) (lf 16443138213) (lf 16443138213)) (node (lf 135254360342678) (lf 129749620686943) (lf 135254360342678) (lf 135254360342678)) (node (lf 70926889558077) (lf 945847188192903206) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 85837127663781805736280084) (lf 8043645186436697161744) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4362575901) (lf 954876376337989708) (lf 4362575901) (lf 4362575901)) (node (lf 942183) (lf 7748461248061741924360) (lf 942183) (lf 942183)) (node (lf 3211529) (lf 1062963868517138480) (lf 3211529) (lf 3211529))) (node (node (lf 30239724216359) (lf 963875879145439256) (lf 30239724216359) (lf 30239724216359)) (node (lf 7047012361) (lf 945830694914506760) (lf 7047012361) (lf 7047012361)) (node (lf 1941613) (lf 990868890009862156) (lf 1941613) (lf 1941613)) (node (lf 3408207) (lf 7674737355146901635140) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 945864780378947654) (lf 1204363)) (node (lf 31339370061863) (lf 1117009263874179096) (lf 31339370061863) (lf 31339370061863)) (node (lf 981897982089117834) (lf 738671709124853780) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194319) (lf 7674728317161321299980) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624369291) (lf 138549404860440) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943850287122137102) (lf 8043600163634562908200) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 120410953375891) (lf 105015709335608) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986667575) (lf 936838887815643172) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182981044251920580612) (lf 1117009268907638868) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 135802102669479) (lf 9298023804341949300790) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139083) (lf 666607515668217864) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153060609606910172) (lf 1062942977796046890) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 221199) (lf 9298239956233342550032) (lf 221199) (lf 221199)) (node (lf 106115624272032) (lf 1135043453861691468) (lf 106115624272032) (lf 106115624272032)) (node (lf 7047258181) (lf 7674737322161552801800) (lf 7047258181) (lf 7047258181)) (node (lf 3522847) (lf 990893079265771576) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9463472261) (lf 3252619) (lf 9463472261) (lf 9463472261)) (node (lf 89464347826477860678582280) (lf 8855193845887406506012) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 59929625501773) (lf 882810541331480612) (lf 59929625501773) (lf 59929625501773)) (node (lf 111225344864161882050265136) (lf 738671705970737172) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 3154255887) (lf 1116985077504344104) (lf 3154255887) (lf 3154255887)) (node (lf 62125695688721) (lf 963862685006004264) (lf 62125695688721) (lf 62125695688721)) (node (lf 6241820693) (lf 936856481008582724) (lf 6241820693) (lf 6241820693)) (node (lf 8121032761) (lf 7305793448880598712356) (lf 8121032761) (lf 8121032761))) (node (node (lf 12282159239) (lf 1080943082922508304) (lf 12282159239) (lf 12282159239)) (node (lf 66524816023593) (lf 1135009369000869946) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725718556749) (lf 6567788562548890320904) (lf 68725718556749) (lf 68725718556749)) (node (lf 2056431) (lf 1062950674377408560) (lf 2056431) (lf 2056431))) (node (node (lf 2214830097) (lf 864783491727163416) (lf 2214830097) (lf 2214830097)) (node (lf 97926681115943859833552900) (lf 9298239993616737894484) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274567) (lf 8707529812508821061644) (lf 7047274567) (lf 7047274567)) (node (lf 3359031) (lf 9002956965054864048184) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208302727) (lf 3539327) (lf 11208302727) (lf 11208302727)) (node (lf 102816082649227) (lf 9297996768450533867548) (lf 102816082649227) (lf 102816082649227)) (node (lf 114912858300559) (lf 860288695306485802) (lf 114912858300559) (lf 114912858300559)) (node (lf 16443662547) (lf 1098959680723877908) (lf 16443662547) (lf 16443662547))) (node (node (lf 82209907429028706310520840) (lf 963877534855512118) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 12550856883) (lf 9150566937645734903848) (lf 12550856883) (lf 12550856883)) (node (lf 134704470204565) (lf 114356189388880) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980599003) (lf 765703200144965670) (lf 16980599003) (lf 16980599003))) (node (node (lf 12550627475) (lf 9150341744470226436112) (lf 12550627475) (lf 12550627475)) (node (lf 102816351084699) (lf 9298086860234290741312) (lf 102816351084699) (lf 102816351084699)) (node (lf 1135028616763703452) (lf 74770817613832) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 17249018097) (lf 1098986069003108400) (lf 17249018097) (lf 17249018097))) (node (node (lf 1368227) (lf 864791188308672536) (lf 1368227) (lf 1368227)) (node (lf 1035941177349128326) (lf 74773166424072) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315742795) (lf 765688906493804556) (lf 7315742795) (lf 7315742795)) (node (lf 3547567) (lf 945866977925742652) (lf 3547567) (lf 3547567)))) (node (node (node (lf 756683911430455428) (lf 95668450738200) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7315365931) (lf 8855392004271011168284) (lf 7315365931) (lf 7315365931)) (node (lf 62127843418129) (lf 115455096930352) (lf 62127843418129) (lf 62127843418129)) (node (lf 16712114419) (lf 6789149506826970382372) (lf 16712114419) (lf 16712114419))) (node (node (lf 1204243) (lf 1116999922857476160) (lf 1204243) (lf 1204243)) (node (lf 16443187349) (lf 1080959575597350958) (lf 16443187349) (lf 16443187349)) (node (lf 991319) (lf 5460866824533992112136) (lf 991319) (lf 991319)) (node (lf 68726792364093) (lf 936842186350526506) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 86322065875085) (lf 954842291477512208) (lf 86322065875085) (lf 86322065875085)) (node (lf 532543) (lf 1117005965339246668) (lf 532543) (lf 532543)) (node (lf 1990885) (lf 882780298319200264) (lf 1990885) (lf 1990885)) (node (lf 3490065) (lf 1098993765584617520) (lf 3490065) (lf 3490065))) (node (node (lf 56628540137479) (lf 113254932774936) (lf 56628540137479) (lf 56628540137479)) (node (lf 860229) (lf 1062924286098661384) (lf 860229) (lf 860229)) (node (lf 7584194637) (lf 7231952416195958210572) (lf 7584194637) (lf 7584194637)) (node (lf 3162451) (lf 7748542345840383574084) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1597587) (lf 3342691) (lf 8707809069770579001418) (lf 1597587)) (node (lf 57728185999399) (lf 1117010363385823256) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535388921925) (lf 860288693830090772) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911055) (lf 7453376395475658784780) (lf 16040911055) (lf 16040911055))) (node (node (lf 1946296333) (lf 819744752848519196) (lf 1946296333) (lf 1946296333)) (node (lf 855780147877691534) (lf 8855274917277769089064) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1744981) (lf 108858027065404) (lf 1744981) (lf 1744981)) (node (lf 16712130743) (lf 1062939679261065252) (lf 16712130743) (lf 16712130743))) (node (node (lf 117108525670547) (lf 1135024766928781398) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651925158) (lf 9150512902146787754038) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126020867820241098) (lf 738665108900970504) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 1056879) (lf 891806191687614506) (lf 1056879) (lf 1056879))) (node (node (lf 1319067) (lf 837755296490422296) (lf 1319067) (lf 1319067)) (node (lf 1153027620231119008) (lf 9298113889528636407886) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7315693605) (lf 8707773004689676255240) (lf 7315693605) (lf 7315693605)) (node (lf 3309861) (lf 7453367412465659838520) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 10000375941) (lf 10000375941)) (node (lf 101716168319113) (lf 783712102170083356) (lf 101716168319113) (lf 101716168319113)) (node (lf 51132458639373) (lf 909817291058266148) (lf 51132458639373) (lf 51132458639373)) (node (lf 132507192107217) (lf 7231889370199221420052) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5301985295) (lf 864786796906020910) (lf 5301985295) (lf 5301985295)) (node (lf 4362477585) (lf 7822347321140702724136) (lf 4362477585) (lf 4362477585)) (node (lf 64327672045637) (lf 1062957277017636932) (lf 64327672045637) (lf 64327672045637)) (node (lf 140754200477940) (lf 8707745998485074772004) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 31337759285257) (lf 6420169578360718196752) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416639145) (lf 927847081589702720) (lf 12416639145) (lf 12416639145)) (node (lf 12839492372788973043788) (lf 8707610875103090622472) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 1958079) (lf 114354578489392) (lf 1958079) (lf 1958079))) (node (node (lf 4362346513) (lf 963862685005709336) (lf 4362346513) (lf 4362346513)) (node (lf 125357547602052) (lf 9150666042126304673878) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040911047) (lf 6789140486433576091660) (lf 16040911047) (lf 16040911047)) (node (lf 3359035) (lf 909834881834975292) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208417415) (lf 878297594512916496) (lf 11208417415) (lf 11208417415)) (node (lf 1053944579064422562) (lf 8855301932278463594524) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1071971074416656526) (lf 945860936517435434) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16846315731) (lf 1062930883168141332) (lf 16846315731) (lf 16846315731))) (node (node (lf 79724190736521) (lf 878307492936286266) (lf 79724190736521) (lf 79724190736521)) (node (lf 16308986035) (lf 9298275998224501112872) (lf 16308986035) (lf 16308986035)) (node (lf 1098995421161226388) (lf 115461539561554) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16846250203) (lf 91266444820518) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698373275) (lf 8855220860888101011472) (lf 14698373275) (lf 14698373275)) (node (lf 1126004372998013082) (lf 9298113881832055013440) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 17248788689) (lf 990866690986606600) (lf 17248788689) (lf 17248788689)) (node (lf 17248952513) (lf 1062958370958917680) (lf 17248952513) (lf 17248952513))) (node (node (lf 2751766533) (lf 1080963973643681816) (lf 2751766533) (lf 2751766533)) (node (lf 581701) (lf 105012487749640) (lf 581701) (lf 581701)) (node (lf 15906726091) (lf 8707628891700623392780) (lf 15906726091) (lf 15906726091)) (node (lf 3293509) (lf 1062963868517138492) (lf 3293509) (lf 3293509)))) (node (node (node (lf 92368641532038) (lf 105564055535640) (lf 92368641532038) (lf 92368641532038)) (node (lf 7315267621) (lf 9150548916650155622428) (lf 7315267621) (lf 7315267621)) (node (lf 132505178595473) (lf 129749620613168) (lf 132505178595473) (lf 132505178595473)) (node (lf 139104933028069) (lf 765702099828031524) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10134659219) (lf 116553870311459) (lf 10134659219) (lf 10134659219)) (node (lf 134152768077972) (lf 8855392014166615818286) (lf 134152768077972) (lf 134152768077972)) (node (lf 696345) (lf 6789032397843495747592) (lf 696345) (lf 696345)) (node (lf 114852675792889672121417788) (lf 8707664936990316838954) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121506840682645) (lf 1134986279256686608) (lf 121506840682645) (lf 121506840682645)) (node (lf 1581247) (lf 1080980466318344268) (lf 1581247) (lf 1581247)) (node (lf 1990887) (lf 945830694041911304) (lf 1990887) (lf 1990887)) (node (lf 3293461) (lf 129749620686896) (lf 3293461) (lf 3293461))) (node (node (lf 100616656707719) (lf 131948912148504) (lf 100616656707719) (lf 100616656707719)) (node (lf 663561) (lf 105012756086796) (lf 663561) (lf 663561)) (node (lf 1135039063399416036) (lf 828739304229896204) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3342675) (lf 8707800059272789360708) (lf 3342675) (lf 3342675)))))))
set_option maxRecDepth 524288 in
private def p26263 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x213c40147ed909e1fb23dbc84f0f6d2086410883090232084408480f906e203a40cc83d10311d8e41e87628fef20f43fb472b90aa1caa426c8570e55207e428872a903b214c395481b909a1caa2b8c81b0ae1206640c85708f2f207c2b84795903a15c20cec79503391e4e3c9819c8edb1e5c0ce40038eda000a3b5c76b00051d9e3b380028ec71d8c0014379808e134c1e1435586f20d52226c55d089911462ae8450881b0e9c2064411874e1042205c3a70815122e1d4848a9b5f12ec6d749d78702275a1e0c3ab0781433611d90cc87370dfc1cd50c583ae4312734c3ab1cd142ee1c090baa1930ec486450878cc6421a83fc3af20fd41961d19064a0f3071483c50e780b241ba712c3af1c490efe1d583bea0b70eac82d5059870a4162080c38102010a861c282a084bb076412e426183b2098212fc1d904bd0ef61d583bc87870eac1e143bb87560eea20ec3af0839105e1d78416882b0ebc20a431f87060c7a191c38306450c961c1832486c30e041b0435b87020d6a1acc38106b108260eb82088417075c105426383b2098a24ec3b1093908160eb820487b30eb41ec431d87060c72190c38306410b960ed82e484cb076413243db875a0f6a1ebc3ad07ad0f4e1d683d287ab0eb41ea4419875e106220dc3af0835126e1d8849a87330dfc1cc439786fe0e5a7d8c3af1f6143962d59084a16b076485a506983864242824c38320d120e602390488f0720e43c142a3840a08242e082a280ef031403b47918f2206723d1c8390f451ee641c87b880b7016c0d850e38c32190a870c7df1065437e0e1839ca1bb1dfc41950db8bf617f42c7505782ba415a86cc0cd0192008286bc5510acd43567288f4102ca37ba869c2bb057a25c2868c4a5097a12e4730449987621262865c385018a41623c7c1b906ca05240b7450d8fae1e3a242c14d0da2121428649d78db20d6a1e0c03d078126ce30a86130b1d0cc619889d7136e0cb44d949d786720ccc548433186760cc419b89d6a14316c485050039cce129c80144998cc6126258acb152195433e8608a6106c6295224cc10f09310d761c0835ca19b00ec02b8076962b2c5419a832b15352c56558832f1629432e4f089c5065227ca864c1050935431e172802104ae056c1af50c580ae0822861c5c50b821d02169c1d305a543061b4836f166542fe141828d1b7942f61d88105093142ee36c835c87371d541cd4823876212623d5c8230f5542e605b829686bf0e041af50b787021b641af50b58bd6026413142a5870a0a92859c37f03860e5a857d0af2162375c1368e0ea16340cc1348ddea15f37546f182771be540e61409038a15b0a84713c6210c3a163a70cce27215a38642138e30a15b389c85684251c3942b62158e279c56389c21e8e149c8f391c0a08d54a1571cd439686c6a15310b42149006a14f00bc852c59d076d1f7e40a87de8eff20543bf50a38fc21e063e48780a143012405a48418b8e210284fc47d213b031c22f509b86fe1d840c750998ec2072c1ce50978c1e0df415b80b70529425642188451049424e06280f0a1231d541ce508f8e8e0e42846c1c70739422e07a877a83d707240f550898ec242223d7c141097a045a07ac83d0f5d03be07a81a301dd42260e5856aa10f043c24e430b86f60c2a842c04101693ffe3048021029e06c27fac7cb1c5f213c3d54787908a1e1a36ac6d50da6163a0f5c0c501e502d60ea81ea816302c400380b4840f075c1034e25811e1062420c1d71081385e7128fff1c2e3fd2712ce250852109c7174e25a03a1104712439f86fe0e7a841c19701b142060a5850e9c2f10bc2138e16a0a70344829507f811e106a83ec6db0926148a83dc03f01fe008283cc5530acd41de1c086e30e810efe02383be831f072c1cf418d831a067c0c7483f898603e408c479b866a0cbc58641e38b32078a3b7c79b107e1dba83ac0e7015941ce0b085568d931b643a046c58d921cbc3625071839e078a837c5790ae60f5a260c6f1098219c2836c0e7015d41ae37986708ed31da44188670a0d31aa409d83208fcb1f9441e87d8a0cf039c03c50658b4200cc26183b6a0c712c407d8118a0c31aa409d84eea0bf046482ec79d0efb20843be505b80860efa82cc6190549415e36b852281030234055407f8102001403f4649875e415a322c6450e62192282bc5eb01321062080c6e106b503fe08080ff036141561d585a9077d414e311845ea0a30e14151471b8c46118a38cc7190e5a1c6a411c84f10451f8e41e87e48ecb1d943f1504987564122827c42b1ea11fee3b487fa8f631da43d8504d875616c41df504b8d6237d2824c5ad09ae0f0a14fc385053d411e1d583be8eeb20a43ba4609826a04e401046058c1215d43025045826e04cc010439d86fe0e72821c0b70566036a420c06304111efe3df884f10810e4e1bb8392a08301cc03a8020a07f40f46ea828b1df540f613f827d04ce377a81dcdbd1d3e09e473f5039850a09ac78b4fb182a2055420d4f9fa0723ec42208f9ea07310bc2148fa8a06f1ccc396815306b9232e46588f510ca0adc46048cba06e232c159886ea06f0ad4165885ea06b016c02f81b09cd3010c1e14daf894612cc7344025a06a40dc01280291b5d40de81a8d11005a33da81ac027005600c467c5033851a0a0c13b8dd4a06309dc14182891cfd) (q (ReplayFast.packedGroup 6 0xe149164c4f809216c41e14c4d989e3144629922f04d23132917c381070a453a629cc510506314a916c08d04b94176018811720ba41c2915c7330e7a1b1a914c65101fa0f32913c7330e7a1b0a912c8210f39488e01e9046a44316b41e0521f8c9e19ba90ec6572191486e1c18385040b015c10251b58c1e46d28c3c47b230d48660ec81d70541485e3ab8642a2d319848b452158d9e1bfa909c5ad20b51a263ae81c9090215a233cc6790d12389a908c72f09e1483e23e920d8e6215aa905c1c90902461a904c5e10bfd45b605f916ca40f1cbc39d86428edf1dbc838520582be1b8c29152038e9e1a0436152018eb21b0a061c0c1018600828ffc55323fb1d6487551fba2120e528fcc4830ad545561ba824f22a908a61148e9ca3ef071c1cb51f5868e1d6c1cf512786da449a8f9d1f323ea3a941128f34a3eb08cc1168e8ca3e735546b982271a4147c6822802105b20c828f7c2dd06b941ee04681d920f547b604680b2a3d7071c1a28396a3d30ccc09686930619479e8f3828b050a3a728f3cdf104fe372a6dfd1e71bc209fc6df51e785160a1474651e59c0209f475351e39da23dfc13e8e32a3c3173456f51df827613ca8eec14f03093fe670c88431ff211048104109821a04240d851d9a3b217dc51351db824a06128ecc5f90bea27fa8ebc007001e01f28eac005001e02ca8e9c1c50aa615928e8c7470d9a14c48a451cf8702054c0d851cd82a60d7a8e5c72d0c8d47261388c30a38f3a3c6f182711de946ae09891aaa38b02348e1c5e104c11e961278363051e1e943d48e2f0fa20a5438f8392a38338bc3e58394a2b706dc3a280a122b5420e0db87770f1a420a8dfc3d908c51e4e3c980d8a37b123427751bb890646b631191aca3731d842b351b78d9a1bfa8dac2b70c7146ce05886051be546c601c8078909b04ec27847bd8f7a21328d7d0d9054914861d883af0a4146b606882a4a3571a5c18551a98e8a06dc2fa809f211d469e3b687f4a34b05640d851a38e5a1cc429281a908bd46862868170a24f0524367912702e1020601f8080a33f143437e519d83f20a8414f873b035a0c8a85fc0d1217d45460e29150a2d70e048b5519b807246663ca8020a32f06a40795195807a0ef28c9c1550a92062a8c8c1c90ea615aa8c7c57520fd46361c9817123171e343e951899ede0a2474b515b8be6456a88fc753223d461e3ae856aa30b1d7c84651058ea644128c1c14f02a241028c0c0a91ffd454e0a49152a2ff053c0a88020a2fb055c0d8515386da454a848c1c721211e4e3ba8792a2f7173c03690aca2f31cbc39a8716a2ef37bc6f284251bd145d61278ef4a2e710a47aa51718d421d028b7c40722db1844227516b8dba0d748b4c65d0e81070e0e191678ebe0e728b2c61105293ec67d88462a2c71cc4152516180b201e28afd15f087e10b47a5515f9ea210a47b146e18dc20d7a8aec6d70a8e1c5a8adc0b70c1e423a8acc3730e8e0e4a8abc73706bd45560a491538d9e0d528a8c75d0ad1453e2f0825ea29b16b41e1514b8e8e45261c986ff228f20c43e6514580d6036a8a1c043077944ae3a6912aa2830a7c152861d04c544be0cb912ea27f38bc3b8513d8a8e159a89dc6d1080e143a89cd0450645114605f8450a26f11942b151358dc6149a899c0b908a20fbc31d5131807e02b2897c39322120362896c60f056a44ae8869129a1e218e2889c5f30e8a14f40a586cd080e1bfc889850ea24f1bfc286c50d1095449602b8206a107420c0b851238b520eea890d1090725447e0e285550ad144760e2856aa2370554292511980da036a88bc5c707b144560a585350d9a143a889c7c9109144460af86e30a49443e089816e8c7b1cec27846378c7a1c7c31b510d8372442e3a68392a2131ddc3e95107818a4142882c55521d5440e06290c6a203209c31d50ff9ea210d46f750fd806e43ee04780b2a1f310cc6f250f78f1a05c287ac6d70a4943ce30683c708a143c63ea882ca1df07242b350ed839215aa875c1c50acd43a63ca807aa103420406d50d38fda1dc2863c61920a142fe3119050a173184414b50b18fda1142856c0db210218ea854c7fb0fb9429e1108e9ca14b070c1cf479580a601540d8476b8ed61e52847c0d90c7242063bc882ca0871b3440450038172036a58ac09f1be5215e30c82a090ab076c86342a383ae0a8a429c385215921468689002909f0a0485847af804e1eba260c59b0981211615c90d2890b15642424843885e42a241fc441214d20f614490be906f0df485c482986622c5240bc377211d20561d190a490131564840418f8eba063a0f1c1cf03c51f5e019883e872b0ddc1ca429586fa0a52244c1bf20850c361bd830c852f0df414b440f874e103a16ac1d305a90e461bb8390871f0ddc1c7438d86ee0e321dbc3a3076d0f361d48488874b0e941e644878752121a285c5590a15143e2ac850e889f1574227476d8fae1db23eac7d70fa91ef63eb87bc8f5b1f5c3d647798fae1de20cec81703391e3640b878c8fd7205c3f547f3902e1fca3e4c81710111dde40b877680071f2400147a18f921e823dac7c90f691dae40a876a902720544094801902a20023fec8150ff9209e41488268fe320a43f847a990521ea2418c8451085201642288048fd321143f447c1908a1f023d3c8450f4d206e427881a9007) (ReplayFast.packedGroup 6 0x17443374c618516193407d83cd09c60f642728d9a8f5f164432687af106648fa3d7c0fb0f5d0996132816510661dfc8314c5f8c9a48fa3d7c77f0f5d31663c087ae981f16440118c591a1e03ec6e7822d181e41c262dc47d07ad316662c8ed5050e3faa62cc403051634c2033c067022d103e217840e986f15cc0118005186e39c471c828b1b6930de61b83d909c6317c62d8da918b240ba62fce351a1631660a08c5898b7316c0a0828b1a59316e62c828b1da5316607d864d079a315e3ff8c538f02045a61bcc371c423b04145901a986f0fb46d48d2d0516342a61ac68b0e2530be04b809906bd308635491de983f15d42b9845307ae003c20c4c19802e02ca60ad0a9076d304e27c811683e70b543eb836d0ce107c60e881f103e61daa606c1b92319301608b85030cdd300e07e865109152ff66288c5a90771f5441d47b5806e419a3cbc2d50f6a1e5a257c74b07290a4e61b83f71889040e081829317fa30d462884ae97f71f7c8324beda46a045a2dec161016512be617826918610a4e14982ed095e48cc5e481d105ce2fb45fd8c8b183e32546018c870746130c32680fb18a2099462b882f106617643fb88190fbe0f342da85bd20ca138c6478433084e0f4c649845319212fee5f6829305da12bc9198bfb180e326c6288ce518b52fee6028bfb1842314460c8269183530166068c1501f6130c0198c13180930566288c1518b20a0c62a4c15982a09b46354c1581f6130c0198c1384ca49144194c0d981a32946288c7504d2317a5f6c2ef182a32bc6288bec85270bbc6328cc30526304c6568c5118c609a463e4293895e48bc333923307021ccc39e837f05da0b9c1498c1918be315c62c803318a6418c3608c610d664302629c64d09861dfc419866f0d663182149c293190e09a4634429399d631ac5e482930cce1ccc1c1873d070a0dfc3608ca90d662bc46298ae499d7199c1c087330e7a0dfc1348c1b18ea00cc261864d01f61b0463c86b3218219bc86e811899cb09a463644af895e16842cd8cc3997e1e669178c6d193609a462d44af820612bc2ce879918cb33d49178caf17db32041348c648f33165c1778c44895f30dc1778cc28207040c2d2859f180e49d465f413f894e4902081d26f020649dc5f69233179230a466f813f095e083c63c44af806a1e6209fd23319be12bc07d803517920e041c18cf10cb20bac1728c970012004410890710f3e1dfc08b813f00f22fca66ec017001202ba66dc00f015d334601b9258984b002400b80ac8c97192c5e44bed82062fb45fd8c1b18a2099c60c4bed97da49bc08181dd184a12ec6688bc9006a0844923907099a303dc9384c258cce0c9c1824beda4de00d40819277246633445f68c0d17f6300c3cc82eb18292fb601a9233184a336c66e8ce50f320fe45f64ce585d60fe45fc4cdd87f22f6a66dcc2501ce336c1f88c9299b700d491982eb19be33c43ccc79920e130961fc8bcb01ce0fc46124cd19792083c5ff8bc9041e314462a826f18d51e6632684b101f61e643cf879d0fee1dfc41083cd022e13ec3374265896219348354103a4ee498c2c28103180e326c132826f18b5040e1748bc9006a040c41a87a120e2192e107821118d1040e17492630c960bc49198103181a305460184ad2461040e17492630b0a0bc40818cd104ca33c466d86b518ad336e66d86b5190d272619683391391336e66e8cdb192d337635a8c6899b72f241c48293247909961c0838504c9334691982f119ba498c325866f00ca00fc1f883df19b645846684cdd8972128c6724103807e498c325810305e248cc93c927b093e33ac25684bf24fa3372675d27b093e00fc67284a919d649f60c18128a4f719bc678527985d207745e481ed07060dfc64b8247066149de1fb926e99b72fe40738cdaa4df301c628926ea4eb49bc1c083850bc20992208c509082149ce15582bf15dd49c607d8381070648cc172865919c949762be8606989b0e041c1838504be497412e4be58afa17fa5e4cc4d17922f92937cc5b04de326a936c57324d715f4301526387020e0c665c10305c932ee2d3870f0d1d32c632b8105099e208a5f2cbe5196232ea132c08d04c932c693183df19952f9693183f707d632c25e4cc4d17920e141c185730416015c9318be507da100c6654be597ca0fac5f95269940249969328b1aa4cf15f420c526586560ccc5a44bc9989a2f248234c5d81f2302c86e87ae981716546054bcf8e660e0c39e837f179d30ee2ae80bf033924be497832d12612f3e1a586870d7d2f26931838107060e140028007007a0124021820b0afa09945e48bcf18ba09c461d4c0f8f3e1dfc0a08116979f0e041c2826507da2f3c1388bd29817193c91f4bc9981e302c1f78bc8a4c70e0c1c292618b8e018c1054c9999321adc35a8cf09933325c3588c98a4bf105420b925d8afa003c105525b8b520efa92cc07924af003c0565255a31605ba929c4530c91494602384d30779493e02383bca49b144483f524b80b20f62924c5ad0775491e3cf92458efe4902921c5ad244549060a18116a0cf0164833523f8d6212f43374e698b5a39a291ec383070a0dfc91dcae10666272a91cc4d1077548de32b868e9cd31344734523589f60f32919c3810706043c33182e4a4631ad4337522d96d20ccc5894c5386560aa44e94c518702))) (q (q (ReplayFast.packedGroup 6 0x18be3f08eb304d23a2c2ba9247011a098414e904d1896312419385790e6e1cc430585b31daa010c05980af21be054c0e08e4506ba473c160862f059a0c443048ab315222aac37586970f7a46aa773cd2f1ba7039c6e8c037015d30be39b8455185e106269dc1c103091f8639b87310b6216bc3898d3b0c621f8493b821b0466374c1418dd09ba70ae415d8b47211a25ea6e8c5750ae610cc21d84211aee3b9c70192451f7d1f8669d86310e6e1cc42d7871305e616c42ba8dd1153e086c119828104d20b9c77f8dd304d215d42b99075109e354478e87e1224a107c3118e251e4537462d883f31f9134ee91f8283247e18ac39b87310b5e1c4c142826d24ee086c11990cd1dd234ec6e88ed70076023483650cda0ea3c4c85790cd1a8949de55c85f915b949d61f08e04a48b44943118e24a47f1cdc39885af0e2615d4922828104d22a7c15e821b04660b9c77f923f1ba7374c8268ed8a47f09a483a8f13109e43346a84a9f8e622a7c91f927185ce3bfa91fc7370e6224f40a9923e953f49bc56e836b153d49be160893d21be498e559836b153949167ef85b11f920fec1f092451b093ca602c83d69dff1cdc398835d033e054c1ce8e4505722dac1ba8a5e9c8b2b741b88aae8fc339147948f1d1dfe419432780f90fb21f8407a878105aa0da43eb525d8c9e03e416a5247a48e0a0c1408dcca48f37041428eb2a48b3f4c22c90e6a0eb15d42b99074927b0b041619241073a071c4ac8375127949065598375145948fe173835ca47b0704076523581f20b4a866c0e72199478e14d8d08a1171cdc617835b06ba09840af8623211541d614d8207001e0982789cf13050609a47924f139fbe09b4789465188f241d21d4c3a90ca11e9615487a48cd7166c335516fa3ce478a8adc47722b544b63a6912ca0e300c48384cad805e32b2364c3810d9130ee1be8c3aa27702fc8b750f3829a44ea6c4c46d21e504de09b8d88a0cf0dbc8335159837245628c9c1c5232548c63a990d6907f0e8c41f418f86fe063a90ec4cf2439489613d82671e29477e13d82671e2546e61f383f31d6d469e02190faa31b47cc11182311a590f6e2bd85790ae600dc02c80b3015e0f6c07280df1ffd45de8a0825c909b1aa442651658d260c2a8afc54922a14526046808920a144ce00b800901d20604056512f82aa148a88bc1c50ac9440603083d4a117178c20e4d998b7e0f5a6cbc05d036136260ff8322845308bc11a822887d336246cb8d9907de0fa26cbcd891b2e36341f38d909b13422c6c450c1847e01fa845cd9921160fa26c4cd971b11422e6cc84011fdd0fa61f48ffc9b330fd41fd83e320290fa620083e91fe1365e6cc8da107c2365a6ccc3f307ba3662843c0c7036122360eb83ad0b8e1b52445c88b111a163a3fcc80f0ff141d630680b90fa61f443bb87f3104e44cc06d50738c36163a835c5f50e8a18e2833c2c12219418e0e591b88cb31964347505f812e146420d504d811a098a739c74f0d7d38ee1ae81a7063938d634386c49b9f10842258b7485a7193c1694db980ae01e26dac03120be41c2698c23f00f934a62d684d10785346601b808d20e904fe07d813e8cdf12c43374d17a44a41c2689c4c5142d344611e90c49a1f16142bb86069a130234130465181fa19443cb466b8de219aa67bc5e104c533d68d3844e99d7015c03e4c038a12300a3b4c7690fb933962b9925c998716a482d4caf8b520de2656c429076d314e62987e0994b01248264c9b90621bea64ad1470df5045e08b8c93a1ba19c2648c2010b1d323e05f916499170e54643d1010fa131961d8908698c7177c20a4c6180b20f5262fc53d08ee02840db874506e60b2c897918c93cb0dcc1b689e498271d1c3669148981f457c8bb48ff83ae075412147fd80c6445a3d7c7570d8d1b263a886c88ae303e4327811704cb422c16a402384ca15c40118833009200f40238d110c9a34b41dcc595247d008e024803d008e3444011877f0f5d0996145802318be15c447f849f181e0a1c132864d077200f43fe85a3106619c437286071b091ff6326849f0efe1ff460983cc97db1dfc3fe8bec981f00f40238c0e98bf011c01e80fb181f0a1c68b4265807a0124023826501f6303a132c03d0092011c1328c0f9a220a2c68c82710bc2344a132c8ff0ae200f41328c0f050e361413885e11a89303e024803d0afa19340118c0f0ffe1e043d7c7af1a451046043842d0821303e24f803d0092001460783cc84cb008c2cd8265007a01241458d22986f09c46a84c0f89c613941ec8d268ae300f402485711a6123fe1dc83ba8f5f0594831476b8dae147a2f8c5e10c0516de2ef84188ae30a1c6c343cb8bd6106a1dcc043007a012402385ad0b520ee41e584a70b6e15c22e5c1550a4d16de2db84a51ce516de14584a51c7515c62528db8879730dc1e584030ae1103e04385d7081d15c668c8d11051633da1e5c5750b2215cc0118007000a03ec607864d0f5e15c46978cf907961fdc4178c5e87970ea41e6848b09c6141c1ec841b1a4e34a42db80870bae10bc47f83cb0ed515c632680fb0752073c6308d0d0b960f3424584e30a0e0f6420d8d051a0e16dc2eb85090ae23424410877d0ce2418c37290728b97073c3ff87fb0fee1e8441781e30ce219bc2e585f10ae131863268c610ffe1fdc3d0882f03c6) (ReplayFast.packedGroup 6 0x422e0dc8373102d41d60e480ec9ddb20143e64aa78212126a0c8d08b032207a4133827f04f62a9c1078f1720ea3bb2553d08b03d2099c13f827b154d3e2e0a591a1236d366e7c58d9b07be364a7c5c3f907da3fca553ca8d0c4615d439b8f17209a02345538ac31c4a2ae47ed840715aa057c2928549016600dc01f89c31b0a050472f4aa7951a188c2ba873705822a9c7c580e71b0a38945528fdb080e2ab40af85250a9202cc02191ab87f23f227c5ca8d0c463e2c7ef41918e6242320bac1c9241905ce0b9819102e94666232856a986b1cdc3988c34a11707a484590cca24b14a483150cd84f609fc13e8e0ea1171bac836c73121be02c27ecc3d7019a0a7a7dfc2c1058625b27ddc2c1058625ca7cdc15720813aee01b8ebb006e30bc14f4f8b85820af42368aa69e4708c410b8e7a9e1b00dc6754eb59d6a0b0416182ad12b53ba64e18339155d34e67748d73043634e2774c23304323b8a767ced11dd234ba508c4f709fa28423f0c7e105720af45b44dcd9d9e373277fcb4705522bda4cac08f015d257e4ca82bf16d121164af82c3055a0af44a546eb8dd6211416082c312993aee06480ae9d5b2dfc2fa8b82953f2a7c1ff83f11a492a7e54f8eba951b2a3416082ad057a2a1a546cead155e0aa45464eeb80c6081a68dcd1b043634b2774c3fb1d7d3b9602180b29dab17d42fb8abc9b9b3a2c1358dcc9a5703246954ecf850a09b46dd4eb79d9209b474349859d6e2614233897a9d6f0afc2378b528d5f1cdc39886ae92bf3adc4aa82a712bd3ade15582bb15193ad693989710552257a756c2b9054e2bba375c6eb108a2552753c47d153139e624183e89cbb1cc439d86c68c63001492b462b8c6218b431546319da218c47644d279cba34941ef8d269cbb0fb41fc8eb69c8b116403183d68c5718ac7634a91800e2a4271dc7310e761a143614a99839215d42b981eb153134ae046829e97f72fec676c1ad01d92a6607980c70c491abe2a8871085ab071c1cf429d8e621cec35f41e983d20a7416a82831d6209b414182850e620e642ba87370e7616bc38986c11f32383478a904d011a098414d8eeb042e1abc67681e70fc20cb454c82d71c7533b60f38aae8d5f0a0c1428e0d073218b416082c30bea1abc7ee897501ce092216ac2d50b5e0a0c7584bfb8aea15cc39f87bd01da421c062862485ab0a0c16a4a9f87f234aa377c2e903090b5616a8eb08dd70afc15d8aae8d5f0b0416185f5057a25648468ab286630fe469142d58b6215d41798285050609b47068fe91f8e397478a904d05ce0d347c5908b0c9e03e47ec82d5084e0cc22d9c15306b90a760f48fe7153e0a7476881e71f760e2439d87310d8240bc6768cef07321cdc38985750c160a041348e331e4e023483a82611de2188c10b8aa715662ac455786ef0dd61abc552872b08d216ca54fc5af1da10a760f4829d03ce3b4249ec3f91d7d1a5e062829e853b1cdc398871303d23f9c2bc857504d21a5c9238ed51d160234826907504c239f4311829d127a3bfc1ab82dd2132391415c873f155e211410c8d2f006e03948cc493d84d23a2c923808d0e7e1cdc39882c105860af449e90df02a62a94324894d15662a9c1ae8ec50152070437a840703623b3c55686090a4e153424c469784d20a042ba8a9f1c663c9c15e9271209916ce413863287b710a4811433197f61eca0f4c57507b607a4315828304da0cc42d792471d463a04046823104c20a6c1218696866307a41ed826d050618ac2ba87370e621cec38986c10662491c75a8ea31d020234359823104c22b6c14d82428663079c39d87310d8218ac1cc833104622abc56d833913850cc613682830c563c0483a8ee1043649da0f4c73107b60e642ba81e90b5a16bc75f8eb3248e3a9c134823107123a2c04682610536090c557863105863b241fd894d01ce34ba0f4c73107b60e6439d86c103d23acc7538ed504d208c41c486b31d162ac45b482430536373a0f4c1e71cf209a439b87310e260e640f48e45046216cc83a8f0c83d316c439d87310d821cdc38983990af21cfc16082c3055a0af4937893d129a2a1c5588153239a0704062835d04ae06c408381e905ae008402a83311f520fec6ba4e798e761cc436083991fd63e6c359823103ce1f826e7c2c1055a2bc23f0cadb05822ac2317c29b0c4916ce10d82311dc90f6e2ba873f0c5e16cc315828304da1f849238e81011a0984311829b0c9209147568dd307b63abc6e78eaa8fc3079c31745b38c5e15d439f85b30b5a16bc759924704d23a2c04682610c460a6c1228dd307b646e476445b38c5e15e42ba873703ce3acc92385b304d2010c745904d011a1f8405780b3048a037c82080e502a6473c624c10706b930be04680ae9523003c03c47e18e6e010c8f1835e8f7b067c0d480ec86bf0d7c8e6815b016518be3f0862f0c561a5c10d828304da39e483a8e808d2f15d439b873124ee2ae43899247050609b42d68ea91d02109c219904d1d5a30bc757462f8fc215d439b87311d661ef434b86311572491c134862f1d161c4c04685ad04c23afc311841f0c923b123deceb3043639f483a82691d151a5e3f08ec91d661cdc398924704d23a2c046862f0e2616b475f8dd307f634ba317c7e1248e15d475982691d164134317869705d63bfa34bc7370e6224f40a982eb06b9)) (q (ReplayFast.packedGroup 6 0x5ce16090990c32188c4a681730d2e124c281886d16aa2db45308b491c4e17d43a281b506ea029429e9113224e2d9c96d8b328dd30f4c80d44938582426428184ff16b905ce4a6861925620b0c16090990c461cec7dd86eb10de218c4b5897512821d24713855d0bea0dd40b98fbf0cfa4a6c4b28333025a1ba47f584931fc91ba62a2896f222625a2249c69306f61cdc305873b0a6a1ba44b7881d09261ee4753866482e71d24334817312d14b7627b8a20a5b715142499204a5b3154483152d78cd205ca96ac26d1d0140e681c90aea3cb36fc8f252d391020ccc46a486d91ee0b04492486190c20ccc42d486390c621b415f88f290c70b04161886290df4b4c47a82bf10dd4b4e16082c310c94b4639d813b25a230841d68e2703ae076c19252d18c3a188439d83b1252a389c0eb8324a59f0d1c84d4e458b7e3912966c01307ad4b2e077905b07d14b260eb81d504814b1e2aa8716a58b15fc2c28624900b157487986d110094b0e0d084eea583152c83e52bf82b6098295ec1ad01e54aee0d680f0a573067c1ce528b8a764a2a900c3490d0e480295bc349256b1a0c36152b383924a8c01f807520e94ac62ed86008d5f1a3435752af83ae076c18f52ad8bca3422955c7370e621c4a402c805103d4aa62ed8602a0e7187c83952a785be0d72952c00d003602ca951c73f254303fc09446798cf21aba94fc15321754a6e19f81f92535123e39b873b091e19f4332529d807e04a294dc2db063d4a66398873b069219dc3604139891e13bc275813907ad4a5e1d883ad09d54a560ed83b10cc6163a949c2db06414a4601b807c85c70b8c1ae469783b2075c34b518d929a180a792d18d045e47ca75bcf251d6d406e1e3901a9dd313c477484eaa51f0244130528d8a4e069c2794f2584fe3c924a6c94d24160642945c6fd0a1b14340b74f259e4a099c764503d800a003c0e080b29f5b07b4121481786e20ce440b4e7b844e083c69e4a879f6a3eb41f08fa0846739147948244843308cc10c82251cf5253694581910c3240f44a68a87055238ec4b04a87a51640f44a68a871c7625ca945c1910c322a1c81e85031261483e3a18669241d4a26280896c82e702941ba811302e540f60c8894d150e186415f82ab139638ec2818af09b9b40f46e64931925a0aa44984e3b869238ea869c33f2511153e2a7911a950f49fc4a641738bf214f40b9850d0e05256e86980d4929b064430c909912972a1c4a582b9054e256a4a5ca8712960aa44a64a8785760afc1558a86a5130b5c824528782760c924e8c9d1054e270a942c2bd055a26c2941cd2b2281064684c8190a4ff0d143988398a4e30d141cc51e383f2090a8b2d0690c09111e0cf8522832306442d387310e761afc8f1844722ca27c415f8936a2cb064422391e30e62289427e91651429478e0c885a70e621cec35f844703221cc47cf91650a06257a8b2c1c90ace15443024f9f8a0613fc5da4b2786720cac5934985867e0c12223c2c122ca0b0422347eba20a1812223c1910b4e1cc439d86bf088e3ad431181910c0a120c88f80b105863eec4b589691282173423680a51c59111e22381910aea15cc7cf86250c0a0b0439881c900ea16ac2d3829d0fd611942b49093223e2a642a880b3047a005c09483048fd71cc40e485a90b561fac4f989e90b9a26141da90d713d91fae0e487310a0613fc3f54ee9826a126a54cc1c92126447c69580b2930b3ff475e80e704fa386a3f5d0d716b91f860fc833f0485111e0c885a70bde1cc439d89850dd649c493f81c915322fec2328605013a0ae455c87eb146e478c15c873113861f8422347eb8e6e1cc46244447837a1d2c1b783910fa61fac22390d715911f86398873b064e3ba436087e0a5030b5c85d527fa4e2261437581910b5216ac2d387310e762abc0e48605168e478c2e890d716b60ed475e82251b2149c61609270a4f3069c1925271930a459637581910b4e1cc439d82bd0c0a45948f1c6bf0fc145960e4873121ae13f45544ea7859a4592223c3b50a72111a4c2c985032216ac12281fb0c46366414d85a91a4e09ec133922507d63c42624c5550e2926167538eb48edf07a416ac34505a907a60f482ad0582272a0f4c9f105522742038c76f00e106462b992790c4615ec0f48191130a09fc133827d24fe478c7948c4924e238ca624c23d0d2e03142bd85790aea1cfc39b80e5011a41348208157189206c28f1c1dd048a0a6c2b98d511e4e0fbc8f18f211c8a3c9293fc57b03d2099c13f81dd130a06442b9927f24f31cc42bd9279130949fe311824b1e52090c14d903d1e4e3c8407383e71e4949f607f813ca4f70fbc790435786ae06c293cc5750ae61894939c47d21d93a9e2ba85731d4e1892907c5370e053e7e0e4920e8217042c0d84dfb9f3e38046fb84271bf543362138814930b07a44c290cca4e30fac711526f82760c8a92bccfb1bb60fbc6ee5245868a426a906c01100f141b67198e1d07c2388a4c2d06d1309478e2008f26930b07a40c89245130a07748f18eb4930b099c13f81dd1d6a188c2418eb50c46261490652459d6a07a4133827f0322077416082c3248a478e8f1823d1d754916311896b08da120c906523f9e4e35441fd8f1ca41b3c9414d8244a3c700dc03c81fb048546e60d0856aa343408c7198429201506460c890cd03d1) (ReplayFast.packedGroup 6 0x36644984b6596ca443c7a983dd1eb92d967a68f5907c23db202dc7310e764adc1198b6500b540c68188efb04de3a7a40ecef504f23d123b7c27520663bea02dc17504661abc23e873121de151c96281c90e6e1cec389805b04922074498405b867e0bd43b782450bc6016c8ea87bca32f3bd47a282731d1d321e3a68c87221945560ea81e500412c3e1998b0e94972a1c1f983e71f3926764ce8a4aa24f0da459550f786de0d8c529499d8672267271dc00b003202ca624c5cd0c752d9639b8731258d24c6774897091ef24c447b42338bb643dc30c8b070466180c39b87310d163122583c1e70c0521563a68394846743dc30c8233018a41d403a80730bb6180c3f0868b0af215dc0e4885495330cb419c89d890ab1cdc4e592a306062c1c42a493196ca0ce49694233a1ee18642ed8603153243dc31186210e6215dc0f38e3b0d1608cc4968931224d18e63a68638a24f1cdc398873b0e2a0c0c2a3896509d625c288dcf3507ee3cb254cd11b01ca43dc06286190bb61cc42b4855125661c3c301807503ce0c1411e8a98a23707ac87bd20b21ed443e1f383f31e9143de0ba85db0c0611f431250df9a16386c1f18e20a1af1d3431a50d38e621cec95a501b8e9a18d4878910a99230cfc957813b24de4a4c6484ff993ae4afc85d4fb389fe245a286c50d0dfd292e525832b135938660de81b913592cf6172830291ef23dc44a4a55967a0d9c1b98a54967b2a141b28b3c8a97152c38848439c323fe44218443087e3fea377c6ef1f653fae2a490ea9f7f04940c64fbb8a76443a7cdc5f3242919e633c91529d4f06842b34e878aa21c526e7c5492235287682d8990862b092c18a824493971cdc3988551143925ce583802080b71cfc4e5805b04152596087849a9273151c388416d85ae05b41ae492f806e01e2332c665125e0ce419989648ccb25cc49c832b12cd0b6e16d866499db1cdc39d928c933b2684196899c96cb4b4c196887a91ef23dc19588d896c31c3c87746ef82a61bbc1ae4b278b4e17fa589c67b05b60bf2583c73f0217041c0854b0582b63e6a577c1c9018e11f407843918e960e4250fc1050251287634687149423031c22e49df93be0cb44f849d1964e48b24e5c05f0bc526464c883f7080635da4c8cfc707f2360a4b8c97109f2140c27f8bb092e3284450b84f5143d25be2df83d291e7068467646258ae61892437cb6b14be0db4598481d80c6366240bc8eb08ce23a23c8c1a125791dbe2e082448c4b15d431245e38e7e1cdc39882d48833178c20c4717811602240d846e980ba0f5a249c5e504c1123e04a81b085ab430c10542a784fe3c5a09cc177016504be09c812f091e0a9c94289d0854f04e4097848f0e621dbc15341738b1a126a097c2a702721cc4247812f211a2a32097c2a7025e123c40b82a902e6207439882d509262da2097c48f102e0aa40b98731054e0b540978b688643067c8cb416d834e0c82097c2a90e620b5452f81b5129a1cdc0e4812f25522d1c35780a516d61d0c1ba853d0bf23e2c3748b65166215140af85691c62149423e85e31c4904be154873105aa297c0da88f511e60df44a6873716b6044c4378b6b25522d1c05285390e2e1c4c2a3867b16ca41cc2ac814b16a605b405f87850f0e1e44401812f025a43cc5b08b1321a62cc2437c86f168d257e8ea820a926300fc0598891802e04a243fd1df1d5e09a474346e9a2aa052437487c7050a43da40bc1730272253439b8731091e21fc52192a9258e04e4247817315ee21fc5218b070e622c2486f85f915de06f41b888170f9a20c4907907915fd21fe0b98139091e0a9c43f8b0911221cc4496c1c921ad2246247817302722c1c2808afe90ff05cc09c848f160e0a9c39881c915ee17e429e886f15fe21fc84c8aee90ff0dd43a181b5102e1f3441891b70ace1514582486f8e864b5a344c5550d11218e0d092ba891f482c153c1390e62123c3df886305560a9c938892a90c704e4247892d0f7e0aec93f89b08f7f24c415582bf1395123e09c9099091d1ba61ba91550cf31efc90a448f8a060af615e8961057e2bc215ec2ab055225ca0b9c13902e60ab415e87310a062a3c16a8dce82e7189c42292451d6904e64a68173091e186444888931c4e188c51286210e7619e409c84f7143919e630c8a2509fa2852247c173213218643108623129a0b04440887f13e6389c37492a90cf2123a374c9eb0b9a1cec95889f50bea123c09c86e913dd123e27e89ec82e718644a68173091e218c34b92a910de19e4281892490df18640b98f9e90c718640b9909912be218c247486d801e03348a048638c32218c437894d1d4e186443682bf0a02262a436c619092714045ad448f82e6426430c86210c46253439d848f0d2e140c4368e27092604e427c8bbe892718647cf448f929a1864958817321321cc44af848f057e265c0de88170fa61e341b88501131641e4058894712f614f405281710bf2052c71885451321123e30c909902e6257c4a6886310de389c249897103762dac3a1873120f2297c5a3853d014a17e48938b3109f60b7c2478b60892718640b9909916b614044af41738e6205cc4b781c921ae124a4b7c173213218644a6886f10c625bc753d2a90cf125be84c896f1f752d9e30c92a892df0b04161928892d72534954417382e6124c40ec73120f1)))) (q (q (q (ReplayFast.packedGroup 6 0x8ae1159070810f021c2064cf387fa33ca985c49f07794c260b385408fc71f8c4065307834213b2982c75507314c0e1c1869f0e814bb615f92eca603186408a52ff8eba12043234edb858a1d3476d43cb81320f2a97ec47f018a416497cc06325f14bee34e86c08033002c00c80ae9e3740d41054f199e323c6c1f78d46a5f3171c1eb52f78d4a13c2977c61920b24bbc15052f587be356a979cf7b1ec610bc6f7465f8cbe196c3a044f38d421d0432f84f2a5e3131489152ef8192098a32ac6550ca61d02976c1bf25d70dc41c95119858a06fc2379118a5d3047409190d8a5cf1d3c36350b9817e42e234cc69b0d32163a852c5290ad11d6e3ad834721494b963ab90db0d3219d436040db837e036a971c5510ac547ee34e86be81b747ec06d52e18596215296fc47b0c2e4b6e3ae86469ce71a0473952cd8ea2191a94dc5a10fae193c6494edb8c1e02dc0c84e759efa12cc7ab42119db60844115821f1ce925be1e9896f2513170c3a052718ffa0a94311896e9dc71d642b34223a432008486c80570549083e10782231dc5004e005801300f51eae0df8638852f183c14b87ab18931d24624526fa3f603628adc583259944a627a8916a243448406e4fb58afe1ba25f2c57317c93b6e79a8edb1d193e8656585cd15913e2e0db8375013e3e2a20ac5e7082918ee163860d08da18ea287c7350e0e39ca227c7590ad5046e3a69129071d04563ab86468003046c0008114832f101c30687450be614c4366863310561f243f9850f032e113a515c36714553bee0b3816b1c912cb652d8b2d06da2d5a54eca2d15660db454e4a8386ce2a0a77cc5cf0c6d2a1e6f882711df1292e7d083f71f690f765438a4b1f4e0f747d74dcd856e456a2f2cdcd1df517062f285c09a3718fc68d520f83064a228bdc753241d434e3aa9270a0771a8c94d44518c2211422a7c6d70a9d3bae354926e99eb171c7754bed8aba33d23cbc1d30f2d1abe07d8bec832311e48bd405ba5b6064402d86af2329016e02d90d3025e064439892732075084676f82111d394b6e02d81910e62434c097920b24e6346c81d52d388b23662959c70f06093b6e10a8eda95130cd419b8a16856b0b1c15a8a889c2f385c96984330876108470a5293a5664b6c9498b48a5b70cdc19d89e8a5af07242b452d18d6a1adc7c05293866a280280ac12f20e9272e004801100f9081e01d90d680b7482c4e5819100b6081c80a503ba1a241d2103d0910d061a344b886830cf61a2c1a5813b25a2081c81d50158e6e1cc44e587128f474a4c25c84bb1cad08de11b87a30f9d3bc680a8ef0a0573b448158e32a5a74b4c21184351ff54b4e70e841f1c5540561468277051236ea778cef11b8209cc6eb4ef185163bc27f7d0151fde0fac7fe501587ee0f7c80a52cb8016004c03e50d180b236624e5d0910e6249cc95481910ae63ca439d805b23be0d2c42689cb12e140f61ef83f707e24052735c1bd2079214642890d10976128c73542af855e2bda963c3dd07e63f42962c5a92445081e02b8206901f069c29147db901e1f6a86bc5ab016910e621c843f1e99429e15782c715fd06469058190a06718fc0774efba0663bea81dc3410e6e1cc439d903b0e2540fe06280eca07740ec1a5503da1ae215210cc219214d2fee2628c4e8c5f0b5c4eb45c18b8218ba110cd551e6a088476d4191a07e04bc0c8903d03921abc5fd83bb1eb140fe39d91de9bbf0a1c6ef503b85d60c92549c9b9154a0cac5495033a07609cc81f4efb9be63a7c1388efa9de309e41468e809cfb40cc13c828b1a3934fe69f8ef11da2084c6d44d3f9cfa34bc10a8d3e9cfb08b473e52bf94720dbc55850d7a1e2435a31cc63922154af667f83fb1bed4aee6818d0507c2342a95bc5d10b9e2ed282bc5d10b9e289231cd0f10c7139ee82b85b68737071c1cd4d1b8b524aa210cc2191cf6346a95aca8b15520ad456452b393722aec19c8aa49cfb39f41108ed0861f0c141878302a547168c7c142078b82081a949cf57097a392a944c03f0992287a853d0a71ac24a2468f50a7a526429c73a5293845a084c76f528d9ac208ac68f4c1980123062944c22d042a34d2942c64d0ce148566b18d1f04e6350277bcf6f04e63bda81ed215207949fe27b84fd1225485639d91df025d40f681e92151eb148b67bf84031ac548563579142a07b1cfc0c886150c2e18fc2fe92cb242a40f46cc4191a55206442d48f5887eb0fd46ae8f6d07f63d321fac3f507e610046ac43f59ac20fd47a952158f220c8407990870dd130d639b87310e2630d433d89b2a41f15442b451df8d0639ca8cbc5d10b9e2e4a887d10f1b0635dc1f98d7ca21f443c20083fb1f81443e7e383f51fb940ce67d827319f1276e19689daa05709c47934c379a1a30dc6974d439a86403c25290009a87128c25c902a92e7076c4b949658cc62592119cd4304e6348202dd20b0e621cec95b82330d5e40cc03a83bd025e016c31186211e5241d683a8f5d07be3d4a83ac3eb07ee3d22819c7310e764adc8195031a062465a819c05b04661abc0629075228604bc7accf591ac20fe47a9493192623a727acc40307ee3562498cef904e63dfa02dc7310e764adc02d807304661cc439d86af1eb219ec87790ed0a8e11f44984f5980b608cc35780730e6e1cc439d87110a8e43b423e92c51263) (ReplayFast.packedGroup 6 0x20f413d9246907b20f474f82871be53f1e35492868bcf131c7e345178bce145c20d502788a64be2049c09308ae105a20ac5170829307e60f8453208e0014003926707ad315e2d690468917315c2454fc78cae144424d4fc1837e0dbc04f91209f37442406b414982920db40b84efb9df625641658ab29df70b1c16489749a2f0624734818485a720e43cc41f78a2248720e8c0f503a2193c07c88190ec607dc1694cf3a2d20b92671c5770bfd32fe16584710c7132562d38602981b02946064c6d835a13b2616c5ab0495301e003905497fb023c0ba909e944b07040c440dd93a2289206bc0d7032603725e2c1a706b92efe3a3814b0a6a30325ddc427209d1b7636e92a69763071c8fa4ba78e8a3e6a5d2c0d1154f197c5534b3784ba123e048848e954b1a0c36248e78d3e1b1a442c8e911ce0082441c88511060082504ca09086a11048134a09a01610ec7fe49898bbe106a2c6cfc71f820f9c7de44c9a4fa06c215ac5890af6181a157c2af154a2bac1588b46855f0ad41578ab8821b445c0868183038a4c542b5872f0e6626242648a0882e70dc41b18b36821b4c5488b8553038a15ac397898914124a5c399844f223e1634086886302e6076c9948302821b4a5c27784f100b204340d880df030916360e2856b0e5e282494b898903aa16340d3917f00b213c22c6c1c5222e28242b5872f0e664a5c0ea818502e7037c053817b0f2a4602086c10d02e645fa264c17910c613bc5d2858d09912e9694b84ef03620414061459d8b3a165c2d0902e974717dc2fc8bb6971f17dc2fc8bc69717161c2bc85fe96a315cc1ec4a7594ea13d427e8b8894eb2dec27b8b80931302a457781c5262a445c2a9856b0e5e02a45048a7500123ca42bf849b131129d643184f09413071422791170aa625c24c7c84d19ea3baa4c6c75706861b1a4c3c2d90639260e39b835c90cf45fc0c247998f3232fc636828504da2ff460347f99df636c40b48de28ebf168c68b92848e4f03ec258848b8c9a122a35cc75f0c851a860aa81c50a920622316c1a1073d148e34e84ea89a726cc323441389a611943fc84130c5a057629185ad0aca158c0cf875902ba195c265868e8c5b1fe426984130a8a4922209c7f909a6104c314c4d12491104e2ae84130ab211948448b5109a6199c39281950e42159488b85630392282453a87590eba1d4c4c18ba517462e9c165833906e60e543148c948a471d4c2a3856282bb148c396856282b305740ac4495806e4c42209c62d092a1d843a9875d0eb2261c269855b10ce1a842098b8716862e2c39385450d711c9e26986670e4a0654390855b08ca445c4fd8a6906720dcc3148c950721104e31684950ea61d7439684d308ca1c9c2a291a30aca104c0cf8b270a46132c9934727892a1d4c3ac87268d43219c31684950ea61d743ac89870e62134c2ad8465177e2f0c5c484770be6263c0e4909f0aca14442a28cbb0d422ec2433c62d092a1d4c3ac89870e5e134c23293250d7118b624a872f09a61194433862d1319219e24a8753171e1ab4393c98709a61ae6433868e8c5b1fe426584d1264613ba314c4d30cce1c9c0ca87210c5218b435c4b8f892a15643ac875d171e2f124c9c1c90ac9262643184ee930f134c33e932a926b451c1c946a19776338c41c84a71859149636d858f0826149224ad137092a1a842a2898c8d431254996855b08ca1a8487689868d43156c996849516f6034c6794495892a44dc269919f01a6134c2ac8465098e1514961931f0a064c7224ad13709a615642328495098e151496190ed1326140c49a4495a65a134c2ac84650ad643b40d081a3034a26243508494a6670cf484d53318ab629a2997c15f0dc60d72996c49f2657134c8cfd2490ff120ee1b9919e8d730e5441d86b8a65315ec2c6868ea64f4c9c65c843319d1467e29d919f1f754c9e218843719812e3e2398b8e980b0ebc2d38c049777330425184b319c61444674486789a61a862d687f8892b21a44338bbb0d421cec839849509dd1a8636d874108be1a84209858ea64b15148de9323834215925ddc57f0b060f3c5dd53218e62116a0acc159004131fe25a8c7e977741cc22d8461082606b497b858e89a70ff426987f924460ffc5fa498d8ab615644c6875d177611cc5c2498d8ab2156c23290ed13194b0e227869d25854c7e4fe847512694c765c78475132526364c6847517094b8e3a992e2a26b488c07746df82be44d236dc6db0dbe163a98dc61708bd34c6063846099e711d44c34891800e2242642c4b51971150604381670fce20442a04c7f897a309a602c5df0b1d1e0664282e91919164601d8d3089a733cc3fc85a909a60ff4677453f84fa31fa269c5b10b2215cc1fe8c4707fe0f945fa8ccd24960ffc5fa855908ca46542698ce1098a123467384370de22e443a9856289a7127c326853f090e339c3ff87f709a61e044178c2b006203ec60247e388161f8c989453f886e14fa8fdc75723f54c663ac91faa62f004409453158a92445a864c2891939021e2ae8559010d132626490c8a627156498644878ab2156c32684868ff30fc41fe8cbc8a7f15642ad864d095614fc3fc84868a7f156437884ab0a7d4c460478020a61f023401050a98ab2156c256864d21522052986c6f10a7d42a68548486881b0224047845e881715742ac85d70815)) (q (ReplayFast.packedGroup 6 0xc7c18e87351789148634f898c890b0be40c6437d8e6a1c4a108c2bf1f81052610782108263052447d8881029223ec098801b001a4414056413190ca052447d813106fa15542b4437d832e153c46583ab075e0df2098c14911f6172c47881970a9e232c1d783b1026237a42848dec86fb303c47441318262065c2a788cb1bdd04c60a488fb0b9623c42ac81970a9e232c47a88c110ca02dc1be85290aaa154447488a511da11dc0db814b01b21e4c3b885211c5e200c4779097090a04c412688df0c5e23522b4c8e9014222922a7c01f002a006c00688850a9e052447d863326b623aa2a7d359032e0eac1d79349181d11163468718859344ec20387ef0fd211120a4c149114a0b242a9876a859323a40a488a50dca153c75c88f5171617cc164809d08ca0524452934b11e214c40cb88c1075e408420388eb0c6611f447a886511961d14427900726ad153e0a488a5269623c44748531038a1b941d683af0ad2454439888f51716116c2f9901911d6409422590208a4304ac9b141498dca4aec474819711820eb41d783b102920db446f86df0a4223ac31988f51b9a153c432452191e223a429e8197118211242039043100e1fc440b913a829323a40b0801b075600341d7852111ea052470b920b015905260cb88c10c6623ac05f88e90a7a058400d83ab001a0eb41d783b108ca120443280ad036e02844218e15080e23c436f854511be23b40a483b50f16384c3ba83ed01a918ce1d683af0c2e11ec22d4521832e23041d683af1b9a219429088eb0a9f11f45084521832e23042f9860f0e8a14f41d783b1222611a447886df11be2e9c42488470fe6209c22883eb0c65065e1d583ad075e0ec49a88e29032e38ac84c88eb114a23ec2a788f50e8a3fec7ed88df11d22e2c29e85f3222619e4478824d0a42441c2a28ced11da23bc1da83c71fe53f6e7fd8e2b032e426447d854f11ea4d4447588a5003e005400d800d075e0ec436f8fdb11e13fee0cb8e2b213223ec1ba88a49fb7444c4424e2ba13238a4440c7530392159c2a8876b91da13fc44045cb8a8e1daa2a7c54f1c51065e71481970a9f186497f41979c5242649a888eb0af2161c47a819711d2180c2fb83af0a9e23c4474840708d240747b38fdb07560ebc7fd83ad20260a0471580e707c6367a0cbd09911ea15e42c388fb0c0242649a888eb0bea0eac1d683af0762172c1b588df0dbe23c44748407032e404c1f08ffa8b9738a484c935111d6006c2c383af07623f6c9a98263220e1cdc2e59354a6a74d4484c88eb003e005400d800d075e0ec436f935311e14d569aa88f085930eac1d7884311d1064616480b90c1a064218bc31704114d8e1d683b109d94d861d583b1024a136a714d0991c514d7e1d583b10d0e1362290c3af0762148428f81a90e6e41429aec72d07391dae1d783b10ed54aee2bc85870c0d4ae63aa92b9217538a6432935111d623a495d88a5269623c42039359014638561d583ad075e387c70a83e11c514aee4748865002a006c1d5800d075a058405080ad110201e403592baa6b72194474801b075600341d785550a8e154445280ad11e223b40508407076a38520a4c0a102914d6600d800d015d401e1d583ad20320f8c803534b8a924d2a9abc82b0eee035a9aac01f002a006c0069353880e22129a8c623075a0ebc0688462a69f069c0d08188a69b1a7494b534b82aa14829a4c8650556230238dc0d10e354d1e2148900a68b053c08e8188a687450c9278186a68311ec322433786760cdc4fa533d8ffa46b4630421b843601fc0628059267e4cf497c533fa35a3664152533da5222bba965c7410a364b2a99dc70d0e121d0299cc5a716754cde34286c4a59b114c2db421b843601fa965c65f09353ae63ae90ea9b8f170c354924a843701649488aef23ae01641eb857d04c215fc2b9821b00fa00ec965929119ea0eb46e392cd212218042f24dc789021d74269402d805a371c0178eb8805b00b401a8e149e47170c34e924a84374ce499b80eb23ea2a32107c20f1e46086a99cc481266f4cdc5d88a8ca66f1d5c32393358c2e4342996c1c9089d4cae2ed85dd0e814b369668a8ca64f195c1814ea59d4a0e72966c6eb025e44da901c619259945f614c917d19ed0b164cb82c516d525b6163896c9677389c2c785e120a103c68bf81c1036203c4053904495071a7c9014a538bb61784883486f90de2a0c529837316752a0e1b28a82a22f060c88b4419a35a1064993425b84b6187488353278c920a82992c759223919fe32b849a8ceb19d433f858ea647068c828531d839203c24c5c98b263a2b2298fd1ad0c914c761628b5a9f570b241658aa89f473e8c2528faa9ccf399c25a8e62a61f098412e85e906b9429e28b835c9c5b076402c83ad006e4c3a504ca091c6628247168a090866386a158d0a715da0ac45ad53118eae134a961c2a520b2253495851a38bc2468a752c1a3054939de8a480ae8437083c73b821b1d494a9e322812f259a181a107c227041d4a1e8a480b28cb3169c32c49eda13227b293ec72f0e76191a357c4a70d5d468e67b825f01220a928cfc5df160d451e3ac869d0d8d44de06282a4a24301e401d8242a213031c30b847f08bd425634e84ee832f11a40cb504f8bc24132817c75924e5213e23b91b48c6b1be484a86348edf42bc427876e907b) (ReplayFast.packedGroup 6 0x235c203832b1f2500b62a8801500060ec41d5839f09be0bcc84d850d0262154c2bc8587075a0ebc2858c21005a23dc3038dfa8a1b247c44c934d0a0624a21cfc5510006199c34382ef05ea0e7c494850311310e7e84d8131002a15142a9852907560eb41d783b10e8e142c610929709da23dc39a81a706ba00b46fd85ef073e1e4c401450b8b1615e42c38581111622b4286891c87b700542c585790b0e16041ed934d0f76244a1edc7e909fa1e3c48e43a18e8e036a1cfc6f90d9e1b34471430b87fa3fc2166c3c708a1000e00a8002832f13d4480412b87560eb41d783b10fdd03f64858553115102f645785530ddd00561d683af017618cc90587b70aa6151400a84f910ea223c443885b078e101c0508e1e817713dc05d87590f6e154c2a885451716005427c889310ea226444785f307b6101c443935124e621e46e6885a802b007c00a801b001a13e444140bb89f22252001c39f000600b600f801500360034441934d0a06241a001c0bb073e4d342c5857907560ec4001802d171602f443a88931132154c2f988890d1e350a05ed34d017a140c3e440bd9716162c2bc83ab0762127c280868f1252213c492402da20a154443a84ff1155000e1cf80bb269a0c2c166874909fe142c1cf830b059a02ec3a484ff252e1cbc1d683b109da06842b5812b108e4d3429480bd01fa06d4232837b07420eac1d78407005a000c40387f122da140c49488cf124a444c1b981968e930eb494b873b075e0ec427681ad08c6069c39a8527108e0dec348934d0a522254447888711261d24306880506ba21f205dc3ad073e4a5c39d83af076213b40d68463034e1cd4293884706f60684095872f269a30841858529100615ac90584650f1e1db4447888710b606dc05d476d873e0eb41d884ed03421e3c94b872f0ad61194905830b1006211c1bd812b269a308429481b5017a02ec07e450b8aa2140c48b40fd875a0ec427681a7075e4a5c39a8527269a140c49040bb87560ebc203802d017502f61d692970e760ebc1d884ed035a118c9a68503121d02ee0a585590742000c403880b0fe21f543b6916d0172217c4388861102d000e0a581d31012142c39180fd24522fb43ff80bb017a000a401d34d0f1e1f2428188750aa622223e4c9170aa622c23c7c4ff269a200a1cfc84b073e24742c585790b0e1604281888a8a1b0dcc0dc874b0a520ce484585450fa61f3448189190f1a1f24418814b02e2410c21791b6873f154c456830b0a524264098839f0aa2247a1cfc2cd06e60eac1d8868709be0bf408883270f1e462c845430b86160e7c28688ad10cb154c425484f8be6350a425c9130b1615e42c385810f7713fc445450d873e14343dbc4f909ea2222377c4f512290f6e1d683af07620f6a286c55309f221d21edd01f09ca404a1cfc39f09ee0e7c18583db123e154493f43db87560eb41d786e512061434435920b12362e2c2f985cd20160f6c836450d86ea240c05083ab075a38141ef8e02873f0c2c1d7839f123a1d6428689130aa21514481891f12321bbc3c5890d080e444c703891b0142482c435478ba6a249cc31988c710d6373448d46ef86e61e2a286c50d06de1e2a286c3ab0762212c4278fc31f0e396425282f11f950e7e1cf850d0dde0dbc09846efa1360d1c894450d873e154428681970262426c3b081cb0dde0d1c48388cf22ce42344928dcd10e11bbe1a389288a1b13e4377439f873e1edc3dd842910ca241c34385450aa20eac1d884df022214343c5d2cf02611436482814b12121b340b0852903721d1c3c582850a1921963dd884f268e0e7a427c3b11096128c25c8f891cb60bc47f0484b87560ec425384bb1f851fbe7fb84e51fd91eee1d583ad07623f0c2728fbc8f6f0eb41d88e0509ca382a377c37311310e7e1d683af07623f342728fd686170eb41d783b118424a5c276934d0d221cbc39a873b0256069c0d081ad0a4e118c1cf884706161eec3db87cb0dde2254490890f109622c40da814b1876233c0cb908b0fde24a2425d34d112a154c7d946efa52e1a441d683b118424d3439784ed03420e7c095884706161eec3e481ad075e1cec23181a70e6a149c294858b0af21fbc425884f10ca1a3c2ab85031112223c44c888721e619a420386ef10f921962a9850310e9213e432884f0aa6229a432c01f002a006c0068882909f1404480484ba52e1cbc1d683b109da06843488c21269a0e7c095884706161edc3e587bb034e0ebc39a8527035a1cec42583ad075e118c00f801500360034441890511fa06d40a588171876230a3f7c5510fdd212e94b872f075a0ec427681a10ad611943488c21269a0e7c095884706161edc3e587bb0fe61f240d683af0e76118c0d387350a4e14a4425888f11322124443484b875a0ebc23183b10a4e06d440b884b109e422c84c8130909f244489d89229097234c46288c91093101c8214847875a0ec49a68c2110f6140c46c439f864e0e7a40bc19706de0e423f7d34d0fde13fc401c4fd11291fbe9a687e9922e140c444478f875e0ec43c7816f11c21b7c48c416f8372052c0b746fd8d9a1d1c37e479390961f54845478b8a520eac1d88557114e241448484df0372052c8ac811124a91dae01a85a5084a305460146798d3e0c7a317c15306b1172e01a84ad0ebd0e7e1cf88f68ad3016c883454f85ae))) (q (q (ReplayFast.packedGroup 6 0x12fc21e86f10ed22052435c4431ea90b363e987f3059921a614e864690cf0f7c710486580c2365a430c5351f15217e160863890bb02642f5826090b71a7c973415f8c1a0b040af40cf819e008242cc0a91a75214e776908a909f00fc09cc08b02711b7e71286de90971d142f991b690931cec39886c0908f15142b381a12379205e0dd806b210231222dfc5bf2511000e00193109017000c59d40f1800603c2404c003267119d60018674900f000c8d7449580061252292c0030a491b6e00186da82b3000c0ac48058006219a269c00309a5088e00182229007000c8c047f9800645fa3f8c00325c91a6600186988fdf000c97447e9800644e23e4c00312e51f160018c348f77000c64847b7800645523d4c00316091e5e00191828f27000c83940c38006030a3c7c00323e11e2e001907a8edb000c713476b8006466a3a4c00321b51c7600189b28e07000c429470180063ffa36ac0030da91be600190448c13000c30446ef80064102010c0030041163e001858e8da303e432787968c5f2f24622821f186518b60d5874087630b2c1d8458b86e2162a2d2c5311091166623e8bfc8a971b5c2a54589837e3b6a26bc0b9223108ae2cc822a875306fc97041338266261a1b0c41318e50d0e2098cb6856b104c5f542a98826335a137c41319b1094e001829100324362128c387133907d60da8fba839b3bdc74b415f8bee18e2034cdd504de36f200ec477014617dc84740138d3a39ca005c013220a002a009c1cd03b6076400589d7003a228400c81d50af6162400980691146461471d86031de2093c0af406983b6076400589d70c59004e0ed81d90016275c00e80130c5a228a009c01d10ba076c0ec800b13ae228400c81d721364ccc1a28013113e21cc034889a803b002c71d909903b607644eb801d11ba18b412941f18ea64572034c1ef00d207c41a78d3683e300640eb81d903de01a469941cd9c76094a0afc1d503b2377c745401d86d2094a005c019003a093c00581d9056a057c78b401d803a426400c81d503b2237415482b52061057e0ec81d5001600641278e8104fe17bc818401d803a076c0ec835902a638ea00ec2530017002c84c81db03b20dc41ba83610c5e228a005d09903b6076447c800b06c60dbc472862f1165002e00c909911f20aa40ec800b117200740f788db0da245d4472401d8032426447c82a903e1002e00583490ddd002e0ed81d900320d0c12788e506b2054c128801d03aa002c17d82fd02be1a1c094415f83aa076c17e82fb11ca057c90e86d111b6426447c8019039a075c4939329065a135c7c28ea31dc23e547c781f50b4a0ea21a1d09911f2076c0eb81d91dae3bf4780830911b60d0c4938339112d1bbe44b8503124d0d0e0ed81d7068619e2371c41319451b460ed81d703b20d6c1ac873524f11b3e3f984508d871d1c9764697837a0cd41ed43b1837e1d341d846898b9a321a316c36306de22821b0c8f906d62372153c375177d077e39690ea803706fc00d401980321a5c90c81d7235a076442b829f03461cc48fc401983be07540ec8253003240c41b08267054d0d860ea81d905a34b54759425383aa07641298255059f37041358e8084ab099c13e8dd684a707540ec91c6803315ec2c480190c05077e0ef88bf06c60dc445e86c311a10066129889d056a1a2400c425382c238ea0f0c6d70e29077e0ef92451169077e43b81e111761b441b088bd10b20cbc0ef83470d9d07c60eb8edc83bf076c0ea81d703b23a8c7c28f0103be3b820f0c33d03b6075c18f831d0e5e18b20efc25504a60b4416781e103be07c2368c361117a0dac1b488d120d22272367c8770a0623321b0c1db03b20d640cf935d06b5057e0af83608d87076c0ec89d68ca3072491846338e96036a2c5c74705720e3a1aac7030e3a1c020a6c14d0da20d5414787a90f89161e1ae83590bd234222c0c345216515e604791308a1b18fc32086548a17068c0d48555031101ee01e807a89b31fe486a44a18c2e04521b0c1db03b21b8c1b044899bd23d2c2208f66880f262c7d5896d12a10f6e3a68c8a8763194497043af80d6036a119c2331ae90eb63ab86c0875739f461b439f891244fc41b41978e6e1c520a5c3fb1e3d04c67bd8bbb1ec504ae39a871481fb052c299836f181902f602d913681774c1c2b3402d825e190a006c1ed2171000e1d683b10006003494b801f89da1cbc753401b8c1a32fa006c0030b1615e42c385810036222c00691fd26c224742808912801b000c00d90630262161c2c085790b16222c1d583af076222b4006849f09b2136c9af891d0d1a0be417b82f10672247c1b98f8f1f263e147cb8ea30ed63e52006c01b115a161c2c085790b16222c001801f075600341d889130252044c6d78e630942398200dc00300364d7c3db401b89f213dc44a4003800602ec905801b017a00b200dc01b001a154c056402d805a065c1cf40bd805a0e7c27a80bb24161d743198003013a006c00680ad02c206042a9934b223a459c05e80fd10d21194098840701720f1c0df812b089a0fe44ad40bb805a02ec1cf402d805a0584401439f90ca00b69528002802b3e8c25c84a31f6d000e1ed80150a8a15442a980030b1615e42c383ab0b020ebc1d8839f09be0bcc84d81310a1a00b49a687590d86222c456890312321e2c34f8373121a) (ReplayFast.packedGroup 6 0x383c4658fc907c20fec7e98d8500c624ba03dc13d036100960128cc300f5070e7ea86b31f2103c62d385e30c0d01ee12a827b004a023403d8dd3132101ee12a8025011a23240e1827b00f6432c47888d080f7070c46486190c8e480c12a8025209e178413d83850532181c2d4910f011a002c01b8057185e02cc072880301e240dc46091ce804b09ec13e80251192070c82c81a9235a09542f092ef0c32383403d864122d6089c2018d00844f002c11385fd0e92488c43d88fa844f23f43038e0321ce49d203dc27b04fa38340e188c904aa178490188571c1100960e182550bc209f413d88c91c1a009403d92fd1c0a089c2fe83ef07c234049118e02844f23f447b407b8386009413d827d114e3832012c27b04fa383411388c90386186412a85e1070a002c46a86e50ea217f490185e31c2201ec0fe87490daa197c38a8e0b004a172c7014025a4460de4012875f1b6501ee0e185fd0ea2232430c827d04f60e14005807b1a020fbc70287fd0b8e22348b887488bc717f43a8850d0e0a178a46ac27b04fa383413d827d04aa178446a88fd8b52181a03dc27d04f6015c10d807b11f7381447bc3e11c05215e30385a907e6380a0e1c2550bc223240e180c511c2215c66181c304f623dc47cc0e713211d7e258875e91ef215c66182551192070c13d88f70c0a443c046904f070a002c07287a90dde45f408390ba91ef330c786910e91cf0fec70148e1a31a0a920e1c25504f6232442b8cc3038646b424188d191a2443a0e1c85704aa413c46481c30dd607ec497824b0c0a02c436c8555253e1d4c175871490af09542f0827d04f6215c13d827d11c121fe1cb930503464b0a42bc8811c050956133827b119242fc12a887f10ae4be4788922519860f84787487f9192239c13d826704aa330c78788c9217e120c43f83f3244923d6529860291e3010c05748e794a6463488348dd9dfe0b041568aea9197010c61748c99196232492388e711ba09a41418e8b1a1215d482d8ece91bb232c46492471d6609b47408d090aea239c19888dc91cf232c464924711ce09a41418e8b1a1215f4956885d1da22344073909d1d923ca41f38ec291db1e5403c48e7919623249238eb304da3a04684857d255a217475888e701ce42747578f2911d30f9c75548e7919623249238eb304da234474048db84163c6c0a991d4919f09a41418e8a9193233c46588db238a330c47688c9119e232c46d91c519860cc447648cf91b6471447380e710fe232c66188ed119e09a41f98e88919f236c8e288e701ce21fc4658cc3119e23b2001c5730afa15fc00192a691b7232c47488cb11b60a0416791c3000e4154477c3f71b85236e46582cf2386001c46d42cf859e09a41408dba91cf232c47388ef238a330c47688f10662232613488c891e32a446e948ef919623a447788f104d20a046dd8cf923860fec00390551b8523c64658dc11a4609ac1fd8e811d52301c8e148ef919623c4134828111de36ea478c8cb1b8209ac74088ef9522470a473c8cb11ce4714661887f11da0fcc75882691d1123b675482691d05239e46588e711d123ae75784011a4523a675882811b95239e46588e705020ff46e448e79196235e1fe8eae919b0d1c09748cb91ae233413f826704f6232c78b8fe71a1202342ba905b11cb3f241fd8dd31b09232e133827b238a232a46bc27b04fa09fc70788d704a9238e70188e187ee3832466d09911c209fc13d88e3119a21748e292ad1a123f7c7f3909d0afa10041f38d851e523f4a466c8e104fe099c13d88cd1e2d238e470826704f63ad432291c51199238613d827d1c1a0ff470448a79c120fcc4538e02838702c40e1916491bf0cfc93048dda0b63aa246dd05507ee3aa246cd05b1f91235e8e180071c1a415446ac3f71c05234e1fc8ea891a300dc61742e19a1202342be82e104b9233e1f98eb0919b21fc66183f11e1d232e78a826704aa09fc78b8cc307ee3c3a464c3f91a39231e43a88488a431d5c855852105a91fc63ab86d90bfa1a643a086150fe1231657882ad16d1178e861858e85c7002c39b894d0e3a0b8c2f142e180160084105815705c2161a37bc6f10dee3d1a461c3eb1bcd2306083813c81bb27444ef80dc917f2d541958b1e9177479445d48bd8b4641c245dcdbf1e6d073675b81cc916722cc45d8e2304e23c8245dc2730516376a45cc237072922d6888849c9167371476182791d09056e0ad88b182ae0082457c5650ac6068490844cb89964922456c32b06722c6a211cde51e9a108c7a548ab96ca43441fa48a983ce181a453c645198616a489a48a58eae438a451c75911cd228612b815b22ae414244bc5a9101508960ee8897044a089c6d5489f8ea644f244ec4e70a261454404c74110ca4b4a33ec67d1011226e343889986921b1244bcea11f0208b46b2489581d21e2a449c73b0b8642741eb4229864e08a4792928c911f21941eb488b8dba163a444c4d12441221e2e685cf14712216832803318a5220e2c285770c0522062d4860290fb001466d487b87021d4c36c85be8c230ef41dd800520dd0a5605c861105660a5243cc623070a2e92325c54725ad18be325862e8fc327944cf8367134104ce3f081f9207607940f381330eda201a43bc03721d121d634286770b1d21ce08a92990e3921c667a884c902b448403f47698b42)) (q (ReplayFast.packedGroup 6 0x437c1f586b71bf11d56005802503ce099c0f28903119d0e5e1cb87552645240e00580250472172c11d88a7220e42fc97c8ca51cf1229e01281e70be121fe22f92f907d1107695e8dfe84470794005841d229221fc11180ae90ff45240fe81fb0f921edc8838cdc87330e5c1cc81a322c50d1e43f82e7068e04bc15282a11d4a06a445391a29203002c06282a5129a1db405a8007007645043de86dc91f709b478a48f7823a030a47ac00b11160a9482c85ca91e334242f488e886630e2419889d08f1f4cac99d86068e031c040a0878e91df1aac99d48eb8f7a34ea474c7b723de0972156cf1504da3f9a155c2ad11d20aac5848375148523a64a38375132d23966c2826d1a892386787826d1f9123666c282851a01112e225873525cd215e36c844a857f215c15f82c3168d235e046858704b923564eb81011151234e04580aa91a342ec30348cf854a201c0d482a10eaa468c16e90ba8b9718842e548c99a8a09ac68048c586b20b0616882c121ed229e396835c912b2c5c19989f49117002c0d481a30fde06123aac5ab24110e7686b8005000e0b9c1a3833d025e08245f2875525720e7467b9322900718640f68bc9001617ec901875101e20bfc8b4858f0b8a080c3648cf2862f171418b47c580161d443e2864285c7470c2f0825f001e025430382e30bf6470c12f800f012a1b2494085c50415089e45082270f6d1f263db8cf7044f055c113478f9a9635342128d468e0338fc72184251c811b7e0f68bc922d20c64995858e855b0b0c156893f06ea258a09cc1ed1792082c78d801102720b9417f413b8d5204ec38b878e8cab030c07642d185a20ab432a42d185a2297a32acae706d228f2198c8c5055a0cc2315cf091e061094782450b83da2f240d886f91e35112e341874f0e2510764a6826686f316ac47a433186662b82168c37506d22dac85b8b3084cf04bc94c876c844f0964083c00b03ce222a012c02504ce041c168808d044e0de414183311ba6348a198c02504ce041c168833106f20a0c46588d286f3099c113810705a202340128ee7004a099c08382d10662232c49e4331844e099c01288c9018a039c19882a5129a416c1bc828311a6348a1bcc267044e23240628331054a253482d80e7020e0094767433184ce089c46480c5020e0b440468025070a10740738d2301d2002c758833107de3aa4755804306f1107613382271192031408382d1011a00941c2800b0506039c69780e91da23b3c1f780431d860de605987fd00c6200a15cc385018a07ec3c581f90536023400580b30ff2200c0d881890ffa230423190a72169089e133810705a202341bc8037015e232428591ad06f2107401280c5054a434411388e91d61089e01281070a16232406282a5129a432c310826705a202349418379044e18ac8d687370572434420e82830caa3b0c2258ec48a17099c1bc8057125e099c1bc80e506f2015c08382d111920a641338037083a0234012838500161b7c1418eb107e60f9c754850b1d551b7e02b8037070a3b441f983e71d7e3b0c285d33d25f21c048d39052883b041c0128eaf05063b221bcc107004a0de414188eb1d610de66978ec908023b42083c267004a23246618107235a34ac1118ebb06f2107405780b120b2001401f850b1a4e33941eb4223a1962252083c2671192041c111803701ce374c61780892292431c4b5451d8352068c0c4422384ce088c0838cc3004a349c23d92f88447099c08388c912d64524111841d8c0a120c05780b1038a155485f80d1007e4d3c8e7904e8447099c0838cc3004a349c23e92f8820f099c4648379020e18648a48dd12206039436f410786f2099c464896b229237448a4803704460e140729107209e45f40ab8107217618121bcc2671986009454f42bb830205ec0d842b98bd610741bc851d114d09fe13f82b905761f22453c5eb216a0de494a835c85a3009446782d090f721ec1b8836f14f522560628a5311c10956074825490f72d7c1ba8a5c90af25ec16089688f9325041ba89748dbf18648a4803704460e14827917d02ae041c8e5835c8cab2b0c15c909916a5172e39d8731129a04bc2ed92b10cea1b021bcc08d0bd642d436f841c859f016497c933e84ff49041b78371147509f632a91690605099e1338281004a372c13e840319f109f601282670502372c92392c511dd09ee01c830484cf232413391ad004a491c16785e1070a3ac413d827d1a460cc41f78ea91d5616a468d88fd054a468c36c86030dd219042df427d804a491c9628ea9004a0fdc758427b804a235c7584267804a491c758827b1d560fbc1f082671a4509ee0128eb104f60b3c464829b0532491c2f083850016171c3fe827d06623aa42d488fd112e1b54301864122e109f6012924707ee099a13dc02511ad099e9628ea8844f1cdc005803701ca01cc3d487c906b9009613f827b004a09f470788c91fce089c13380c5054a25341bc88d884cf09ec012827f1fce099c78b827d1c1e02342e588cb11c9172e7f383fd1fbd089e13d802504fe3f9c1338f1704fa383c04688c9070a0a6414d82270b96039c3afc4031b09172e1bc8fc90086002c7ef83e708023f4c6c280630b8e492c97c80e50e02469c22f437987e60fec7ef80e71b0903de07b8db484ab00fc44a81392069089e13f827b04ce009478b8fe704fa) (ReplayFast.packedGroup 6 0x7a614182810ea9079e88387bd217633da0e1d305072d04ee09d82ad11c20b841f980e71e2504ee13482831e4e3c741f983fb1e26039c6a8413984d20a0c91f40ab86ea27d2045c05b2561000e0018025011602ac65288e3050a3f9c1fb8fc88157000c141808b050238cc0128ca507ee3872001c08b000602ac09c802503ca41541fb813a8157022c13480030502377401281e520aa0fdc6ec40038156088c8e1800315210246572832b13a5000e0558025047608fc11185e104be153c8e18095020e024400b800f245e079c2f886150386009411191c3012a178412f810703ce17c40058002838703ac0d88607027a1a9436440ab8116009413680ab004a079436040ab8116088c01281e504d20a040e191c3012a02aa0e1ccfb1bba0fec82a8dd88157070c11181e91d6a00940f3800b0bc2097c36e871d0155070e0458025038609b63e4802505060a0415c41c3804a079482a81c3132109ae464813907f604ea0e1c08b004a079482a82690502070c113ccfb1bb20fec6ee41c381161ef41118025114e40cc055413b9c0609ac78741399c1a09ac78a40ab83ce0b8c8d185e10492181c17390ba8117088c01281e503ce002c09c813b05a20afc82d80ab033e069c0d488d301161fe48e7805904ba089a055c13b05a2088c01281e5057e0c6c75a826d03ce416c09c80ab0f2a070c04688f084db1ccc39f864283870ab41fb88e0815700940f3813b05a2079415f905b02722a4449780ab00b206040e18227855a238411383e104da3f4a0e1c2bf05a224bc02c8223004a079418d87bf1522079c09d8eb520b61f1411f823b02724ab412e88d7242e153c17782bd0642070c7c786b31f950c867cc8fe71fc63fa419c86f11129070e1f081c28637160492c42d1827604e41118025057e039c1688f13055a0fcc65288e085c3239447091ab07f623ea15fc139004a079c50e413b804a079409d82bf05b32a4405742bf998604e44c8413b998604e447c8cc3027200940f3800b02760b6415f887300064a9c79485df22110afe09c8cc305b204ec0398025047e079c8cf82bf025e330c16c909d24d63ca216cc58d258e3f741f08fce844f3c5478783e11e2104ee661910f0273009409d81e5015e2a4409d822303d204e41248349057a140c3df41e9868a089a09dc139050609a4111802503ca079c09d81e901ce416c12482e7247e023412e88d702a602ca0f4c13b050609a4111802503d20b447938f1307e6329478e42d180e6002c0468d0904ba17a43d488e883d304ec09c828304d2088c012824906420b9c46b8d511e4e1004789413ba3d604e4111802503ca079c8e2813b01ce092417982e711aa12040f442c199260462155c609220107a66618269238a039c301860511ba07a42ef82ab058205ec38042c18aaa2892155c0b301160b0209dc02503ce002c09d8873025e4b6a09dc223238a330c8f58269004a079409d823f05560e2458386050bba0d7c88f80b301160b4215fc89325ce2f94958909d1e510aae7818f0b07e63c1a09dc223238a330c8f5813904d20094124814b06420b9c46281c1160e03cc2be80c70dd104e61418223004a07940f38239047604e409d82271d6a191482d8d9b24c2409c3fe80631c8a1aa43dd82e10c861cb42f6413b8272009411d82390506088c0f281e7001604ec0f68bc920b603a415f8d9a8277009411d8223027632941f4413b8472079c93087fd25f2018c82486a90f76186c20682d90f6d04e60f68bc9004a08ec11c8269044607940f3800b1986471409c8995044e3ad40a592610ffa171c97c80630276412430b81a30dbe190443f42278b02434c0c782aa8273088c8e28cc3004a08ec13481e7001604e4113847f25f2052e78c831b0296352218dc3e107c6353a133c6070da6163a113c873000604bc95385df04cd04e6012823923ee330c11d822303ca25ac583857d0bbe099c07080e9044e04e215fd2610ffa018c09d4139804a07948e28b070bba0d7c2ef857d0c0a220c46e8cc303da2f2411c82690ea64cac15f81ff23aa04e42aa868303d20cc431542bf83da2f243db820b06361c5a133c87f07d24274374422783da2f240058017002230643fc93450a16171499d8ce4844700940f3800b04ce088c4688025194a009411388cf0016079c133913707320a941508091235a088c24182bf0832385a468c75d0c850e661a28398919f002c0f38267226e079466e88068f9332944474227804a32941118227004a08ec3e4888f91b246ac14288e71c191f260128ca5004a088c1138283050208ec3aacd0d05bb38cc1fd8e1c857338cc68683fb194a3872113c02503ce08ec50e80250476088c1348283044e3c9c85f8d5125f249ea113c025194a0094141800b03ce099c8a4822303ca4a1c05781fb00161fe40fe802504760e140e082b9111e366a111c223001600940f38267054a0a840d491a303ca201c16e85e111a1088e3aa80250446079411d81fd044e431c85f86e905321b0682a8990853309a41409256844f00943aa81fd0472002c0f385e10532329411342998eae21d434c86c0844f002c01281e703fa0a6440581fb0f92089c3aa823903f208ec1118267070a264404a80170bc2002c95386410a1a33cc17f88cf0c0e1b5438a917102fe1322467c641050217840c7800b219e181c36a91710ffa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1814467c1c907061d4c918805b21de29d4354933a919b29b45ca8373168d225e2c28ce289bf29d427084df0a8a1272142c00b050911a6005889682bf11a40af4133867e04ca0a6c0030299202e005880a900b002c40248c9800624c2155d15b0555212e298884a81fb000c07e4807a432201a31dc74d0c75231e261929a8f771aa43dd48a1800641aa381c00b0e050a3e001828e81930324450464b8ea6192a422c5fd0bf6002c2c7483b83da211231ac7450c690b0e3a3883a803b0b0c00e48c5858646a23d5c2cb0f550e7e159839e8c77173c31d46d1a41601fa211c34f0da10e661cc84231ec210a46f548a79d223d541458de4853712cc14d41c7838e399a14dc4b90535153626f84e10a9a12723cdc79b114d10d621a8df321f237aa21ac4351e9a11047b74435887610d47aa48ad95962aa419c89bc8fd34abc3f448ab994a092a3e2c7c51379229e4f4832913b1225619a832913b9223e00580c2844334e4110488d911a2a741b983651545223651d8a2b1459222e30484ee910b221468384271a19221622084291b3d0a163ab82850c851d262fe87510e921b548b8487f8e3a1d02353c6a71dd5106607580e30361105e3a881ed1792075c20c427f84fe1d0204bc097082d21d605380a9004121ce34091fa90e304740918020871f1d2c1c746139b060fac6bc42858c26185414248678c26185446348459792430a411c8711f8d2076005818b031a00e43fc4803834e026c37c44c98ff213223f8c36306de293a3e4c6bb265621d23e2caa906562a5203dc79500f50f966618f58845308a48f9430b9fde40f41f2830a89e713cc97b858e8d4b1a942e447bf87020b923d4cabb137213ec55b46758c2e22aa038c00b0cea1c4a014c02900e1163607f810909bd09ce139828b1bb915c62b9857f0d1d153e0a0857086d7153c2c68a4d06d6298a3b7ccff1a420a2c6ba47559e563a341448f368e03372c13c8e888dbb09740128b3685730ae413046d38d0e4922360c00317fe31f41458c308d733f1c353d2f9109919860018ef31e6e09dc795465fa1423d62315cde11e6e0a34795461b8ede000c40e90ae8c03000c90a45ed800640c2116ce8f1e8608b46ab45cb81ce0fca2c6c36306e2295a2c0c7e1135d05ce0b98b2b06d62d2a2aacca507e9153e1b7837506d22cd220cc2010831107e2d8905a80d3000c20f8069050e09d473f4069800601a2290c3fd1d39142e33082fc873b48bc1ce4481800641d223fc0eb01ce002c3cb91da883f000c8e3441d80063cac6f082871d1910662fd85fd0daa0a821f9c003107a3a3c6f1828b1e8904f634e813c878315cc82d8f58873b000c62a91c917fd0e662118435083e37a21cbc0c324790e26652834686f3330c1a3c0031eb10cf61fe8f528663167c95141e9a4d207a454c89e883d307a493243218286051468a431b80d6255a131c4c31109025604a82628537071c73742418536090218bc6990d7d0b8e3d7873d0a410b8634d820a85a31c5c0594025801e009215fc65f10450af643283d8857315d482342ada1863c6a150c18f0e810a660358954850b21d414e42838d3e0d0497342819a060fdc6854209a186082213fd1710d4a163a136c26d1c260fac70d426d87ee219a135c89516d909a628189ec84bf010461742278cbe088e084882283d322b41998b0c838f12ec25e84b72011070e2df83d6831f1a9c351858e82af1a1c1e0414b87ee45ba09dc04323d904e62ba904c816b1aec35e87408117100c1f58d0480ef468c15040458bc2163a012c0170279000e03b804500060094322808b0902252a045c6b9119a063a012c077008a009400190a1108a022c01d80b50aea475c130813b2071022e03b8045004a000c850813905c2022c447413980ee01140128003214204e40f4808b9a1215d4842407780160094001814b00ee022c0ab414b804a000c0a5808b004a000c0abd0a11321022e01280030016022c0ab8077807602d44a68807054a004403b4157811646b41418045004a000c85081e91b3642142b9894d0dd20a92045c003004a052c0ab80450c32009400190a103d2022c0208e7682af426401280030dd6022c0a5c03b19d5022e0628283070a011401280032142002c0f48d9b0082421409d8063108215d4046904d0df200840ab81c903610116012800321ae001c10390e5214201148e1826b04d20a0411340458116009400190d7000e00140228347031e459c173833d034608248638cf725723392022c0250006081c85089910386022c30c8385004a000c10390e52142002c140841d008a23d415089012346178413f854f0fe220a2022c1c30116009400190d7008a00242d590e51006052c2d58a530c0d070e0128003040e42844c880250006022c17382230c3243940e182a120b2468c0d4888b217609fa0e1c0250006022c173822321ae001487283170386052e13f814b1116178486341c3811618641c280250006435c003820721ca16ac3a886c90e8233dc4468298829700942d586068117009400190d7000e081c87290a10116470c4228a8d11e61ef40e3909106fe03b48438be50dd22644134814a81170094001800b0116172c0e183790dd5022e012800321ae001c2d5820721ca0b9c04586eb073a0d1a045ca530116079c30042238c32435c003820721ca16ac52981e70c0d) (ReplayFast.packedGroup 6 0x151c4c449278ea64b5a492c75321dd10e621c92609247248c1fc92f4924735641f68f48887342fc21c40cda4e2033406883d4887310e497c85731fb1248626392368b1b06942b3411f82fa047a129c253053d132609184c88a9b16342a6491f9e9e3d5c2558f5091bf46b489b84828f931f2438688fa8e07237c67a4439a17e4be43818fb5053d10c621890ff1ed510c621c8de5086237aa48ec25320a1246e27c8b8882ff05fc48d83f70806363248dc17f1ffa0fe46d049198a0613dc4d4429b86ca140c14d40cf86e62f1a065c0cb019d0f3e3c983ce832f1cc40cb4917821633ca095c72f0255245687784828d4b39ec63143cf879e1a92489c79907f20fdc5f947b7a0be1eda488c8fb09dd05fe1ff83f107fa36420bcc17f02f206c204dc09b0c111be636a8714864b1be4192490f96e62e342388978921b478456e490b921614ec29c8abc921728ec29b8a2e9203240442a49058e5e2412484c4730c6d241e0029316920b1cd439d827e9207028406b4901a1e218da47dc7350e761cf413f48f992ca4c9c24d46db8852110481145278db6149a47ac2470181230612490e48fe31fc48938a588eab17e433840ab81561d544d040ab86de02aa140c28107f2100c70d424f9606093c59c48ad9e5a378421f8f32900713fc27e8a008fc32c8c1958b5c86670ccc19c8b108f6f115c0d8475586e226ba330cf471e8a1bc47a0450b8a16107232fcde11de609d479545818492030218fc09f04a3094452289a10666298218ec31f063a063c0d685df100509ae1ba836f04d510962128581087e11047dc45819c0210f46fe44e985fe042c3db435791820d5a08fc11f02ee2194010445193ee11444e644259f523e942218df685670acc495433b915a2a244f6833b16b9107617e8ccb06090ace4db82b313610d963f0858113ea0d944f3429b94aa0a6a1f2c83905450c8692885668183030419083470b521b1434383ba86cf16a491c43238646029405189448647299c04f897684473cd42018d54829b10947b3413b89d2088a076c18301610306001814d039204ec07680c501820c848e1865f00d10c8609d80030cbe0fca09dc00307ca000c7ac90a10276450c9098125060904ee0018f59214204ec2f6421ba5f20c8a0a6c003083a053410d841922463d6210dc41d029a464c84d800311e9053620e9105029a4394302875d20f243ac0c1821a829b1074001909b0cc220a4949865f013a441484d8003045217b41268c2f007e1a8417d832105ae271c4e089b706ce26d42fc814c8cc31d5412f8660883b000c84d80b1083a197c0018229040a1adc55889c5147205141b78d56883b000c32f841c91eb0fcc30d90a111ea18ae001862a91eb0f2c244929286473bac1e991010b860c8a478c3211c8d238e6b18d1f051633f2339c8e313fd19b607f929c8adb19cc2b6866c91d3000c97548e78fa2209c46e48e5837a2152471c5f5140523863918c9a91bb000c2fa863691a70314947475580061d52458ced524ed0db61ad835d04ae22c214dc8d316660db45b641c78536071a101c8dd04062d7c1b68b2e91bb080c1b98365167123663a591c1191d23564b48471167d234e52a8a60919f1c2c38282a090d7000c0738b6480fb01fc03e92910006039402a805901be039c01b8ceb23ae02cc8e7917716ca330c65285ec8f8b482c30247bfa4161f2430247a9a32e2ae42e68aba8da31b446f2886b1ea11b46368843d087e37ca368cf7b088237ba244c7a90911196624b90948c3f3184925861f213918f619386c484134c0c104433d8c7a0cf47a6463d87e216461fb8f6c89e718f4279407d8b2201f465283f28c5b13b427884c50e5e43ba2c8d2c500f90c461888fa707be3eba20cc5531f7d0c461f583f71f3901f6001807c82931c8c8a5407d80fa00ec3e2407d919e475c0a4807d0f521224189907480fb1b4430290750622233c8eb814900b24b3403e8c0f00724aca188d075119e475c0a483110f521224189c45324ce3ca2188c05900fa00e42c888cf25a6272c8eb81490da24b34607831106823c8c32c88830c0a4cec3df83028623016403e80390b22233c969807f02921b44607860521221c3c386870906060d2c1888313070618b420c48cf80fe475c0a48399086a2bbc2db42a187060a8244ad1c300d1221e99783ca8f531ea48b98df28f53109c3d447c980b64cea3d4c42f1bc905260a487a882af4cdc0ab86c48f531ea43e491f700fd1f2600187a920ea1f2479187590d8d1f26949911a8f53000c3d442b185624ad23d4c7a9029342840a447a982921ea42c847c580fa1ea602c9074829305241f945e789e213ac09a85e686cf26d41b389c68f372aac27c89b6865f1f1444a8b11065e27b235ec79b152519f673a84b9096a3d42101ca5114f60d9c52e414980060524962820320ea3c8c8ef46598d06181226fc6bd0f910abe4438a810ba228da0a4c14900fe424410142a3a5a23cd43588f3884370c1432c82fa841f1db415242059be23a741438f4284071b443024149a58a081c03f88d30da2080c10281491576140c4dc4205a436015c10290c5018a15cc2f882a28407234c949911b0406083c3d4420380ae075c949807f11a61b4488d821b055e213452980c5040629d433e88cf139601f42ff80390aee137a3d4ceeb0f51234e1a586d100fe)) (q (ReplayFast.packedGroup 6 0x183c15b836c8b6711f4698450d80fa030226fc5df192911a603e80f2888f0dfc1c18828883313e45bd439793d213e45a143798e8e1bfa0bac175226d0d6603a80c30dde023498e434580fe0302175c545091a211c2b38735088d05660ac855685b3033438d42a580ee05fa12ec647254e19d212ac077040b000c19e4077840a21f403b8cc3125e244a102c077179207b410292c50b5232941dd8245179d081603b820506fe0e144a58494840b01dc1ce823f1225075e31f874880ef011403b8101806e0b6203bc04511b601dc548926d1a22120c8d681d680ef11ec02292c50c7e01fc11e893f001604042fe85fb040a0a9403b81a30d9248c447d8970840b2a440ebd0c1112904066728f29090102ee4f485031691011602282550162002c16891050c82143467290eb20f2137c65d404584aa169c17a82eb2132011419f8349048a02ec34687530e1e178c48a85f12246097205dd0990b4e1814320850d08f603c4995868f19ca4be42f081010d5610640eb8629099602ea022c2552132169c00582050c7e011434185fb119e0d2a022c20504aa14342d382f519ca0114034420584aa426417b82f50dd6181434191050e1e13641578204861f13e453f425586f2095213ec503133509c61388d4084ab42641a2863f08f6190412a800b068e41541ac863f08f6415400385b70c82329413e800922460e5c2b384dd03460c3c1a5896d23f622d2187c303061e0b5c8bb8068872f448c652855111fa17840344359800e16dc652827d0606001489185a9067e0d24122896d25f20d642b384dd2222067c0d08c6509e6178437043598b524bc43c787350b8a0b543558c6d10150d1612a8483068e18143a98d1b1102448c2ef932b0aa248c426e81a312c2139c23142d18fd602c212ed0bf1d6a3d6212ad25b068d079e4588f4483af0a6c4c841278a062b6a091c34901d104860e4917a81ff098412e85e90b6503a60eb800b01d203fc08e8123072d03fe07f81d705e60ba4074920b0c0a0484448898b00b6079a090d20b01fe18140eb82f305d203a44c581210016049c061920b24da220c234418b8382062c08e8123111d03fe0eb82f307e603a607481d7001609540e080fe84ab075c01f833f04aa482c302805b05e6482c9368245250e257a12ac1d701d20bcc005803f01fe0704059808d0bd903fe01f879101e623dc16840e983ae0d1417982e9109e0e2407080e901fe002c01f8245206a4be412a802110ea0d6444892310536184a4ebd1ab1b091c061f68403202113ee57c84fb139913c65c0850313f10e260e480c708fa03ca1afcb51208d075e1c481d703d643b4397835f23a609141a487030f2213c21afc1d703920e240f5835e87d3259c5b6837514c10d7e12287030f2203bc168804307d10b965d18eac83af0d1c1c48303067e075c90585a91102177490585f124da220c1228a530416001400882e50e020d7c3de446988d20d1a4e9c6730a06205e5c78b970bea2e4a339d20b23b2482c33941d780063d644e980e901c20e24181810b067e0914021905b03ae15dc40b82e503f6032401048178ae615dc40b82e493a70e241f949d1989e0d1a2a6c4e1057618242a640498092415237bc6f50dee3e0a4e5cf7b0de63df2447c88f02f126de5d18d3e91df220c93688ee936b0f7c79d47138ea61c4a4d7c3f907ee34b2442c885135d26ce95b8fa08b3b16ac30145938b3a164c806859b2015164e2c98595201d14660018922812f146404b497b9a4a100c75e43ef850e26421d5c5b1244509ce13983ab07de22ca4b3c37106de2a12198c3311d3e164c74e49618b52180c954926d20aa177c00291be8df3181493686f88e03181444185f112f509ce81582730e011e4e3c983ed08063d72139c2732055184e309840307da3f420f7c96703de25824d8c36306e22a8a0b9c48902e507be0f78956935f364c6c5842f1a05222e5438e9c8923005c248888a9317262c03449ab83f246b24d4c5df181d26861b8914a895312fc2548f76933f276c4f5483b9076082a06ac1bb01a922fe0a08d56895b3dcc2568f7c8137026c27648a78006229a2f1c5fb0bc506b60d688be925318c4494499da416180a474c7531d0d083e005820e8267002c09946c18e8e23a232cc1350cb10e761ce86c091b70cfc03e404583b20112078c1d701e109566268254902f0e0446d45e383ae178a36fc1db0dbd0db623c8816858706f416140718e9e01c216fc2df06d909ae1358250835b0ce4587409181222bc204dc1a7035a026a4c6c36314a1197e001865e893b094400184d883131fe40c5414f8312053c0aa849c931717847fc914e83c31d4c2a381e093134c7c42e498783f23baa47dc72f11f525ee85b82e492eb43742b64973877e0eec2a9818c88ef289c4d5837313e111ae4b9847708d62eaa4b9cb9508e22de246ac8d5168d25b60048047167925ae5e0837314f916362c6932a88bf0ff41ff8d82821f198c087845e8f27356c1f58d6088bf032c3c9845e92c73dc437a8f6a915f258c26288ae92c713ac276872f2371256e3a986d51d0d0b1677d82c515b925368258df0928f3d0c4a2c3eb1e792506004920c89e313c44b8493f869201f2230c0cb08c105660ac8526927b0164969493187ee379224ac79907ee31e222ec0cb092a1172494c00b184a1252218c3990862) (ReplayFast.packedGroup 6 0x368c77782bb0282084c05680d30051191e33e9143098a1a641af84e3079a000c7ba43cd897a167c07d864d079a1fdc2fc882f0c8d1a6633e92510006394a33ec58d085619f2317c62f232919f60018f7886bf1634213842b06be40146528ecc822f03e4327811686bf1634213835f0b9118c60b080b08b93000c7a9435f8b1a10841af8ca51d8d0d7e2c6842f0cc20d7c6528d2d188a0f4e07381ae86bf49442c6835f194a38e21afc42f0cc219f42b985b107da3b047348ed322861314765864d01f612f4622806506be138c2e4435f80860d7c1e9806100ba0aec1c486308cfb10bc82d8661994a372a323c4a5250918be073812519a117261e68c590ffd12c62cd864d09621c9c3fb882f0ea9170e26291428b6f1e74410879f0062193435784f28b1b000c7b2447f88fe01f22b5c00b0ad512460de85b68013002424842db8d460b6a2c3c0b30f15142e3a9850a8993482c26444e989d20c1222ec03708b9047e01f811e8313002c0c441dba0b625ca087c1db021d14960e485451dc5142e36b893885c31d6436388a305c1123e1a4886686f70dec3a186930e550986247826089db03ac01e800b0312494440244c98c0a464416f85f0841f0314107449b89de13b42e183d687ff0ffc1fe8d60870b20541244321a49a14442c28093093644cc08442d581ce0b42169d07d0a490a6e0738293807a458212ed1d3262a463c1e14253841a01f2127c0031cad07be01b8994805b1d740164115853a04520d7c92f19a2014c02a82ba825704ac65285fd2446482c12581af00ee1d442b141af825632942fe9223048a092c8238005077e1c2438781ed17921d44905898500ee480c16a412b8aa204ac0cbd20b04a904ae095863f032e1c1436c81af0486105c28541af832e17f4905800b0daa1cd4095863f068e08ec2e480591029065e34687510e2904ae2fd85fd02561d4412e412b80161a6434083ac8207412436f8eea811302c40bb82ed0206161c46b82f303060be40448719024a313c85980030cfa093c59c8b5f06c607ba081c0b305e605dc0be812b024a0bb4005810304762742095c8770181022605e817d02ee02cc01f808911da06ba044c18305f2094c095803f132a05dc87a819721ca04740be800b016640d401080890fd604943a88417154e498427584c884a7060c75c8604820704740be8177016600fc3f781030f16094a127c6610dee272a0f7cef51e763d1c7a084bf049d06be17988c0829b10f40a64103a06a21b44c1880681db3cec1fb8f42816706bc0f781030526075407682d3007e0a6c2d580b324da22444ad8604853706bc16987390e260a6c1c0837f06d50a6e0018c6a835f069439981830acd040e08181ef0f3206bc1c08733034a1cf41bf85670306483c27783f7064225c4918829b19510c8649f8912820707bc16981dd013a040c17e41ef8e66069419040eda4161cfc39986430c8e07bc03b82d3179207b439c87330e7a090c07687150b1a22a20f7c73f0e66191c321920b05a6027487280770c5e1cfc39986430bde482c5e4838107061cf41c2837f0d7e326455081ef151e2ac40df80b70f490b4e17c87db0dba0bdc64b8bdb07f60b4a36ec6dd05ee48ac22347db80fa1b7617b8fad17911aee019811921460eda234c92f00ae18620c5c8eb0f7a23cc0c54185818a11a204ad04d012a0612337c4bb09663942293c12304950d5e2d0867082b7002c36e852702b60d5c987456b82b642da293c025091d13ce326866e892b13dc5a1423780de06f43a685cf046e16da18bc1ed1dd50b2629982c883af06840eb8ce5224611ec00182bfa0ea3ca47ac41d7834211ec3ae85fd0e1215441dd81b303ae16fc24041d78016075c1e984808367000c24a41a18eba002c0d081b30bfa1c3c2fd831683671d740d084f30366131c43441b3834213cc3ae856b034a447490585570a2606cc4518e5d228e4c0415f801112820b542c041b390d2169c35d81b289e71d7488e856b034a067c4348ce51a1e002c2d38c0504ce1c7429380b51c6a155a0d9c00b0cae144c43f41a18eba068468780030016134c2d4833c834306cc3ae856b034a068400585fd0bf61c2497184f3254e09fc89193351eb106ce3ae856b0366447484485290bde25c4971854500061f6c055850309f2259c5b147db8fd2140c27c87db17111fa63f4880b18264b74514480b93de13dc4f947e9943613dc51147db8a0613e45de8b6323a22f0a3c8c90509d5099e2ee82668f1f08f403e473b896e05a4000471b8a220f2a375c23f040d1b8611f812287530ea46d583f71b290ea61fc840320190b2e1658f9b075109ee13d807886fb1cbc1be46c980d6253a15bc96915d62d245a382b713d11a3e2ad8559170912b63ed83b68953247c25484ac85bf1b2403b85ab05be1b8412180570d9246c42d585a70609032e065868f0fd11b863648344827704ec0d846c98d9216a41a346c98b5215cc03e807318b61202347c73b1b8e118a33ac07d1b72090a30cc24300f9184e4988df085bf092c06040bd8b56002c87280410c32184c82785e1011a1b6416f80bd015d0b7e0fd81fd05be163a30cc0410b5618648a48605241602ba30cc6192561184e02085ab0ad233745b3891c827b4c0c09e45e98c524c622e2c5650ace1d7424142c18c9e03e416045b7858e0cd41ca42b7816e))) (q (q (ReplayFast.packedGroup 6 0x1f8450b40f581ea329400180df01c20fd207ac0f511a615f400180df018e1ba43c940f581be03840e6860108022322074cff5221502ce3ce882109e5024e0d6899f141900c6001809318d201246188031190206cc2d68c7908062f54962905b18fa0a2c5ff403198f230c40598c1b0b4600c45e4821503c61e742db882118ea302c9198c66816702cc1ce409398f20c9c0d98bc903da0e040d281ab06fe087c0498c6701d203d4177824318d6345c4468683088d03d60498c6701d2306c9198c75036632042ca86b309e620d43d0822b194a30c2074c0b305da0e72049c327245603a40498bc9064e07b417c8243088d03a604980b317920c2410f8327036607b41c081a503560e0c1bf8c81244e1acc54d8243189e31ac8ed90ce81272f241848c1b064e1ccc1c1873d0d8e1adc0a189e0810b369c201902c810705a472f8db702d639b2033c06d00de24ca027d20b138501260748085064208fc62e808507f21724049832100921bcc2cd823f01d202140138c4f093e045a024c1190642024c0748085047e012417a804f0b620e9c033834f18ba3c9a033c04f189e127c11f832101d20214013854e809f04640208321047e03a40b1804f0106019c92e87b30efe16f43eb4067823208fc049808500920d341a7813907f63c9a027c32101d2024c0428027047e03e402483e302e2013c03380f5246a4974183834f02f60d3409c417b9e4208e476c40678986009c3bd806682e30e8c07c81d30ec61d9c3bd882f0f6207ca0b1c049047e0c84042817101d10466024816301d20aec11f808501260c8465282f50b2604640b8cc5d2015046616e816501f2130c35d81191b360fec50486db24a63c9a0b1c04905ea32942c9823f0642024c15d80e905021bcc25e82648127329404941178282045a049c2bb13210216074823f01f20aec02482e705ea0c9c65282a5049e361c5f08bdd040e35dc2618093049a021468083a504ea35ec0b084270d75021626180330746193c07c8441077e20fc13186bb0dda1b9c3ec87dd036a058c07a8821246a497490f812d22a61a4c3e187c70f821ee40ce881f061a02142ea81d081270aec652824f1aee0a9417a8d8701d200cc11f864f0ed2130c1d18049040e2f745f080f903a60c9c6a285d90126419413186bb0fb21f740da80f51032208491a925d0ce204b41a983510dda05ec13c817082f71a543c487850f72206c2dd830c81270a9412782bb1a8a17646528d7705ea361c0748033047e193c3b48d810092081c2198441084e35f46808d7b0082024c6bf90fb1b0e35dc26183a30c9e2f7c0e98161030205ec3eb877b0fee206491485b509c60f2415e8d788127010415d824f194a35dc15282f51b0e03a4019823f0c9e1da46c08bdf05e6075404990fa849f0a94074823f05760bd4160824f04ee354a127cca50c9e166c379824f0066130c463827704ca0d5c0b08cfb106601043ef90cd21f6352a160c2c106430aec17a8ca507510b06152823f01d2193c2cd86f3058220bc25e867085830a94652823f057603a407a925d069a04e4160828d1a050b063798369118d0a96652823f0576012407482f51b5a36146c982c11aa20a9446387d70dea1dec3be8da701ea1fdc3ee925d20ca0d3409c888507961c6c28387271b490b0617a8049057636b40748ca51b26130c11f864f1b0a0d3c92e87b301ea1dfc41787d706ea0d5a152c16102ca343413ac04123d904e617a813884cb00ac0b282c0827304e41d3423f994a0b9c15d823f1ad20fe47c6423f85ce0aec20183f71acd024e0c0808f0a22493419080930b0a153211cc239108107ce26181f282d308fc0b481651c6108fe70781671fc903ee07d848a840f166c2d08fc88233059401580f90c9e0d3c132811883e7168407c864f03e501263758ca502fe01dc26482a500924394103800319fa350413a8d5680930bd403b80490992482c15285ab01d20b9c11f86e10c062f245fc879917e62f7c5e98bd90ba616e41d185a108450a966528065068d03a617980e9054a000c72a42a58b560f3415281e5208e095417a82f30dc21e6461483fb17950a9687282f3054a132400183d8854b0f3402482a487b3392471e82751b610f3665280e905e61bac73883f71cc90efe2cd867121c220fa1d3c25f18a21b8484243a58bd6221c82642bb847e01f2074c2f30006392407482f3051a000c6d890850427084c72940e985ea0bcc14682bb00060d2411f8c1b1b6203a412f42bb80060bcc72482771c79093e6bb82771a8d08961df83048427084c1fb8e4a8427084c2d48e550b6238dc1f584031c9a3454145829b1b61084e1fe8e4e839f08ec03e404d809a10ec014828b194a3b1c60f8ec0809b01343304061874a15bc260405d87da342a026c1dd23cd00a62f7835f03ba45bc2c684270b921634210802906be0a247ee40298cfa0d7c2cf80291cd249448a1824f098a40a4734804d1b56050425380fb009a41747348224809b39a467883d2805319f41af86990052465491184c50ae601741e6804d09c6492a02ec0e719be06ba014c6990cfa00a4026805d0b86368a02ec3ed2286131480b404d86be0f3427280031eb900a634c84bd06be00c4021867d0b3e073c2c683a720b6450c2b984c50c8e1ff41ec804d001e01740308029096203ec2048767104217e4942402999be) (ReplayFast.packedGroup 6 0x41e2ad8b430ab22d143ae80fc8177157459f855b168615645a284130332066c00180bb12d2041c31189e9036a0db43b98b490f0e1d6434e8feb05d641dc52c8b410fe207d205dc55d167e11f499680ba820f189c2ad8b430ab22d144f482b70eb203f6175818081eb0d7c8d040f3837e49ba066c14b114d032610c83d4812b0ac42038291000d0066001801880f7239c3614019812a2bb400c8aff0e9a01ec4e7832b15c60324003895d03760b041418b0306e21b0c2fa80cd0f9a18e433388e0819b0b0431e807a8033025457682c1139e01ec1958ae3066a2a2c1418b030e8e1d5c00c848f26061b2c193869f075a199c003895d06e21b0c3e688310df617e4579409580f60c9c84d407b80f62bb40e591f5058101ee003895d139e06ec160807b071a1f4c3e6877710621d6403580c92006035c57d8af3014229040e291051fd6461c04a8b028193001c4ae847515e5025657e884b15fd01ee1b8836f160644145204071858e08da00bc5291249001e1348007002e26f40de920b15921d340e480710f9a1f44418882700f62b341b88095019211cc55a40c98bea237445089b30e461d6485286fe818b1834236912a812b482c564846508fa22843068abe80f726f40de920b15921d348828ab5146203f41b78ac702be192c23e8abe80e31b048338acd220a28c2020c0f501e5005e9058269000e000c00b89cf15fe06f419a807d10aa0e243e88afb104e18ea00bd20b0006005c5448335142a010403d87d1104e40bc038407b8d82419c50c9105134d01069058335142a2a243ac838b0372269c8828a190ce627e42398ef9104a20c44258feb1425005e00b804100f606f40dc8071134e20b488287d50b16286203dc00310aa1f44413863b0b9e0aec5b740718c762812020d20b142a010427c8bae8083482c0018a15002e07240208f9f1dc617a403e89228083482c0018a15037a01c43e78783018a0102038c38d0d820dbc5db910514ed010697c920b142a01bc0e48f9f1dc61d64996869d16fe01f406083411642012411c812d028e044402081a7043a143c4db4041836213bc084851511f1005e23e81c90309001e134801905ce001c001801724923d6200bc017018a1e3c039933f244241d200bd2212236005c02081c9207d01060998327070e03e433b8685008206ca00bc327070e488409980f9228e033483a400785ce09a400c8007002e031498e81eb00f605d43c7823b00e21664167914307b901c60e4826500e21bba03dc017000e0e1c19381eb00ea031498e8c19250e0d64424919d01f1001e003801708fa01ec001920b0d8a0a8c2788bb51c32057c5ce407b818a048c8ca82cf090101c60858300802f005c0e08007018a04cc03881fb047e029c91e881d0f1e08ec17e841d0cba08e41f9407183820314001928310da4cfc79e923d212613b44da4017818a054c00b81fb0192096200bc0c5053e095c89b861d0c421cdc0a981c106ba042c3778123020e0902003c0c5070e001c89b82ed0c42187443d80170192054c083823f035601cc0914017870e21ec0e080c5053e132489b861d00064a0c43690b5012a48f440e925102e5001e062920b03da07f40fc81fb00e20704179823f000e005c12d80a702a2062491e878f047601ec20e857705ea09841f942f5912e0fca11fc1c110e2096411f879702450bce0f681fd03f201c40fd80c50192054c12cc1c110e221640b4810b004101c61b7838710f60bcc36c920b14ee269c524874d037a000c19583950ad21f3c26482590f7201c48f48a7885e70dbc4c642ed818a44dc14f84c9255506ae062913703560a7a173c2c105ce2bcc13489cf037a482c57f875902be49cc57d42e784d20dc4581836f14820b04134836315d20d2422586d909924732160cb010a06273a15dc5f7121109a613482bb1762482c5ad89ed03923b8c5a084f916b21a742f485f705810b7649f91468583000c11c82bd9eaa0fdc7bf42bba1322d72156c31f0cc90a9618789ac84ff0914381824a806300c41e9415b8062056a13cc031254109de0188526831700c40c541af806206ba09dc031027509d60188790808b00c402241238062048a132c0310cd9098e01888ee823f00c408f426180621f220bcc03102f1097e0188916849f00c43db423f806213a2085c031021508e601887be841300c4104423580622a9a118c0310e9108be018827e80f700c403d41c38062070a115c031055902d601880b4844f00c42f1422180622272078c03101e1087e0189034843b00c440442198062219210bc0310b7d0856018932a840f00c496541f380624cea0f1c0310e2d0766018896e83ab00c48d24109806204220e9c0310ed507460188794839b00c43a041b1806206c20b8c031044d03fe8de848d101d010612582ef011a010417c824904ea03fc0fd825f03b207040b88346836b06ec8a241b38eda441a0d6c339072106ae90586230b82090a0d2c1b913d1067616f8606830313fc5a0417b8d3a48020b5c20d00fa05aa0b8c7f91a2d05ae0b8821902f608c40b5417b82f605c410c8d3d042e05aa0bdc171043208bc0b54171843205c40b58235043a3b7a0b8c2191a6a358410f816b809208820b4c30300920bfa0b1c0031c9104e60188260823314d436687cd106217d41bc4117813e28da07cc0f90666277419689ec81f3)) (q (ReplayFast.packedGroup 6 0x6048248111140a2d341018b1d06563222088c145004e4cbc0a881f105ee426c08886670e4a15740cc81950e4206ac0c38a5b16ae2cb494541ab804e199c392855d0332065439089a5141e0d949454187828e054409681f10aba2de4013814702a204b433387250aba06641618a648303009c33387250aba06642ad8b9914e62d3c50382c3174100d60a38151025a042401384cf006a061c0c041a788261ca40ca83f707b5061e2ae8559003e114c5b980ff85d61cbc07f401f803e13aa0c0c10708261ca42ad906300062e1c3478b43240a05d43968759225e2e2499887f10d1105d6831855b1686000c209872921d64cc43f883f7190d00d60a381750eba00d20bac14702a204b4084855d0ab211ec3ae82eb16e505460a38109004e169c2ef815302a2133c0ba800b006a3a9c4884035a41604240e5855d0ab611ec875803482eb009c2ef8b270d1a009a0a8c0270212177c0a985a702a2195c85e921d0a36002c117871d2551054e2d3870b0c8217fa0a8c027028e05442ef85a70d4a181a0a8c109004e11ec26f41478212009c26a81f7028e114c23d815302a21c3c2ef8b2682a7072c0838441021209842518cc7023a33820a8c109028e114c08383df199d051e01384d503ee05440a386490bce148c3298cbb05f217920a8c109012f025c20a85610abe08640e1414b847e041a0a3c1070aba156c5cc83b516e105161788026825b041c0e58441087e33a208ec3e1020d04260d58107804e054c2d681cb07763294911849f09a2041c0848c47050e32aa084c0271072100c1f58bcd17ce307c0d94107856a100c15440ff8e5a03fa07dd20b124a1812047c45300b204b2030c403197901465be84ff13f900d65398b7101422602018c54902aa07140c3402782a2072c01a8043261600d402183bd006a009c26280310806041c01a8027098a00c41f586b100a200d401384c50296069c0838c1f00c22fc45f4811d17ed018601a829b029501460a581a7020e15645f38cc9199e039c378811d198a24a42b6816102ea20ca018c14b006a069c0838cef19ce047466a8c1f199a0fb40848bf4804f014408385590062100c6158ce1004e050407d403180a213740a5806100622fba030c14b020e121c3fb882f0062041c326805117ea0ee45e64051829600d4317808f099a01840288bee811f450c01a4061880606d2028c1070c9a00d40d38bf517ee129435884870fee20bc928866b17e100d6083814700a200d4642405180a200d61fc803480a305140a38151034e041c2ac8c09198232e43788051101a0182028c1511812041c0d38cc1028e32e437881450ab20144030c6310a8501460d38cc102a230240a2881310660144044829080a3041c3b2814b034e33040a38cb9023a32d437880350aba156461180511966114c2708b9b0a162e7a028c55d0ab601440304035828a051c0a881a7020e00d46048cc119722f8c047811d03de32d208ec42b0fc5023e01a814704b500d608384b9047205140058147034e071c6748bf10302309c0448c43006a042c669808f0af205dc0be811d03a506060d3814719d2052c019810b19a6023c1898180838f069c08381c70066090411f41c7828a08e40d3823f020e09041fb8035185602246234145828a096411c8257029505160e383f9184609a40d38cc1020e051c65c86f10b3609bc4198801028a0a7c64641458ab61ad40a28504853f069c66080490523432461c426f8ce215b432786b50f0109a60a383f904b7321408342418b42090212bc0e700062f5a120c43d095a4c4a0e3c111028e052c2ae81c709c2095c12042598296054460480e717c5095e0e4847d1dc6140c5ce42418aba11f45024147828e054a0fec3f917e9051e0a381fd0062052a0fec15103fa3022085c10b0fca433211cc1fd02a305440d3826f051a1b8a0a8c1070482096c017844121520964083824104ae096c017859b08820edc3ee881104720a0c083824104ae096c134859b088206240a884130e5215640cd8511043a2df42a9847b08fa29ac5c688c512f109a6017859b08820edc3ee88110472156413482830a222df42a88b9085070fdc67342698b3606241468ca084cb1334927425b82a6096c1208265194a0a2c61f426582a6090460f8ca5051630f41f58c4684c315742ad8b7b16de114c29184f084b7095c083824102a6157420787e70ff6121c12d828b194a31042629195188e100c5e8425b885e157420787e710224c4c1468ca684af041c24f825704b612e463f924f1971096e12081070972096c928828d1939096e24f84b9097a308c627828b182d09660018c7684af12d40834241834e0904660825717ee09642d88c4b034e14fa12cc1a70482488c6604257834e100c6774241834e08fe1fb8cee8473110c989421d8aba15642ad8b7116e612345b741fd87ee30420fdc3eb197907e631f92a883eb0fdc66a41eb8ab210b498441cb800630020dac00318f506ce2ac8be917e210b42a041ab87ee0aa20d3c00318f60fdc2018c6f258a2f5a0c4c429010e1f94656418187be33220bac8130a8505ce3ac92fa82a7000c6374151800631c20a3c003028d052e0018360828f2f5c1fd8c7a825b10542af81c28217109c205410981ce07ba083c003190503f61a580c0817727a42ad8b430ab22d143948107168e02ec5a5875301f9) (ReplayFast.packedGroup 6 0x3cc40a186b51e7e077c7b5811d027e3da45fd8102823b021c72780491e621ad408e8d5d097a1dfc419856d0de63dbc962833c823b01942aa4087823a021c1d5833c823b1554043c33d24b6021c79f41038b223d3207cc4031ed9032e7b684031ab9024e3828194802b024400a910501624c1404980cb256632940f280f900f2016455282ad04d903e606592b3194a024400a910501624c1404980f88197024400a910501624c140498caf019603e655282ad0501032e8d880590901024e048870f012616ac0818c2c8127024c98280910e1a1c3c07c85db0bc2177c0c8919d1d6a15f400581811eb22a444a0924b0206079411d80cb09062d92081c61903fe09ea07cc0930122002c07c8b07162503e60c781370b1e08041c24093a20a002c38687090e1e17f42fd812b05421c743dd8b1305b607940b440918e1e1b1400a910507361c34387811d0afa15d42ed855103c249cc8c884650bde041c4b8810304a203e40498153014a13f427f80910592288a08ec99d05be464200ac70d0e121c3c2a89105224607c416f831103f2075c10b81f3068e0c4492582d51e52139c08e847d002a0c8a0f8c5512246292c1f883fd1f4d03fe2a280fe80cf019c36489b883df1d3c2a541eb8e961d1c5e341e392320a920efc4bd0e761bd44ba41d388e6119c5d485031415072e0018f6c804b078c18a8024805300a481641c7a44615cc9254169943e12640b441c38006004c46a890f054e11ac4bf41b59362498a0d9c84d20c208844b2882310f21ae20d5c4c5232906669628199194a22ea0d3cca5033700f433a41998756039c23441958e1607320c8ceeb0402040a0c4c24b194a14620c3c337138e0ce45594181994a0892048c091139248ea0bdc6e50c4e18142fa8013000605ec49980b1162905ee2fa8013034a27a4001837502f6452c391912b08ca304c4fe91590f9a20c41aa86e50c4e18140e481810a8a27e4334844f140106060018f7a82f7000c8ac87d1104e14a429a853b13fa27e42928a01132611942e688dc8027268c2818a6f02f6482c4a192df14ca11bc4d1806b0172004c5388181213229620c0c9a300061d1c06d83270301004e4d184ff09f2299c0098a6882f729bc4d18a6d259e05ec0c3894314da29643a68335037a000c2c48237032228fc0f691ad14c9061e9678a590e9a268c24887d1104e18ec8178a6482f729bc51789a309fe13e4533817b14d1060619588a3148d05d62fa89a082cb3d545dd8f4a82a7132488341018006347c0808cfd099209c20a8c077068900be0178284829719bc25b8e4a828f36643214145828a0fe41fb8da8828b402c2018d92825b26bc4bd408b918637c202ec08b00ba388208ecdf707ee37fa08ac8450e210446029846280ab482c02a83848217042c281891a8217280427b89fa8213121424e4107900613c2080c00311c503c618c8242817b38dc72a828902c502ee121824b00ae20ea00fc01f06f5023e00f881a810f000c8c440618c3223d202ac0590491014602a91b0806b01241f94031842a181a017c02f004f009c2d38757001619dc269402fa41601dc018807d004e1604113803121ca18fc2d3920b10fa181c2ee802e8063482c43e8031017a01241718101049100c6905887d004e24bc31f8245049603c42ee80b4805f1d5c12582090b01009e905811500ee1b1200fc1b507ee00c400f8027005e484c659402f803e00bc1a180350f6a2f8a01ac02f00c100c61ef81fb005f009c2d6905b003f01440178109003e041c1fb81fd011e333200fc035020e007c1fb8c2a803f072c083810b08820424018847b08fa007a018c087006a041c1d9855d16de087426d401f8396041c0858441010e00bc0848559090611542298031003e04442788b7d0eb21a7432c82068063072c083810b0882418c05d8003006a156c3478b87006204745344111a0c602ec00184130ab2066c390884d01fe27f458c897906560eba085c10702960a0c0138109005e177c0a990eb010e041c0e585590ab610fc0b38a6714d603fc5344087806a042c083402f806a041c0178087021712ec2598c26810f072c017812d028a021c3f38811020e072c0c48597006a339c0f58c2a805f04442a385450a5200d4083814500060fdc01784bb183900be0e581070852000c084802f004e199c39487250aba042c5b78b830c6a11ec5bf414583ea041a088c1cb020e0444084810708261ca42ae8559032a066c390800316e611ec23e8b8d12f20fdc1fc90ac823b072c209872902ce0594664811d190d01461ef8106806b00d40848107004e156402884d5099e418c096814508f602ec001814713fa1a3c5c69061034e0cac58c41478ab6444428f80ff0e5a05d45c34145806a009c02884d5025a15742ad814501fe2dc20a2c035004e014426a812d0aba15645b9412d820e072c214843f19a5014601a810703960144088c42903e90146084855d00a211f44fb84ff16dd01460288107004e0fe4088854905ee0bc484d932f0259044601a911120c60444096c9070fe246c45f0411183be373a028c55900a100d62ac814702a204b401a80512326051c0a8812d006a0424088845308fa05140838027120e46c417b909b265e1fc464f83e317c104460a8802705f206048c9811083030f2c2f2411182a2009c17b909b006a05142ae81f1265e)))) (q (q (q (ReplayFast.packedGroup 6 0x28e456d89c500da000c04780ad88e62aea047d1590fa2209c31b807b8be62aea036ca3915622b7c036895715b60dcc0e487a908e617cc8968a8f00f611f40c2407b95b61ea41b981bd02be2b12036cadb18be1ea2033c5cd01a601fc032806b220a243427f84f907ee26cc568855301fe2b5c3d485f30a62369c6c785a903b501964e185cd1389010614c89c2804f0104077401f9eb218443c9401b803e041c01389ff00ce26e42e78065140617d400f89f90006006c00983750a764b3c4f481a520361c8c0ba401b80361d6c4f44067a48a0194501802713fe007c4f4817b020e006e0e287592332006c499902f13ee01945018371004e27fc2fa80030c1a228442f811b1056064c19387f31b12451c4fd401b8eb207140328a0306e2009c4ff85f50c0a007c4fc8745000606fc361801b0f561f344fb87230c16183c41881750df62734294852d0cce12fc25580d113fa4c640aa81712686400200fc0651406009c4ff8067003e24cc03689e900f6173450091ff02f501b63b0806d20f2004a036c01f1266009c4ff80651406000c0b085f5013e46ca00fc01f213227a200fc02713fe02b423e89f70c1a019c001838700da023c00991ff140213dc62489fb105a209c3ea838f064e4a4c0f48987003d023e0368377070e009c4ff80ad08fa27dc306806700ca280c3a28003034a456464387cb0b9a28043ac852521de27f429486cd0206023c33386910d7d02b603380ca80db01941b88a0280cf119484c89e900ce474c009406788ca009c4ff8479126607240328a03000645641b9811913fa15142b24065a13227a401389ff220a004c83387d1104e019c2a880650e9a000c971892508ca24cc10884030c6e17bc38c406793f2019484c89e9004e27fc001910500260dbc03385290a5e27f428585ef018a27dc036847d124d01b601389ff000642644f4801306de03144fb90670fa2209c3e687a70e9a24cc23c813f236a093485f89cc80cf42644f4802713fe441400990670fa60dbc0018067126611e404f908280cf1d4c4fc84f521da27ec84c89e9004e27fc882801320ce1f4441380650006119423e89f70c1a18ec62489b914020d240b940658d061a340834027a132482c49989e9037e000c0138a0100ca26e494984af0fa61ddc26b89f708f64d04056815c80cb019496f89f680cb27a40138a010e961d749058933037e000c22480b900ce01140748327095e1f4c3e587f31c5e11bc652863301e6019404e90e301f2114412683c504e5019e03383c50901019e905893308de02e422489e9004e28043a581bf00060d1c032900301b61dc40f487ed02661142013c75d241624cc4f4800302d2009c232847b005e27dc03387350d3a1a7c0ec89fb13b20f1c03689b903020d241884181a416011465288a51166114412687f50f5a03e2033d20b004e11ec4fb846502d227a43d78349126602e400180670742477c5014027804e19120b4c169064e451c4fd889b09ea27e20b4c32711461af20aed20b00fe05fa09fc36f013e0a3a00fc0ff13fa000c3288a030d9a456400f801313b2474c426898f1dd608040ff8c5a8217183c0de88e507b61f4c1f586ce81f324cc4e6829513ed03a66528169027e0a4c01e800b008a042c32280030056054c30c805701d203e41518b9312fa11c45bb845d184a0974990911c81f3422404e803d0b5a39a48a680f90ac6057497190fd0e62116c0e140e982d204fc149810b000600ac0748f3507ce3cba074c10b02d204fc30c908903da01f4022864502a6000c0f491e303020a8c5c98a0116922be4307883d12fa06ec0748836830300f441c8d29023905a60b4813f994a04fa0b4c04502161914001802b02a6488c2d682a3172611b45bb90ed021a2bbc39890fd2139042e0a98ca502d2099409f8199213607a4830810a82d332940a98003027e488c0cc85ad0546084c0a18a00827f054c001813f07ca092c1148aba827f000c125813e82a71b4c36240458b520eec0a980451c69054e65292c50006011484d824b2526088a022c5a9208e00141dd80ad258a000c022807724162f9462d8792808b15444928044827f08a447889b8825f000c88284d90025047600184d9031a004a056c00300564b141ff406d817201b419484d701b61dc438f90b0812f114c04b4009806e43ec05880ad03ba00dc073812f0c3e047466183bd20b615ec00488c8825f02b40738a11241600dc43583bd03964cb445781d3021504760738204815b02c407383fd0195002602c80371a32023471680ad11260022088c2f70245040e3a389350df903e68e983c281eb221420180f4818f000c3c940af8c9217ac1274087927e236c3554021804200f40018f43208e439c4a240338b0e17b2010d2230aea02bc01080870c5e039c4978cd1152200cc350841a815f008422c8003128d00869218021053a04bc01583fd1e850086043840d007a002c911857501f201640e380210c1202bc063909d01ca075483f40af807a02ba07cc00b1a6225042304087994a021a065c003005502ce05988bc810f4b141f9403380b20442015c0cb00563dc4921810280570cf40158e970b46021c7278033041a22f42db8f690f3a208425e86671eda1ac42b68f3f0de6258c9788f6e806703e403e8d5c8057021c727811d006600ac7a6841f1bd504760438e4f0092) (ReplayFast.packedGroup 6 0xbbc17c880506b60dac07640f38cee1a1403e807300ea038c07580f3019b490c07380cc81e7073c177820f0cf20b740ad40dd88fe1a1c92190990006022407640d781f61092052ccb109320bf2043d20b0bee0372011c023098a35ba03bc5e110ba4a3c98d40198032021c03b812b2246065a03bc087241601dc0438197010e49f43ae821511f9026e2bf82010149021e043809b0b52095204dc0870b4e181400c812300b6026c882909f21fa2bba04dc0f30032021c2d3812300ea132430281e100b60cfc1a487530af615cc7948c63124a026c06b40f38ca21812043c6050ea603cc5b0808681eb1ef41158244810f4aa430185df01e6427c00c800b24da099c3028753039a17c4441812311d2078403a8f29010e026e8c881c901c6039c11a809a81e7181488280b10be2007e02480688033006403b801f015b4b8c00191230679007e302875d003e06842b14071842a067200fc0770033006403e80490992040420180ac8033330c03e8346800f13c400d80190692001a00cd1470831001e0838ab5000601f400d92cf168200644bb920b0712001c5bf8b6f0c1e173c23686968033000c9678b4100322dfc00f847b0941006619a858900e20ec400c81ed235a2dba06cc1a91f610356337814b1ea1013e098814d02c901064e180d901e6013c06a804101e903562a9855101a903d603e80f481ab035451b40f58006357a06ac0f5155e013c4aa81b70006181445880d51ef503d60b0804f12aa045c967806701ea4b6456e8743157202c430288b1002e2184718854515a903d656492cf09fa019a027c04f21322aba027c04f01ea049a06ac5510a8a2ae456e8ad506e60354153842f23a103d6286807d07122b0c55c8327009e03643ac91ff125a03d451b885315b903d63ac91ff125a149451b8add0b4a2b52079c0171571036627f8ac881ab04448ac40b986722e4a050cca5258a09da04bc4fb15e9025628c809701e9005e00b9105002e14a404a80a10172449406c853701aa3ae416240d5938e25640aa81c5268601fc1da80d481b3005c0508529137a47f408f40d580d6356205cc0a101722b342958ad8817314dc2988ac6812b482c05080950172035429b89b281ab482c48640b98a52005c0e08ee2812b14a400b81c1012a3b8c03340958142426490586ad017214dc0038ac9137a2aa404a833b0c1e17cc73540b981422b3428089c68143005c8ff80670142140c4e340a1802e14c48ff80670142140c4e040a1a3fe019c07f850309ee26fa00bc0d5002e028451d8531017228d2050c0d5002e14f429980a115b1035600b890b146214f456640a1814202e64cd850709f20452050c0170a7a141c08984f9138d005e00b852920c614a408c85390a6602e406a8951014211d406c80670a0626f206ccaa9159226f403582cb064e216c19740d58a52046429c8533017203cc06c92e301fe26fc005848301aa13dc03340d9823214a429c8533017203cc971800b0906047c06ac0f9246239cc0cf869b05be0b4a05cc0f301722aa407f879a817303cc06c8951014211d43a9889f0ac626f40cf81a308f601ac87a8abf080a192405c80d50ee21fb48b690c7003103660dc80f30ea603fc07e892b137e11d4050889f0ac6067c0d1847b21ea26ec202864901720f1c22687f50ef2036486382b281fb03cc36b8753113e067c960811f0d0203f473940f3958e254c23a80a125c6254c079847b15aa046c96c8aac8237270403585030596019c193832b15062a5a079c953138201ac5608483017213e406a8acf0eea4b643e88aad06de03cc4398066823314a408c8a310a5628d408d87530d06142c87781510ac5047e28180668233046408dc27d00cd0466340899b09f24c645194115946603fc51a411395b203fc56941119dda445207ec69b022902ae055808900fa0304024807d24161814001822d03cd02ae0e48753232248c4492807d12e206cc07e40898156140c1f4402582260cfc0c1817d0ace1cc4396872f022604640bb821f047a0444044800b007e04944388995004a45246e79261041615fc7744119822205dc0be803f0232074403c41198222022412281128223044c88b80e70221044e089818323f9044e0c19063022605f40bb800b030600fc1a582e910e2087c192872f21d5044e0538089011a445c03b85ec80e30cd403840a58b060292081c74d03d503e634081ee81e706f40d640db80161be206bc2630c09034e2188434818b04f40e640ad8006222a052c573079d023e005895a80f7196c09d406d814602944a44067a132000c558808f15b61d340339105147206e403683930fa61e3455d80c500f62b2c294854715ae05bc08989c480f701b40339105147203145658539076a3f1489192490e3101b60339105257d019e5588adf06e22ac404789c5037a2b7c0568adb00ce01ec06940679562023c03689c5037a2b6c3a683930fa2209c3e6883115be02b445b8abb0be614dc42586390c6e2b2c56b860b0c1a019c8c986a1158a255c053811f0b65034e0a48638818b2ac40478adb220a28e488687d30eee2714056865112ae0c6c48140ad811e02b456d408f811e28e48828adf138a2aec558920b12ae06fc00185f901460dc436091d10fa62b5c3bb915f08ca0c6c06b408fa416058400180b112ae027c4e2807f063633f2036cadf1562)) (q (ReplayFast.packedGroup 6 0x244ca406f8012232a031c009185d002e00587f880c300245484059801202c202bc009126d012e004893a808300244be403d80122662013c009132d00860048482802325fc004c03d0382008400c80090022009a01ec0112322004484480111326012c0108009002200f402b805902464cb40204059802200240778e6902fd010601083270006482c23b81bd020621bc020834b00de13e416b896b1f8e07b445c82af0ba2033a02bc0750096482c01e88cd08ce00241c48b52809701d4004804b08e611b41c48b3e809701d4004847308da004c01e837307122de201ec0750012117a010c011132607240048021004d00ee00481ae8073007c30140338d0e00cc49f8e5c806700cc01bc01f11a100ce01d8005001201fc3ac8941152200a402580371dc600e4019878f05c2451c16c403988ae145c0629303016a02bc82880ba806f00ec01e80370072158400180d5000e303c26f86d080970024241403b801201e402b807f005200ce49f8242805300a400490c1007601e402c81a720e900a601d800900f2016401483ab061500a600490c100c2073c8dd80092182018484d8eb48043482c02540098052002400888891325002601480210092488c2ba8009039200444318019212604e42f240098006008400c8049002200ac01491950a42488c2bd849f066201f4039820d01ca037c01982130012058407b88748067006401940218042055c0144021804200a600180288043004403b909b00f643b4086872f0e5a018c010407b80063cd41fe807480ef0044090919480eb00440654071803e0044168406386d605b4135406180aa0184652920b033501863ae801f240e190c3d7893d2029017e00f860480ab007c32240158032005200fc01f258a0154240401f80aa00640c4801e80ab482c00c83450032015410d861700c23bac3548063082e017a030c7fd00c1018e00c8055043626ac03b920b0016026c83090490cc6018c2c785df021e079413f846900d1018e00c927d026e482c2d585a700e10156905800b00aa171c03187fd25f2498421c861701a21784118819d2636178400580191a1e181c60285ab00e309ec61640618032092402c92df07a9015600c805480bf1904038405d8b4602ca014c0110679007e00c80c08023007c23e8093012e004403a80c70106018403d8ca50182017447a884d2592017c10585730afa0eec13a80ff098a497c014405f800a017c31683bc8107004403d8011018e451c03a8093213211f400f80c10a324be410d824703ba025406b808702890186652801108fa4be40304075802211f400f80750eb2054c041407580364264905808500ea02e45a34075a13202140f4801b0022025c23e846500ea0ce4044808f06de0dc40099105172d0226042847d2132004435381e880eb000c5758b3f169202fc03a8317052d021600d8011012e024c84c847d08ca482c32f824d010a000c2818af916ee042c5a4408580062d1c57b8b75172606f446c4083a28e028428c407ba41618140488924809702443024011803e029c0918093039211f4008804b0c5202ac28c404b83923b8c492804a805300a421684430e02367a014c085005210bc2018d9c8097048c00c82f7031a078c07680828023007c05381230032024c84c80c905ee0044492818d01da02243af8fe68023029c0e4801f0126048c005804905ee18a4025847d00f619540088135093501ee04980a7003e048c17b833f0092032400c80970392426423e84cb009603742af807b0e0e03d203dc4c70016482c490862500f619fc8ee855680f7144c28a8497039a030c03d40dd924a0634076808913ad029e05380c983923b8c06385e90126007c140804907de04b2063c01f018e024c0e4847d003e02ae3de80c8815313fc00d40a7a132024c00f818b0155025e04981c9003e40fa049c003003e1e4c23e92f902d6025c00c809301c2072484c920b01ba441405480a711620aac8e781b51e89037623e801f23aa0f041eb40a1a156076204bc093003e0302049c093003e22ac124847d25f21462049c47d003e048c024824525f2484c28c408f8036000c9058075012e2e245a48b9316ee06f43a682cd072501d619c849480b7092c033401f81ce016c00f80032416186c30280a101d6441403e807501c609e4905926d01ce016c04980690b56023a050c07d002a024c05080e724160c1408e89a9160d016e03e80931132016c07680dd194a132400182bc81db482c4e940cd87d63d7a02dc07d01d6038c07380750126132402d80cd01da217488287530a1615441de8279046a03ec428800681db482c02d88df039e037626485ca819b024c26487188127039c04980190069024e0738093019a0be41f940cd81da03c404980dd0ae2490c03e88ff00e601d407380eb01e603340e785af131248dc402815901f1033604980cc81e303c4079c09301ce186a078c0ed012619ec345807d01ce03ac03a80e30d1a03c48a680f3039e083c42e810701f7000c24440f990860472079d1050d1a09e417d40f181ce0bbc1f9409380fa01cc03a80e301d613243e2805b0e1615ac04980f305de03c412f40f381d61f14882807d00ea038c34682790992434c00a85a701da23fc07382fb039e0c74084865e81db03b434187c481db000c3419243176201f4039807501ce03ac85580f30bca) (ReplayFast.packedGroup 5 0x22000c04323fe000c88280251432012c23c802b008e00cc1a48001009b00cc0b9802923fe1e8c03d805100a605e405284a8808f44148ff8a190006006c00583b51ab1010e286803ba3fe000c8828019001e001427f8037804a17dc00d4005800a0b92017c005102d00b60028056804f00140134021800a0082012c005144d005e0028bc680170014005800f00324b1492d8ca5000208a4125924906ce005c4788f790d0e0192005c02f004a002c01b802d007632946de403b801625346fa840319fa094c0d5803b00ba37b201bc28b006d00ee9119251042500de21d802b085e00bc0008025001600b402483eb1d2a307c749402f8b5a48e4012400b9cd2002a016c04d005a0eac1f68d60805b37c41458e9c804b00940218c57001500960128def086e00ac2158de9183e022a012c5ef0059002e0008043077a411c01285750aee01642a9851d269e071483c84dd00f206c40a7873100160f4406c4001800200bc0ee8008805f00040ee86c50546011a000cca5000214840154001800a00dc6528e8d1d421acc3628047258a003c0008e9b232a154440b4001806e32947468ea10d661b14023803b1d3200bc0008e36808f08a402d402f894a3a34359925b001e094c317806707d602046de8e93204e110c0178e94807700dc65286c51d1a3a84359803b008e496c2668105001e494474d84b50de22ee48828128807700dc65286c51d1a3a843598e37097a050c0008d131d35000674680011b7a330c021800f01d210ac0398e948003050c25e86b302ce00043bf88330ada100c3788d1f258a003a01bcca51d3900be2eb850908221f9c408930c805b003c221843b25e63de40158c1f07d63d6a00fc8bf02c5003e9168f7f057a01dc0664005801e007c002805500761ed403090751d723b9200fc005005e00b2007c347000a007c652806f0bd9001604280370c2a4b7c00182bf003e32942f292df0eba000c01b801f0926001403081470f250016002800f057100960128058812700a4011c0931ad602546ba90551986448c0228cff012e35b42168d7109a2008a04bc5a90bbe00e204ac0951a42024c6528d6a812b17bc0ee80931ad61dbc037823281270fdc6b94007800e0e5a042c75d0109001e00d80070a062d243439318800f02a400340918d062a948ef801906f9019682b8064811f007c2ce4089803230b2016c01f0059021e00f85f0810b007c8714083803e036a036c003017901060368013013e0102040c24300520922008c5f7002101fe8828058801300240cd407d80123742036c00900d90146004805080f700248d840798012171203bc009052501d6004808080e7))) (q (q (ReplayFast.packedGroup 4 0x441402c8011000602441f9861b0092313c1e5862b0912001c00d801306720dbc0064011806a4c12006c0411bc500268828059000a313c1f94005a20a000c002800900b200341cc80d30bbe02640478068801b006400680150a1900360048003000a441402c8c0f0bbe0b7c01c4009801202b4038870f0b4e04bc04382f900d100263a980190012143400a856280131d4c00c850d05be0054041400580160112000d105000642640008005002200f400b8b6d00d611e400682cb09fe02745dc8b970aa60022006c017007a11e40358327066a0cac0338b29001a2eb44d58b0b0c1e0e7c0f68080801b005c01e847900d606ec27c900317861dc44c38eeb1c5e003458540118a060012004c00b0da20064456400580064414012804b08f200ac0109105004a012c84c89f5037e0004514874d003600140c3832d13c626ac4ea860f016e0072002c003220a009402584790036002c84c89f5037e000451485cd07b6240430784fd09ee17bc4ea8a19144242fc2a980ff0796013a000c003220a000402f800e800300040029105006d0016882806b0022009a000c0430002002401d802309fe000c3ac91ff213244145af832b164a1a7c002800f011200c2002d10523fe0012004c043069247fc001910500124c94019804d02e613e45d940098052) (ReplayFast.packedGroup 3 0xda006c003001e0014144801f006d002e00483f300ea17b2004c007000600a420f8f58800f001400480070092000c02f800f0d8a0a8c01740078012001c002800305f236c402f800f051a058a004c0050011001e00280070013017c1f94007800a017c0058009000a000c003400b828605040248092800f003c00380a300350026001800907e601240068de10286002c00d400d8006184a004c00500bd001e02585f5005900160068009000a01fc1f98007000a004417c871880230124002800700fe186c00890b501f100460028011000e441400186d922f2215c26c862b02da0942006c005088a001e2a88547000a)) (q (ReplayFast.packedGroup 1 0x1c2f68063007e01b4001800f000217e400d801f02820a2468f40018012001c2f6808d00fa0034000800a801b000c0078005001201b40068d1f0282) (ReplayFast.packedGroup 0 0x1402f8007001217b4046807d0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26263 : (runProg 6 (evenMask 217) (s26263,get4 s26263 0) p26263).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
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
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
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
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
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
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h76 h86 h88 h90 h94 h100 h102 h108 h112 h116
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s26263 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3730,Z7757,(R u1 Z5 1)⟩,⟨Z952,(R (R Z5027 u76 76) u102 102),Z952,Z952⟩,⟨(R u36 Z1837 36),(R Z6047 u88 88),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R Z2801 u86 86),Z6980,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z4080 u76 76),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u22 Z1090 22),Z5190,(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨(R u112 Z2076 112),(R Z6398 u88 88),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3003,(R Z7191 u94 94),Z3003,Z3003⟩⟩,⟨⟨(R u65 Z437 65),(R Z4596 u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1338 90),Z5492,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u44 Z2258 44),(R Z6720 u94 94),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3202,(R Z7423 u94 94),Z3202,Z3202⟩⟩,⟨⟨Z712,Z4877,Z712,Z712⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5800 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2532 113),(R Z6835 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3420,(R (R Z7565 u88 88) u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3823,Z7813,(R u65 Z34 65)⟩,⟨Z980,(R Z5046 u76 76),Z980,Z980⟩,⟨Z1927,(R Z6126 u94 94),Z1927,Z1927⟩,⟨(R u127 Z2850 127),(R Z7006 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z262,Z4142,Z262,Z262⟩,⟨(R Z1177 u88 88),Z5256,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2137 44),(R Z6503 u94 94),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3056 127),(R Z7214 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u90 Z495 90),Z4704,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1390,Z5635,Z1390,Z1390⟩,⟨(R Z2343 u111 111),Z6752,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u63 Z3235 63),Z7459,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4910 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1659,Z5827,Z1659,Z1659⟩,⟨(R u49 Z2549 49),(R Z6866 u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3496,Z7645,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3873,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1017 u88 88),Z5095,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z1943,Z6211,Z1943,Z1943⟩,⟨Z2899,Z7074,Z2899,Z2899⟩⟩,⟨⟨(R u79 Z328 79),Z4328,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u22 Z1197 22),Z5287,(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2155,Z6563,Z2155,Z2155⟩,⟨(R Z3119 u116 116),(R Z7262 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u44 Z580 44),Z4757,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u90 Z1424 90),(R Z5718 u102 102),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2370 u48 48),(R Z6779 u88 88),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R (R Z7518 u88 88) u94 94),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4932 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1762 u100 100),Z5861,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2633 113),(R Z6906 u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3591,(R Z7690 u94 94),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4000,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1072 u86 86),Z5146,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2028 u111 111),(R Z6338 u116 116),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u113 Z2956 113),Z7131,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z383,Z4492,Z383,Z383⟩,⟨Z1273,Z5432,Z1273,Z1273⟩,⟨(R Z2188 u108 108),(R Z6663 u116 116),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3165 127),(R Z7332 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z671,Z4811,Z671,Z671⟩,⟨Z1499,Z5740,Z1499,Z1499⟩,⟨(R u112 Z2495 112),(R (R Z6803 u88 88) u116 116),(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R Z7539 u88 88),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨(R u22 Z877 22),(R Z4989 u76 76),(R u22 Z877 22),(R u22 Z877 22)⟩,⟨(R u36 Z1821 36),(R Z5987 u94 94),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2733 113),(R Z6947 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3641,(R Z7722 u94 94),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3739,Z7765,(R u65 Z21 65)⟩,⟨Z967,(R Z5031 u76 76),Z967,Z967⟩,⟨Z1880,Z6063,Z1880,Z1880⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6985 u94 94),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4096 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u22 Z1094 22),(R Z5213 u102 102),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2107,(R Z6451 u94 94),Z2107,Z2107⟩,⟨Z3008,(R Z7199 u116 116),Z3008,Z3008⟩⟩,⟨⟨(R u65 Z447 65),(R Z4620 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1343,Z5507,Z1343,Z1343⟩,⟨Z2300,Z6727,Z2300,Z2300⟩,⟨Z3211,Z7430,Z3211,Z3211⟩⟩,⟨⟨(R Z720 u94 94),Z4884,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1617,(R Z5805 u102 102),Z1617,Z1617⟩,⟨(R u113 Z2536 113),Z6839,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3454,(R Z7582 u94 94),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3830,(R Z7841 u116 116),(R u1 Z38 1)⟩,⟨Z984,(R Z5056 u76 76),Z984,Z984⟩,⟨Z1931,(R Z6158 u116 116),Z1931,Z1931⟩,⟨Z2871,(R Z7013 u116 116),Z2871,Z2871⟩⟩,⟨⟨Z284,Z4160,Z284,Z284⟩,⟨(R u22 Z1184 22),Z5261,(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2141,(R (R Z6522 u94 94) u116 116),Z2141,Z2141⟩,⟨(R u127 Z3063 127),(R Z7238 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z507 u76 76),Z4732,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1399,Z5652,Z1399,Z1399⟩,⟨Z2348,Z6756,Z2348,Z2348⟩,⟨(R u63 Z3244 63),Z7488,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4915 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5835,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2573 113),(R Z6881 u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3531,Z7650,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3878,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1021 u88 88) u116 116),Z5120,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z1977,Z6225,Z1977,Z1977⟩,⟨(R (R Z2911 u88 88) u116 116),(R (R Z7084 u88 88) u94 94),(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨(R u79 Z340 79),Z4352,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1201,Z5295,Z1201,Z1201⟩,⟨Z2169,Z6587,Z2169,Z2169⟩,⟨(R (R Z3123 u108 108) u116 116),Z7276,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z621 15),Z4766,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u90 Z1435 90),(R Z5723 u102 102),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u112 Z2378 112),Z6784,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u63 Z3269 63),(R Z7522 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R Z4953 u76 76),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R u36 Z1773 36),Z5954,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2645 u116 116),Z6910,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3613,(R Z7695 u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z158,Z4024,Z158,Z158⟩,⟨(R u22 Z1078 22),(R Z5159 u102 102),(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z2033,(R Z6354 u88 88),Z2033,Z2033⟩,⟨Z2977,Z7159,Z2977,Z2977⟩⟩,⟨⟨Z394,(R Z4520 u102 102),Z394,Z394⟩,⟨(R u90 Z1317 90),Z5447,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2231,Z6695,Z2231,Z2231⟩,⟨Z3183,(R Z7346 u94 94),Z3183,Z3183⟩⟩,⟨⟨Z690,(R Z4850 u102 102),Z690,Z690⟩,⟨(R u22 Z1508 22),Z5750,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u112 (R Z2504 u111 111) 112),(R Z6815 u116 116),(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,⟨Z3324,(R Z7546 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u90 Z910 90),(R (R Z5003 u76 76) u102 102),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u36 Z1825 36),Z5999,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2744 113),(R Z6951 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3672,(R (R Z7731 u94 94) u116 116),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3746,(R Z7773 u116 116),(R u65 Z25 65)⟩,⟨Z972,(R Z5036 u76 76),Z972,Z972⟩,⟨Z1896,(R Z6091 u116 116),Z1896,Z1896⟩,⟨(R u63 Z2826 63),(R Z6991 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4110 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1129,Z5236,Z1129,Z1129⟩,⟨Z2113,Z6462,Z2113,Z2113⟩,⟨Z3018,(R Z7205 u88 88),Z3018,Z3018⟩⟩,⟨⟨Z459,Z4648,Z459,Z459⟩,⟨Z1370,Z5601,Z1370,Z1370⟩,⟨Z2326,Z6731,Z2326,Z2326⟩,⟨Z3224,(R Z7435 u94 94),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z726 15),Z4895,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1629,(R Z5810 u102 102),Z1629,Z1629⟩,⟨Z2541,(R Z6845 u116 116),Z2541,Z2541⟩,⟨Z3462,(R Z7634 u94 94),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3847,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z988,Z5066,Z988,Z988⟩,⟨Z1935,(R Z6178 u88 88),Z1935,Z1935⟩,⟨Z2878,Z7032,Z2878,Z2878⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4184,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1189,Z5266,Z1189,Z1189⟩,⟨Z2146,Z6534,Z2146,Z2146⟩,⟨(R u44 Z3085 44),(R (R Z7245 u94 94) u116 116),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4740 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1403,Z5660,Z1403,Z1403⟩,⟨Z2356,Z6763,Z2356,Z2356⟩,⟨(R u127 Z3250 127),(R Z7505 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z4922 u76 76),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5841,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2577 113),(R Z6887 u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3559,Z7665,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3882,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u22 Z1027 22),Z5131,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z2002,(R Z6250 u94 94),Z2002,Z2002⟩,⟨(R u49 Z2932 49),(R Z7091 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z346 79),Z4366,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1248,Z5301,Z1248,Z1248⟩,⟨Z2179,Z6598,Z2179,Z2179⟩,⟨(R u63 Z3140 63),(R Z7290 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4777,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1464,Z5727,Z1464,Z1464⟩,⟨(R u112 Z2386 112),Z6791,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u127 Z3292 127),(R Z7527 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4963 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1809,Z5963,Z1809,Z1809⟩,⟨(R u36 Z2667 36),(R Z6921 u94 94),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3617,(R (R Z7702 u94 94) u116 116),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z162,Z4044,Z162,Z162⟩,⟨(R u22 Z1082 22),(R Z5164 u102 102),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2040,(R Z6371 u88 88),Z2040,Z2040⟩,⟨(R Z2990 u26 26),(R Z7170 u116 116),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z403 u88 88),Z4536,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u90 Z1324 90),Z5462,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z6706 u116 116),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3194,(R Z7395 u116 116),Z3194,Z3194⟩⟩,⟨⟨Z695,Z4856,Z695,Z695⟩,⟨(R u22 Z1515 22),(R Z5790 u102 102),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u49 Z2524 49),Z6825,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3392,(R Z7551 u88 88),Z3392,Z3392⟩⟩,⟨⟨Z925,(R Z5009 u76 76),Z925,Z925⟩,⟨(R u44 (R u36 Z1829 36) 44),Z6015,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u22 Z2762 22),(R (R Z6956 u88 88) u116 116),(R u22 Z2762 22),(R u22 Z2762 22)⟩,⟨Z3684,(R Z7738 u116 116),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3765,Z7792,(R u65 Z29 65)⟩,⟨Z976,(R Z5041 u76 76),Z976,Z976⟩,⟨(R Z1920 u102 102),Z6110,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2841 127),Z6997,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4120 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1167,Z5244,Z1167,Z1167⟩,⟨Z2133,Z6490,Z2133,Z2133⟩,⟨(R u127 Z3045 127),(R Z7209 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z484 u26 26),Z4676,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1382,(R Z5620 u102 102),Z1382,Z1382⟩,⟨Z2330,Z6746,Z2330,Z2330⟩,⟨(R Z3228 u94 94),Z7444,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z734 15),Z4903,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1654 u88 88) u94 94),Z5817,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u49 Z2545 49),(R Z6853 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3488,(R (R Z7640 u94 94) u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z998,Z5071,Z998,Z998⟩,⟨Z1939,Z6195,Z1939,Z1939⟩,⟨Z2883,(R Z7050 u116 116),Z2883,Z2883⟩⟩,⟨⟨(R u15 Z309 15),Z4250,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u22 Z1193 22),(R Z5282 u102 102),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨(R u44 Z2150 44),Z6555,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3093,Z7249,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z556 79),(R Z4749 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1413,Z5692,Z1413,Z1413⟩,⟨Z2366,Z6767,Z2366,Z2366⟩,⟨(R u127 Z3256 127),(R Z7511 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4928 u76 76) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1758,Z5852,Z1758,Z1758⟩,⟨(R u49 Z2598 49),Z6900,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3575,Z7683,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3915,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1064,(R Z5139 u102 102),Z1064,Z1064⟩,⟨Z2009,(R Z6306 u94 94),Z2009,Z2009⟩,⟨(R u113 Z2947 113),(R Z7118 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z377,Z4464,Z377,Z377⟩,⟨(R u90 Z1264 90),Z5306,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2183 u108 108),Z6647,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3154 127),Z7305,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4783,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1494 u94 94),Z5732,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6796 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R Z7532 u88 88),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4982 u76 76) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1815 u100 100),Z5978,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2707 49),Z6936,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3632,(R (R Z7709 u94 94) u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4064 u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u22 Z1086 22),Z5176,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u36 Z2049 36),(R (R Z6390 u88 88) u116 116),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2997,(R Z7177 u94 94),Z2997,Z2997⟩⟩,⟨⟨(R u1 Z414 1),Z4550,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1334 90),(R Z5479 u102 102),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u44 (R u36 Z2251 36) 44),Z6714,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨Z3198,(R (R Z7408 u88 88) u116 116),Z3198,Z3198⟩⟩,⟨⟨Z704,(R Z4871 u102 102),Z704,Z704⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5795 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2528 113),(R Z6830 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3399,(R (R Z7561 u88 88) u116 116),Z3399,Z3399⟩⟩,⟨⟨Z948,(R (R Z5022 u76 76) u102 102),Z948,Z948⟩,⟨(R u44 (R u36 Z1833 36) 44),Z6026,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u22 Z2773 22),Z6973,(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3701,Z7744,Z3701,Z3701⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3733,Z7758,(R u1 Z18 1)⟩,⟨Z961,(R (R Z5028 u76 76) u102 102),Z961,Z961⟩,⟨(R u44 (R u36 Z1838 36) 44),Z6054,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6982 u94 94),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z194,(R (R Z4086 u76 76) u102 102),Z194,Z194⟩,⟨(R u22 Z1091 22),Z5191,(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z6399 u88 88),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u90 Z3004 90),Z7192,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4600 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R u90 Z1339 90) u94 94),Z5493,(R (R u90 Z1339 90) u94 94),(R (R u90 Z1339 90) u94 94)⟩,⟨(R u44 (R u36 Z2262 36) 44),Z6721,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨Z3203,Z7424,Z3203,Z3203⟩⟩,⟨⟨Z715,Z4878,Z715,Z715⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5801 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2533 113),(R (R Z6836 u94 94) u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3434,(R Z7566 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z35,Z3826,(R Z7815 u116 116),Z35⟩,⟨Z981,(R Z5049 u76 76),Z981,Z981⟩,⟨Z1928,Z6131,Z1928,Z1928⟩,⟨(R u127 Z2852 127),Z7007,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u22 Z263 22),Z4146,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R Z1179 u88 88),Z5257,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 Z2138 44),(R Z6507 u94 94),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3057 127),(R Z7227 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u90 Z502 90),Z4708,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1392,Z5636,Z1392,Z1392⟩,⟨(R Z2344 u111 111),(R Z6753 u94 94),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u63 Z3238 63),Z7466,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4912 u76 76) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5829,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2550 49),(R Z6871 u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3510,Z7646,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3874,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1018 u88 88) u116 116),Z5099,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z1944,Z6219,Z1944,Z1944⟩,⟨(R (R Z2907 u88 88) u116 116),Z7078,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4336 u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u22 Z1198 22),Z5289,(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2156,Z6566,Z2156,Z2156⟩,⟨(R Z3120 u108 108),Z7263,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4759 u102 102),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1429,(R Z5719 u102 102),Z1429,Z1429⟩,⟨(R Z2371 u48 48),Z6781,(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨(R u63 Z3265 63),(R (R (R Z7519 u88 88) u94 94) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4934 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1763 u102 102),Z5862,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2634 113),Z6907,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3593,(R Z7691 u94 94),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4006,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1074 u86 86),Z5147,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2029 u111 111),Z6342,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u113 Z2958 113),Z7133,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z386,Z4496,Z386,Z386⟩,⟨Z1274,Z5436,Z1274,Z1274⟩,⟨Z2189,Z6667,Z2189,Z2189⟩,⟨(R u127 Z3166 127),(R Z7340 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z676,Z4812,Z676,Z676⟩,⟨(R u22 Z1502 22),Z5741,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u112 (R (R Z2501 u108 108) u111 111) 112),(R Z6804 u88 88),(R u112 (R (R Z2501 u108 108) u111 111) 112),(R u112 (R (R Z2501 u108 108) u111 111) 112)⟩,⟨Z3317,(R Z7542 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R Z888 u26 26),(R Z4990 u76 76),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u36 Z1822 36),Z5991,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2738 113),(R (R Z6948 u88 88) u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3642,(R (R Z7727 u94 94) u116 116),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3741,(R Z7766 u116 116),(R u65 Z22 65)⟩,⟨Z969,(R Z5033 u76 76),Z969,Z969⟩,⟨Z1892,Z6066,Z1892,Z1892⟩,⟨Z2806,(R Z6986 u94 94),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z225 65),(R Z4098 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u22 Z1095 22),Z5215,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2108,Z6454,Z2108,Z2108⟩,⟨(R u90 Z3009 90),Z7200,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u65 Z449 65),Z4624,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1364,Z5508,Z1364,Z1364⟩,⟨Z2317,(R Z6728 u116 116),Z2317,Z2317⟩,⟨Z3214,(R Z7431 u116 116),Z3214,Z3214⟩⟩,⟨⟨(R Z721 u94 94),Z4886,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1618,(R Z5806 u102 102),Z1618,Z1618⟩,⟨(R u113 Z2537 113),Z6840,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3455,(R (R Z7585 u94 94) u116 116),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3831,Z7842,(R u1 Z40 1)⟩,⟨Z985,Z5061,Z985,Z985⟩,⟨Z1932,(R Z6159 u116 116),Z1932,Z1932⟩,⟨Z2872,Z7014,Z2872,Z2872⟩⟩,⟨⟨(R Z294 u86 86),Z4164,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u22 Z1185 22),Z5262,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2142,(R (R Z6523 u94 94) u116 116),Z2142,Z2142⟩,⟨Z3068,(R Z7239 u94 94),Z3068,Z3068⟩⟩,⟨⟨Z512,(R Z4734 u76 76),Z512,Z512⟩,⟨Z1400,(R Z5654 u102 102),Z1400,Z1400⟩,⟨Z2353,Z6757,Z2353,Z2353⟩,⟨(R u63 Z3247 63),(R (R Z7501 u88 88) u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4918 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5836,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2574 113),(R Z6882 u116 116),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3536,Z7651,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z87,Z3879,Z87,Z87⟩,⟨(R (R Z1022 u88 88) u116 116),Z5125,(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z1978,Z6227,Z1978,Z1978⟩,⟨Z2912,(R Z7085 u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z341 79),Z4360,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1202,Z5296,Z1202,Z1202⟩,⟨Z2170,(R Z6590 u116 116),Z2170,Z2170⟩,⟨Z3124,(R Z7280 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z622 15),Z4769,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1445 u76 76),(R Z5724 u102 102),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2380,Z6785,Z2380,Z2380⟩,⟨(R u63 Z3271 63),(R Z7523 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z4955 u76 76),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R u36 Z1774 36),Z5958,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨Z2656,(R Z6914 u116 116),Z2656,Z2656⟩,⟨Z3614,(R Z7696 u94 94),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4028,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u22 Z1079 22),(R Z5160 u102 102),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2034,(R (R Z6358 u88 88) u94 94),Z2034,Z2034⟩,⟨Z2986,Z7162,Z2986,Z2986⟩⟩,⟨⟨Z397,Z4524,Z397,Z397⟩,⟨(R u90 Z1318 90),(R Z5455 u102 102),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R (R Z2236 u108 108) u111 111),Z6698,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3184,(R (R Z7350 u94 94) u116 116),Z3184,Z3184⟩⟩,⟨⟨Z691,Z4851,Z691,Z691⟩,⟨(R u22 Z1509 22),Z5751,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u112 (R (R Z2505 u108 108) u111 111) 112),Z6819,(R u112 (R (R Z2505 u108 108) u111 111) 112),(R u112 (R (R Z2505 u108 108) u111 111) 112)⟩,⟨Z3325,(R Z7548 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R Z913 u86 86),(R Z5004 u76 76),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z6003,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u113 Z2745 113),(R Z6952 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3677,(R Z7732 u94 94),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3747,Z7774,(R u65 Z26 65)⟩,⟨Z973,(R Z5037 u76 76),Z973,Z973⟩,⟨Z1911,Z6094,Z1911,Z1911⟩,⟨(R u127 Z2834 127),Z6992,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4112 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1130,(R Z5238 u102 102),Z1130,Z1130⟩,⟨Z2115,Z6466,Z2115,Z2115⟩,⟨(R u63 Z3025 63),(R Z7206 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z472,Z4652,Z472,Z472⟩,⟨Z1371,Z5605,Z1371,Z1371⟩,⟨Z2327,Z6733,Z2327,Z2327⟩,⟨(R Z3225 u94 94),(R Z7437 u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u15 Z728 15),Z4896,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1630,(R Z5814 u102 102),Z1630,Z1630⟩,⟨(R u49 Z2542 49),Z6846,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3464,(R Z7635 u94 94),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3848,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z989,Z5067,Z989,Z989⟩,⟨Z1936,Z6186,Z1936,Z1936⟩,⟨Z2880,(R Z7034 u116 116),Z2880,Z2880⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4186,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1190,Z5267,Z1190,Z1190⟩,⟨(R u44 Z2147 44),Z6535,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3086,(R Z7246 u94 94),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4742 u76 76) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1404,Z5661,Z1404,Z1404⟩,⟨Z2357,Z6764,Z2357,Z2357⟩,⟨(R u127 Z3252 127),(R Z7508 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z758,(R Z4924 u76 76),Z758,Z758⟩,⟨Z1712,Z5842,Z1712,Z1712⟩,⟨(R Z2593 u116 116),(R Z6890 u94 94),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3560,Z7666,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3883,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1031 22),Z5135,(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z2004,Z6286,Z2004,Z2004⟩,⟨(R u113 Z2940 113),(R (R Z7092 u88 88) u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z353,Z4368,Z353,Z353⟩,⟨(R Z1259 u26 26),Z5302,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2180,Z6615,Z2180,Z2180⟩,⟨(R u127 Z3151 127),(R Z7291 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4779,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1465,Z5729,Z1465,Z1465⟩,⟨(R u112 Z2387 112),Z6792,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R (R Z7528 u88 88) u116 116),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4964 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1812 u100 100),Z5970,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2700,Z6930,Z2700,Z2700⟩,⟨Z3618,(R Z7703 u94 94),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z173,(R Z4050 u76 76),Z173,Z173⟩,⟨(R u22 Z1083 22),Z5166,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u36 Z2042 36),(R Z6375 u88 88),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R Z2991 u26 26),Z7172,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R Z404 u88 88),Z4542,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u90 Z1328 90),(R Z5474 u102 102),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2241 u111 111),(R Z6707 u116 116),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3195,(R Z7399 u88 88),Z3195,Z3195⟩⟩,⟨⟨Z696,Z4857,Z696,Z696⟩,⟨Z1516,(R Z5791 u102 102),Z1516,Z1516⟩,⟨(R u113 Z2525 113),(R Z6826 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3393,(R Z7553 u88 88),Z3393,Z3393⟩⟩,⟨⟨Z926,(R Z5010 u76 76),Z926,Z926⟩,⟨(R u36 Z1830 36),(R Z6018 u116 116),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2767,(R Z6957 u88 88),Z2767,Z2767⟩,⟨Z3686,Z7739,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3771,(R Z7794 u116 116),(R u65 Z30 65)⟩,⟨Z977,(R Z5042 u76 76),Z977,Z977⟩,⟨(R Z1922 u102 102),(R Z6114 u88 88),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2846 127),(R Z6998 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z244,Z4122,Z244,Z244⟩,⟨Z1168,Z5245,Z1168,Z1168⟩,⟨Z2134,(R Z6494 u94 94),Z2134,Z2134⟩,⟨(R u127 Z3049 127),(R Z7211 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z485 u26 26),Z4684,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1387,(R Z5623 u102 102),Z1387,Z1387⟩,⟨Z2338,Z6748,Z2338,Z2338⟩,⟨(R Z3229 u94 94),(R Z7450 u116 116),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4904 u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1655 u94 94),Z5818,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2546 49),Z6854,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3489,(R Z7641 u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3864,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z999,Z5072,Z999,Z999⟩,⟨Z1940,Z6198,Z1940,Z1940⟩,⟨Z2884,Z7052,Z2884,Z2884⟩⟩,⟨⟨(R u15 Z315 15),Z4318,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u22 Z1194 22),(R Z5283 u102 102),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨(R u44 Z2151 44),(R Z6558 u116 116),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3101,Z7250,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z557 79),(R Z4750 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1414,Z5706,Z1414,Z1414⟩,⟨Z2367,(R Z6768 u94 94),Z2367,Z2367⟩,⟨(R u127 Z3257 127),(R (R Z7512 u88 88) u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4929 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5854,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2607 49),Z6902,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3578,(R Z7685 u116 116),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3976 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1065,Z5140,Z1065,Z1065⟩,⟨(R Z2024 u111 111),Z6310,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u113 Z2952 113),(R Z7122 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z378,Z4466,Z378,Z378⟩,⟨(R u90 Z1265 90),Z5310,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2184 u108 108),Z6650,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3162 127),(R Z7308 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4802,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1495 u94 94),Z5735,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6797 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3297 127),(R Z7535 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4983 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1817,Z5982,Z1817,Z1817⟩,⟨(R u113 Z2727 113),Z6937,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3635,(R Z7710 u94 94),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4072 u76 76),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u22 Z1087 22),Z5177,(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨(R u112 Z2064 112),(R (R Z6391 u88 88) u116 116),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u90 Z2998 90),(R Z7185 u116 116),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u1 Z415 1),Z4552,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R u90 Z1335 90) u94 94),Z5481,(R (R u90 Z1335 90) u94 94),(R (R u90 Z1335 90) u94 94)⟩,⟨(R u44 Z2252 44),Z6716,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3199,(R Z7409 u88 88),Z3199,Z3199⟩⟩,⟨⟨Z706,(R Z4873 u102 102),Z706,Z706⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5796 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2529 113),(R Z6831 u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3412,(R Z7562 u88 88),Z3412,Z3412⟩⟩,⟨⟨Z949,(R (R Z5023 u76 76) u102 102),Z949,Z949⟩,⟨(R u36 Z1834 36),Z6030,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2781,Z6974,Z2781,Z2781⟩,⟨Z3703,Z7746,Z3703,Z3703⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3735,(R Z7763 u116 116),(R u65 Z19 65)⟩,⟨Z964,(R Z5029 u76 76),Z964,Z964⟩,⟨Z1871,(R Z6058 u94 94),Z1871,Z1871⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6983 u94 94),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4088 u76 76) u102 102),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u22 Z1092 22),Z5192,(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2084,Z6411,Z2084,Z2084⟩,⟨(R u90 Z3006 90),Z7193,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4604 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R u90 Z1340 90) u94 94),Z5500,(R (R u90 Z1340 90) u94 94),(R (R u90 Z1340 90) u94 94)⟩,⟨(R (R u44 Z2265 44) u48 48),Z6722,(R (R u44 Z2265 44) u48 48),(R (R u44 Z2265 44) u48 48)⟩,⟨Z3208,Z7426,Z3208,Z3208⟩⟩,⟨⟨(R Z718 u94 94),Z4880,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5802 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2534 113),(R Z6837 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3451,(R Z7567 u94 94),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3827,Z7828,(R u1 Z36 1)⟩,⟨Z982,(R Z5054 u76 76),Z982,Z982⟩,⟨Z1929,Z6142,Z1929,Z1929⟩,⟨Z2855,Z7009,Z2855,Z2855⟩⟩,⟨⟨(R u22 Z267 22),Z4148,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R Z1180 u88 88),(R Z5259 u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2139 44),(R Z6510 u94 94),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u127 Z3061 127),(R Z7235 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u90 Z504 90),Z4724,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1393,Z5637,Z1393,Z1393⟩,⟨(R Z2345 u111 111),Z6754,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u63 Z3239 63),Z7472,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4913 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5830,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2551 49),Z6872,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3527,Z7648,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1019 u88 88) u116 116),Z5116,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z1948,(R Z6222 u116 116),Z1948,Z1948⟩,⟨(R (R Z2908 u88 88) u116 116),Z7080,(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩⟩,⟨⟨(R u79 Z334 79),Z4340,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1199,Z5290,Z1199,Z1199⟩,⟨Z2167,Z6571,Z2167,Z2167⟩,⟨(R (R Z3121 u108 108) u116 116),Z7270,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u44 Z585 44),Z4761,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u90 Z1431 90),(R Z5720 u102 102),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u112 Z2375 112),(R Z6782 u94 94),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u63 Z3266 63),(R (R Z7520 u88 88) u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z4935 u76 76),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1765,Z5866,Z1765,Z1765⟩,⟨(R u113 Z2635 113),Z6908,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3594,(R Z7693 u94 94),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z141,Z4008,Z141,Z141⟩,⟨Z1075,(R Z5157 u102 102),Z1075,Z1075⟩,⟨Z2030,Z6346,Z2030,Z2030⟩,⟨Z2961,Z7135,Z2961,Z2961⟩⟩,⟨⟨Z390,Z4510,Z390,Z390⟩,⟨Z1287,Z5441,Z1287,Z1287⟩,⟨(R u44 Z2191 44),Z6670,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3177,Z7341,Z3177,Z3177⟩⟩,⟨⟨Z688,Z4827,Z688,Z688⟩,⟨Z1503,Z5744,Z1503,Z1503⟩,⟨(R u112 (R (R Z2502 u108 108) u111 111) 112),(R Z6805 u88 88),(R u112 (R (R Z2502 u108 108) u111 111) 112),(R u112 (R (R Z2502 u108 108) u111 111) 112)⟩,⟨Z3318,(R (R Z7543 u88 88) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u90 Z904 90),(R Z4991 u76 76),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u44 (R u36 Z1823 36) 44),Z5994,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u113 Z2739 113),(R Z6949 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3661,(R Z7728 u94 94),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3742,(R Z7767 u116 116),(R u65 Z23 65)⟩,⟨Z970,(R Z5034 u76 76),Z970,Z970⟩,⟨Z1893,Z6078,Z1893,Z1893⟩,⟨(R u63 Z2814 63),(R (R Z6989 u94 94) u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4100 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u22 Z1096 22),Z5219,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2110,Z6455,Z2110,Z2110⟩,⟨(R u90 Z3010 90),(R Z7203 u88 88),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u65 Z450 65),Z4628,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1366,(R Z5599 u102 102),Z1366,Z1366⟩,⟨Z2318,Z6729,Z2318,Z2318⟩,⟨Z3217,Z7432,Z3217,Z3217⟩⟩,⟨⟨(R Z722 u94 94),Z4889,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1627,(R Z5808 u102 102),Z1627,Z1627⟩,⟨(R u113 Z2538 113),Z6841,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3456,(R Z7594 u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3832,(R Z7849 u116 116),(R u1 Z41 1)⟩,⟨Z986,Z5062,Z986,Z986⟩,⟨Z1933,Z6163,Z1933,Z1933⟩,⟨Z2875,(R Z7019 u116 116),Z2875,Z2875⟩⟩,⟨⟨(R Z295 u102 102),Z4168,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u22 Z1186 22),Z5263,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2144,(R Z6526 u94 94),Z2144,Z2144⟩,⟨Z3071,(R Z7240 u94 94),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z518 15),(R Z4736 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1401,Z5655,Z1401,Z1401⟩,⟨Z2354,(R Z6761 u116 116),Z2354,Z2354⟩,⟨(R u127 Z3248 127),(R Z7502 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4919 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5837,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2575 113),Z6883,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3543,Z7653,Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z88,Z3880,Z88,Z88⟩,⟨Z1023,Z5127,Z1023,Z1023⟩,⟨Z1999,Z6234,Z1999,Z1999⟩,⟨(R u49 Z2920 49),(R Z7086 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z343 79),Z4362,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1235,Z5297,Z1235,Z1235⟩,⟨Z2171,(R Z6591 u116 116),Z2171,Z2171⟩,⟨(R u63 Z3127 63),(R Z7287 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4773,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1447,Z5725,Z1447,Z1447⟩,⟨Z2381,Z6789,Z2381,Z2381⟩,⟨(R u63 Z3273 63),(R Z7524 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z811,(R (R Z4957 u76 76) u102 102),Z811,Z811⟩,⟨Z1791,Z5959,Z1791,Z1791⟩,⟨(R u36 Z2664 36),Z6915,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3615,(R Z7697 u94 94),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4038,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u22 Z1080 22),(R Z5162 u102 102),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R u36 Z2036 36),(R Z6362 u88 88),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R Z2988 u26 26),Z7168,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R Z400 u88 88),Z4528,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1322 90),Z5457,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z6701 u116 116),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3188,(R Z7351 u94 94),Z3188,Z3188⟩⟩,⟨⟨Z693,Z4852,Z693,Z693⟩,⟨Z1510,Z5752,Z1510,Z1510⟩,⟨(R u49 Z2511 49),Z6821,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3327,(R (R Z7549 u88 88) u116 116),Z3327,Z3327⟩⟩,⟨⟨Z917,(R Z5005 u76 76),Z917,Z917⟩,⟨(R u44 (R u36 Z1827 36) 44),Z6006,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨Z2750,(R Z6953 u88 88),Z2750,Z2750⟩,⟨Z3680,Z7733,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3756,(R Z7779 u116 116),(R u65 Z27 65)⟩,⟨Z974,(R Z5039 u76 76),Z974,Z974⟩,⟨(R Z1918 u102 102),Z6098,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2837 127),Z6993,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4116 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1153,Z5240,Z1153,Z1153⟩,⟨Z2121,Z6470,Z2121,Z2121⟩,⟨(R u63 Z3036 63),(R Z7207 u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z482 u26 26),Z4656,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1375,Z5606,Z1375,Z1375⟩,⟨Z2328,(R Z6734 u88 88),Z2328,Z2328⟩,⟨(R Z3226 u94 94),(R (R Z7441 u94 94) u116 116),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z730 15),Z4901,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1631,(R Z5815 u102 102),Z1631,Z1631⟩,⟨(R u49 Z2543 49),Z6847,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3465,(R Z7637 u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3849,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z990,Z5068,Z990,Z990⟩,⟨Z1937,(R Z6190 u94 94),Z1937,Z1937⟩,⟨Z2881,(R Z7035 u116 116),Z2881,Z2881⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4194,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1191,(R Z5278 u102 102),Z1191,Z1191⟩,⟨(R u44 Z2148 44),Z6539,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u44 Z3087 44),(R Z7247 u94 94),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4746 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1411,Z5662,Z1411,Z1411⟩,⟨Z2358,(R Z6765 u88 88),Z2358,Z2358⟩,⟨(R u127 Z3253 127),(R (R Z7509 u88 88) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4925 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u36 Z1723 36),Z5850,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2594,(R Z6898 u116 116),Z2594,Z2594⟩,⟨Z3561,(R Z7670 u116 116),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3884,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 Z1032 22),Z5136,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z2006,(R Z6294 u88 88),Z2006,Z2006⟩,⟨(R u113 Z2943 113),(R Z7093 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z375,Z4428,Z375,Z375⟩,⟨(R Z1260 u26 26),Z5304,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2181,(R Z6619 u116 116),Z2181,Z2181⟩,⟨(R u127 Z3152 127),Z7292,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4781,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1471,Z5730,Z1471,Z1471⟩,⟨(R u112 Z2390 112),(R Z6794 u88 88),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u127 Z3294 127),(R Z7529 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4965 u76 76),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1813 u100 100),(R Z5974 u88 88),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2701 49),(R Z6932 u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3619,(R Z7704 u94 94),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z179,(R Z4052 u76 76),Z179,Z179⟩,⟨(R u22 Z1084 22),Z5167,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u36 Z2043 36),(R Z6378 u88 88),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨Z2992,(R Z7174 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R Z405 u88 88),Z4544,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u90 Z1329 90),(R Z5475 u102 102),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u44 (R u36 Z2244 36) 44),Z6710,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨Z3196,(R (R Z7400 u88 88) u94 94),Z3196,Z3196⟩⟩,⟨⟨Z697,Z4858,Z697,Z697⟩,⟨(R u22 Z1520 22),(R Z5793 u102 102),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2526 113),Z6827,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3395,(R (R Z7554 u88 88) u116 116),Z3395,Z3395⟩⟩,⟨⟨Z935,(R Z5011 u76 76),Z935,Z935⟩,⟨(R u36 Z1831 36),(R Z6019 u116 116),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u22 Z2768 22),(R Z6958 u88 88),(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3688,Z7741,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3773,Z7801,(R u65 Z31 65)⟩,⟨Z978,(R Z5044 u76 76),Z978,Z978⟩,⟨Z1923,(R Z6115 u88 88),Z1923,Z1923⟩,⟨(R u127 Z2847 127),Z6999,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z247,Z4130,Z247,Z247⟩,⟨Z1171,Z5247,Z1171,Z1171⟩,⟨Z2135,(R Z6495 u94 94),Z2135,Z2135⟩,⟨(R u127 Z3050 127),(R (R Z7212 u88 88) u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u90 Z491 90),Z4688,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1388,Z5625,Z1388,Z1388⟩,⟨Z2339,Z6749,Z2339,Z2339⟩,⟨(R u63 Z3232 63),Z7451,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4908 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1656 u88 88) u94 94),Z5821,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u49 Z2547 49),Z6859,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3493,Z7643,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1004,Z5091,Z1004,Z1004⟩,⟨Z1941,Z6199,Z1941,Z1941⟩,⟨Z2885,(R Z7068 u88 88),Z2885,Z2885⟩⟩,⟨⟨(R u15 Z318 15),Z4322,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u22 Z1195 22),(R Z5284 u102 102),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨(R u44 Z2152 44),(R Z6559 u116 116),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3110,(R Z7254 u116 116),Z3110,Z3110⟩⟩,⟨⟨(R Z562 u76 76),Z4751,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u90 Z1421 90),Z5707,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2368,(R Z6776 u116 116),Z2368,Z2368⟩,⟨(R u127 Z3259 127),(R (R Z7513 u88 88) u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4930 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5855,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2610 49),(R Z6903 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3579,(R Z7688 u94 94),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3978,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1070 u86 86),Z5141,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2025 u111 111),Z6314,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u113 Z2953 113),(R (R Z7125 u94 94) u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z379,Z4470,Z379,Z379⟩,⟨(R u90 Z1267 90),Z5311,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2185 u108 108),Z6658,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3163 127),(R (R Z7309 u88 88) u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4806,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1496 u94 94),Z5736,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6799 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 (R u112 Z3298 112) 127),(R (R Z7536 u88 88) u116 116),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨Z864,(R Z4984 u76 76),Z864,Z864⟩,⟨(R u36 Z1819 36),(R Z5985 u94 94),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2731 113),(R Z6943 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3637,(R (R Z7715 u94 94) u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4076 u76 76),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u22 Z1088 22),Z5180,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R u112 Z2065 112),(R Z6394 u88 88),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u90 Z3001 90),Z7186,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4592 u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R u90 Z1336 90) u94 94),Z5489,(R (R u90 Z1336 90) u94 94),(R (R u90 Z1336 90) u94 94)⟩,⟨(R u44 (R u36 Z2256 36) 44),(R Z6717 u88 88),(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨Z3200,(R Z7412 u94 94),Z3200,Z3200⟩⟩,⟨⟨Z708,(R Z4874 u102 102),Z708,Z708⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5797 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2530 113),(R Z6832 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3417,(R Z7563 u88 88),Z3417,Z3417⟩⟩,⟨⟨Z950,(R (R Z5024 u76 76) u102 102),Z950,Z950⟩,⟨(R u44 (R u36 Z1835 36) 44),Z6034,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨Z2790,Z6978,Z2790,Z2790⟩,⟨Z3704,(R Z7751 u116 116),Z3704,Z3704⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3738,Z7764,(R u65 Z20 65)⟩,⟨Z966,(R Z5030 u76 76),Z966,Z966⟩,⟨Z1873,Z6062,Z1873,Z1873⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6984 u94 94),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4092 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u22 Z1093 22),Z5211,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2104,(R Z6450 u94 94),Z2104,Z2104⟩,⟨(R u90 Z3007 90),Z7195,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4616 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1341,Z5506,Z1341,Z1341⟩,⟨Z2295,Z6723,Z2295,Z2295⟩,⟨Z3209,Z7427,Z3209,Z3209⟩⟩,⟨⟨Z719,Z4883,Z719,Z719⟩,⟨Z1606,(R Z5804 u102 102),Z1606,Z1606⟩,⟨(R u113 Z2535 113),(R Z6838 u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3452,(R Z7578 u94 94),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3829,(R Z7830 u116 116),(R u1 Z37 1)⟩,⟨Z983,(R Z5055 u76 76),Z983,Z983⟩,⟨Z1930,Z6155,Z1930,Z1930⟩,⟨Z2859,Z7012,Z2859,Z2859⟩⟩,⟨⟨Z275,(R Z4156 u102 102),Z275,Z275⟩,⟨(R u22 Z1183 22),Z5260,(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨(R u44 Z2140 44),(R Z6519 u94 94),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3062 127),Z7236,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u90 Z505 90),Z4730,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1394,Z5650,Z1394,Z1394⟩,⟨(R Z2347 u111 111),Z6755,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u63 Z3242 63),(R Z7486 u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4914 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5831,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2572 113),Z6879,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3528,(R Z7649 u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3877,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1020 u116 116),(R Z5118 u102 102),(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨Z1950,(R Z6223 u116 116),Z1950,Z1950⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z7083 u88 88),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u79 Z335 79),Z4348,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1200,Z5293,Z1200,Z1200⟩,⟨Z2168,Z6579,Z2168,Z2168⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z7275 u116 116),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z586,Z4765,Z586,Z586⟩,⟨(R u90 Z1433 90),(R Z5722 u102 102),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u112 Z2377 112),Z6783,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u63 Z3268 63),(R (R Z7521 u88 88) u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z792 79),(R Z4936 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u36 Z1770 36),Z5872,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2636 113),Z6909,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3595,(R (R Z7694 u94 94) u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4022,(R u36 Z150 36),(R u36 Z150 36)⟩,⟨(R u22 Z1077 22),(R Z5158 u102 102),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R u36 Z2031 36),(R Z6350 u88 88),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨Z2965,Z7136,Z2965,Z2965⟩⟩,⟨⟨Z392,(R Z4518 u102 102),Z392,Z392⟩,⟨(R u90 Z1316 90),Z5443,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2229,(R Z6691 u116 116),Z2229,Z2229⟩,⟨Z3182,(R Z7343 u94 94),Z3182,Z3182⟩⟩,⟨⟨Z689,Z4836,Z689,Z689⟩,⟨Z1504,Z5745,Z1504,Z1504⟩,⟨(R u112 (R (R Z2503 u108 108) u111 111) 112),Z6808,(R u112 (R (R Z2503 u108 108) u111 111) 112),(R u112 (R (R Z2503 u108 108) u111 111) 112)⟩,⟨Z3323,(R Z7544 u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u90 Z905 90),(R Z5001 u76 76),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u36 Z1824 36),Z5995,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2743 113),(R Z6950 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3666,(R (R Z7730 u94 94) u116 116),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3745,Z7768,(R u65 Z24 65)⟩,⟨Z971,(R Z5035 u76 76),Z971,Z971⟩,⟨Z1894,(R Z6090 u116 116),Z1894,Z1894⟩,⟨(R u63 Z2815 63),(R Z6990 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4104 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u22 Z1100 22),Z5220,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2112,Z6458,Z2112,Z2112⟩,⟨Z3012,(R (R Z7204 u88 88) u94 94),Z3012,Z3012⟩⟩,⟨⟨(R u65 Z452 65),Z4644,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1369,Z5600,Z1369,Z1369⟩,⟨Z2319,Z6730,Z2319,Z2319⟩,⟨Z3220,(R Z7434 u94 94),Z3220,Z3220⟩⟩,⟨⟨(R Z723 u94 94),Z4892,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1628,(R Z5809 u102 102),Z1628,Z1628⟩,⟨(R u113 Z2540 113),Z6844,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3458,(R Z7633 u94 94),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3842,(R Z7852 u116 116),(R u1 Z42 1)⟩,⟨Z987,(R Z5064 u102 102),Z987,Z987⟩,⟨Z1934,Z6174,Z1934,Z1934⟩,⟨Z2877,Z7020,Z2877,Z2877⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4172,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1187,Z5265,Z1187,Z1187⟩,⟨Z2145,(R Z6530 u94 94),Z2145,Z2145⟩,⟨Z3075,(R Z7241 u94 94),Z3075,Z3075⟩⟩,⟨⟨(R u15 Z519 15),(R Z4738 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1402,Z5656,Z1402,Z1402⟩,⟨Z2355,Z6762,Z2355,Z2355⟩,⟨(R u127 Z3249 127),(R Z7503 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4920 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5840,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2576 113),Z6884,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3553,(R Z7657 u116 116),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3881,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1025 22),(R Z5129 u102 102),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2001,(R Z6238 u88 88),Z2001,Z2001⟩,⟨(R u49 Z2921 49),(R Z7088 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z344 79),Z4364,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1247,Z5298,Z1247,Z1247⟩,⟨Z2172,Z6595,Z2172,Z2172⟩,⟨(R u63 Z3128 63),Z7288,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4775 u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1452,Z5726,Z1452,Z1452⟩,⟨Z2384,(R Z6790 u116 116),Z2384,Z2384⟩,⟨(R u127 Z3291 127),(R Z7525 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4959 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1808,Z5962,Z1808,Z1808⟩,⟨(R u36 Z2666 36),Z6916,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3616,(R Z7698 u94 94),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4040,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u22 Z1081 22),(R Z5163 u102 102),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R u36 Z2037 36),(R Z6363 u88 88),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R Z2989 u26 26),Z7169,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z402 u88 88),Z4532,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u90 Z1323 90),Z5461,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z6703 u116 116),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3190,(R Z7385 u116 116),Z3190,Z3190⟩⟩,⟨⟨Z694,Z4854,Z694,Z694⟩,⟨(R u22 Z1514 22),(R Z5789 u102 102),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2515 49),Z6823,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3352,(R Z7550 u88 88),Z3352,Z3352⟩⟩,⟨⟨Z922,(R Z5006 u76 76),Z922,Z922⟩,⟨(R u36 Z1828 36),Z6007,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2753,(R Z6955 u88 88),Z2753,Z2753⟩,⟨Z3682,Z7734,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3763,(R Z7784 u116 116),(R u65 Z28 65)⟩,⟨Z975,(R Z5040 u76 76),Z975,Z975⟩,⟨(R Z1919 u102 102),Z6103,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2840 127),Z6994,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4118 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1154,Z5242,Z1154,Z1154⟩,⟨Z2122,(R Z6482 u116 116),Z2122,Z2122⟩,⟨(R u63 Z3037 63),(R Z7208 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z483 u26 26),Z4668,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1376,Z5607,Z1376,Z1376⟩,⟨Z2329,(R Z6737 u94 94),Z2329,Z2329⟩,⟨(R Z3227 u94 94),(R Z7442 u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z732 15),Z4902,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z5816 u102 102),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u49 Z2544 49),Z6849,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3467,(R Z7639 u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z995,Z5070,Z995,Z995⟩,⟨Z1938,Z6194,Z1938,Z1938⟩,⟨Z2882,(R Z7039 u88 88),Z2882,Z2882⟩⟩,⟨⟨(R u15 Z308 15),Z4246,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1192,(R Z5279 u102 102),Z1192,Z1192⟩,⟨(R u44 Z2149 44),Z6543,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u44 Z3091 44),Z7248,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4748 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1412,(R Z5679 u102 102),Z1412,Z1412⟩,⟨Z2365,Z6766,Z2365,Z2365⟩,⟨(R u127 Z3254 127),(R Z7510 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4926 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1737,Z5851,Z1737,Z1737⟩,⟨(R u49 Z2597 49),Z6899,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3572,Z7677,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3886,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1063,Z5137,Z1063,Z1063⟩,⟨Z2007,Z6302,Z2007,Z2007⟩,⟨(R u113 Z2946 113),(R Z7094 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z376,Z4448,Z376,Z376⟩,⟨(R u90 Z1262 90),Z5305,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2182,(R Z6643 u116 116),Z2182,Z2182⟩,⟨(R u127 Z3153 127),(R Z7296 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4782,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1490,Z5731,Z1490,Z1490⟩,⟨(R Z2399 u102 102),(R (R Z6795 u88 88) u94 94),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3295 127),(R Z7530 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4980 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1814 u100 100),(R Z5975 u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2706 49),(R Z6935 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3620,(R Z7706 u94 94),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4062 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u22 Z1085 22),Z5175,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2046,(R Z6379 u88 88),Z2046,Z2046⟩,⟨(R u90 Z2995 90),Z7176,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z406,Z4548,Z406,Z406⟩,⟨(R u90 Z1330 90),(R Z5478 u102 102),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u44 (R u36 Z2250 36) 44),Z6713,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨Z3197,(R Z7404 u88 88),Z3197,Z3197⟩⟩,⟨⟨Z702,(R Z4869 u102 102),Z702,Z702⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5794 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2527 113),(R Z6829 u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3397,(R Z7556 u88 88),Z3397,Z3397⟩⟩,⟨⟨Z937,(R (R Z5021 u76 76) u102 102),Z937,Z937⟩,⟨(R u44 (R u36 Z1832 36) 44),Z6023,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u22 Z2769 22),Z6972,(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3697,Z7742,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3774,Z7806,(R u65 Z32 65)⟩,⟨Z979,(R Z5045 u76 76),Z979,Z979⟩,⟨Z1925,Z6122,Z1925,Z1925⟩,⟨(R u127 Z2849 127),Z7001,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u22 Z261 22),Z4138,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R Z1176 u88 88),Z5255,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2136,(R Z6499 u94 94),Z2136,Z2136⟩,⟨(R u127 Z3051 127),(R Z7213 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z492,Z4692,Z492,Z492⟩,⟨Z1389,Z5630,Z1389,Z1389⟩,⟨(R Z2342 u111 111),(R Z6750 u88 88),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u63 Z3234 63),(R Z7458 u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4909 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1657 u88 88),Z5822,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2548 49),Z6861,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3495,Z7644,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1010,(R Z5093 u102 102),Z1010,Z1010⟩,⟨Z1942,Z6203,Z1942,Z1942⟩,⟨Z2888,Z7072,Z2888,Z2888⟩⟩,⟨⟨(R u15 Z320 15),Z4326,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u22 Z1196 22),Z5285,(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2153,Z6562,Z2153,Z2153⟩,⟨(R (R Z3118 u108 108) u116 116),Z7255,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z579,Z4753,Z579,Z579⟩,⟨(R u90 Z1422 90),(R Z5717 u102 102),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R Z2369 u48 48),Z6777,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u127 Z3261 127),(R (R Z7515 u88 88) u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4931 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5860,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2632 113),Z6905,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3589,(R Z7689 u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3992,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1071 u86 86),Z5145,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2027 u111 111),Z6326,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u113 Z2955 113),(R Z7126 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z380,Z4472,Z380,Z380⟩,⟨(R u90 Z1268 90),Z5312,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2186 u108 108),(R Z6662 u116 116),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3164 127),(R (R Z7317 u88 88) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4810,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1497 u94 94),Z5737,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u112 Z2494 112),(R Z6802 u88 88),(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨(R u127 Z3299 127),(R Z7537 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u22 Z876 22),(R Z4988 u76 76),(R u22 Z876 22),(R u22 Z876 22)⟩,⟨(R u44 (R u36 Z1820 36) 44),(R Z5986 u94 94),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u113 Z2732 113),Z6944,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3639,(R Z7716 u94 94),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z4078 u76 76),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u22 Z1089 22),Z5181,(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2066,(R Z6395 u88 88),Z2066,Z2066⟩,⟨Z3002,(R Z7188 u88 88),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z434 65),(R Z4593 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R u90 Z1337 90) u94 94),Z5491,(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨(R u44 (R u36 Z2257 36) 44),Z6719,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨Z3201,Z7421,Z3201,Z3201⟩⟩,⟨⟨Z710,(R Z4875 u102 102),Z710,Z710⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5799 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2531 113),(R Z6833 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3418,(R (R Z7564 u88 88) u116 116),Z3418,Z3418⟩⟩,⟨⟨Z951,(R (R Z5026 u76 76) u102 102),Z951,Z951⟩,⟨(R u44 (R u36 Z1836 36) 44),(R Z6046 u88 88),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R Z2800 u102 102),(R Z6979 u116 116),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3706,Z7752,Z3706,Z3706⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26263 ok26263)
