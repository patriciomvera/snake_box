import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s34426 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309923) (lf 1004423677276291154) (lf 57349)) (node (lf 129753983303820) (lf 981891933633462330) (lf 1099005860212703268) (lf 129753983303820)) (node (lf 981902380672499858) (lf 100067101294620) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13872528070710125199416) (lf 105559559405632) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10403029131) (lf 105564055535632) (lf 8707745983091911983112) (lf 10403029131)) (node (lf 101717107957927) (lf 138551552344160) (lf 9002893914660080746552) (lf 101717107957927)) (node (lf 1827031) (lf 11544100960) (lf 1827031) (lf 1827031)) (node (lf 141304224719085) (lf 1062924286098661384) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12282159251) (lf 102265520603164) (lf 93468420866090) (lf 12282159251)) (node (lf 139100906021037) (lf 1135002771930857488) (lf 139100906021037) (lf 139100906021037)) (node (lf 1908841) (lf 95669055258670) (lf 1908841) (lf 1908841)) (node (lf 3211529) (lf 14496030756) (lf 3211529) (lf 3211529))) (node (node (lf 4362346521) (lf 117660831809622) (lf 1098999265290518620) (lf 4362346521)) (node (lf 15637995657) (lf 11543363608) (lf 15637995657) (lf 15637995657)) (node (lf 13577380161132323242088) (lf 864786792409727022) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3359035) (lf 1062954527366152242) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1204359) (lf 3457393) (lf 1062977068226936936) (lf 1204359)) (node (lf 1071961176664260774) (lf 981890282822516800) (lf 8560172049193664806954) (lf 1071961176664260774)) (node (lf 12618104422856248573974) (lf 95663954444316) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136904835801273) (lf 7516880974) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1171471) (lf 13086457880) (lf 1044916486806503436) (lf 1171471)) (node (lf 66524816023607) (lf 6442647568) (lf 8707908141265799938108) (lf 66524816023607)) (node (lf 1990885) (lf 963870387090407478) (lf 1990885) (lf 1990885)) (node (lf 1056887) (lf 1044940126306500620) (lf 1056887) (lf 1056887))) (node (node (lf 3959660571) (lf 136350381572124) (lf 134150351650864) (lf 3959660571)) (node (lf 1581121) (lf 981890277923356688) (lf 1581121) (lf 1581121)) (node (lf 1925227) (lf 102266125025338) (lf 1925227) (lf 1925227)) (node (lf 3424537) (lf 1004413778718703654) (lf 3424537) (lf 3424537))) (node (node (lf 10846928735012479320070) (lf 819750800632234030) (lf 103358119936036) (lf 10846928735012479320070)) (node (lf 12175328513094792527882) (lf 1135002771930857496) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846315699) (lf 1135002771931267118) (lf 16846315699) (lf 16846315699)) (node (lf 3227973) (lf 891820491177246788) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10000375941) (lf 3244411) (lf 882786899952435208) (lf 10000375941)) (node (lf 133603213631667) (lf 13087014990) (lf 1062952873400696880) (lf 133603213631667)) (node (lf 67626072694859) (lf 105558351282204) (lf 67626072694859) (lf 67626072694859)) (node (lf 114248065300118170422165562) (lf 138546787385428) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 10035244966473436872716) (lf 107214866432024) (lf 8117414146134136815628) (lf 10035244966473436872716)) (node (lf 67623924949019) (lf 11544100880) (lf 1098997069488488516) (lf 67623924949019)) (node (lf 7047258181) (lf 105564391342144) (lf 7047258181) (lf 7047258181)) (node (lf 2023663) (lf 107762072412228) (lf 2023663) (lf 2023663))) (node (node (lf 10478164982626875817996) (lf 105564391891008) (lf 1062950677062189112) (lf 10478164982626875817996)) (node (lf 581699) (lf 138546787385360) (lf 581699) (lf 581699)) (node (lf 16846250155) (lf 136350985551956) (lf 16846250155) (lf 16846250155)) (node (lf 3178789) (lf 122607492284464) (lf 3178789) (lf 3178789))) (node (node (lf 128105521160359) (lf 981880387217866798) (lf 1098979471933243428) (lf 128105521160359)) (node (lf 1613965) (lf 105559559241752) (lf 1613965) (lf 1613965)) (node (lf 138555110105330) (lf 100063075008566) (lf 138555110105330) (lf 138555110105330)) (node (lf 3408207) (lf 1062957271447494724) (lf 3408207) (lf 3408207)))) (node (node (node (lf 11208417415) (lf 13086916643) (lf 7231889363602151653384) (lf 11208417415)) (node (lf 7852204069) (lf 981902379597906006) (lf 972878686527619122) (lf 7852204069)) (node (lf 68725718605909) (lf 119854284357660) (lf 68725718605909) (lf 68725718605909)) (node (lf 70926889558077) (lf 860264503768612872) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 7748434236364146507923) (lf 13087146008) (lf 9932505124) (lf 7748434236364146507923)) (node (lf 9224227824150620029082) (lf 105564659515408) (lf 9003056058540317540434) (lf 9224227824150620029082)) (node (lf 7449944167) (lf 119858042503258) (lf 7449944167) (lf 7449944167)) (node (lf 17249050873) (lf 134155385077876) (lf 17249050873) (lf 17249050873))) (node (node (lf 1319055) (lf 136352529449080) (lf 118760544567366) (lf 1319055)) (node (lf 56630687948871) (lf 136347495137304) (lf 56630687948871) (lf 56630687948871)) (node (lf 1135037413930598572) (lf 7084369475098456277038) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3408175) (lf 122610311200816) (lf 3408175) (lf 3408175))) (node (node (lf 129204361732267) (lf 107214598209590) (lf 990900775847247908) (lf 129204361732267)) (node (lf 63228026200147) (lf 138546787516440) (lf 63228026200147) (lf 63228026200147)) (node (lf 16712130743) (lf 102261024522298) (lf 16712130743) (lf 16712130743)) (node (lf 3359067) (lf 945866978798223434) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548869) (lf 3228009) (lf 1099000918718709842) (lf 548869)) (node (lf 26941189349415) (lf 107214866874426) (lf 6936777503711955402790) (lf 26941189349415)) (node (lf 51132995625029) (lf 11543412764) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905775456473) (lf 963875879816708160) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 13624500363) (lf 13086916624) (lf 9002956938666584981512) (lf 13624500363)) (node (lf 100617327796375) (lf 138551552344176) (lf 1044953873154637880) (lf 100617327796375)) (node (lf 12987084341976450695200) (lf 819750800967778350) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 141304224522429) (lf 81373256474636) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14429905047) (lf 10939383836) (lf 1098971777499824170) (lf 14429905047)) (node (lf 138551351550138) (lf 100062001020944) (lf 138551351550138) (lf 138551351550138)) (node (lf 1621357445551800420) (lf 864791195556511798) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3178765) (lf 120959097602084) (lf 3178765) (lf 3178765))) (node (node (lf 6510092321) (lf 11543511107) (lf 91262686642212) (lf 6510092321)) (node (lf 15638143173) (lf 11543511064) (lf 15638143173) (lf 15638143173)) (node (lf 1990771) (lf 95663149400110) (lf 1990771) (lf 1990771)) (node (lf 3506491) (lf 1004413779926663224) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335443) (lf 3195253) (lf 1099008066416705644) (lf 1335443)) (node (lf 35737416622097) (lf 105564055928896) (lf 828760191729549360) (lf 35737416622097)) (node (lf 8191327264458147414166) (lf 837769590141796380) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9187586568371679461560) (lf 119853210615886) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 5301723147) (lf 11543011352) (lf 118756651335692) (lf 5301723147)) (node (lf 8120639513) (lf 11274518544) (lf 972888583340376132) (lf 8120639513)) (node (lf 1990887) (lf 864793394311331898) (lf 1990887) (lf 1990887)) (node (lf 1007711) (lf 12819005476) (lf 1007711) (lf 1007711))) (node (node (lf 3959644171) (lf 138551552344092) (lf 891810592686915634) (lf 3959644171)) (node (lf 96718788228421268288241696) (lf 1135012667535654928) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449960523) (lf 963875884916981824) (lf 7449960523) (lf 7449960523)) (node (lf 3375389) (lf 1062972118746890278) (lf 3375389) (lf 3375389))) (node (node (lf 96218610196615) (lf 837765192699297838) (lf 134148203610148) (lf 96218610196615)) (node (lf 14698504331) (lf 100062001020952) (lf 14698504331) (lf 14698504331)) (node (lf 8121131123) (lf 837769591886659638) (lf 8121131123) (lf 8121131123)) (node (lf 3162439) (lf 909834883244310596) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1105927) (lf 3441021) (lf 118757189025800) (lf 1105927)) (node (lf 1089973376620322978) (lf 138551552344142) (lf 118760409694256) (lf 1089973376620322978)) (node (lf 104576584825608357357961242) (lf 105560632983580) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980598971) (lf 119854284406874) (lf 16980598971) (lf 16980598971))) (node (node (lf 3422773267) (lf 107215269134360) (lf 8560172032700990390284) (lf 3422773267)) (node (lf 94905178124558541550600218) (lf 105564391079952) (lf 8707908145663846449220) (lf 94905178124558541550600218)) (node (lf 7315693605) (lf 11274977358) (lf 7315693605) (lf 7315693605)) (node (lf 1958079) (lf 122609103700042) (lf 1958079) (lf 1958079))) (node (node (lf 10478164998020239958028) (lf 11274977347) (lf 945859285773598780) (lf 10478164998020239958028)) (node (lf 1630403) (lf 11274518552) (lf 1630403) (lf 1630403)) (node (lf 68727060930667) (lf 1117010366875762774) (lf 68727060930667) (lf 68727060930667)) (node (lf 3326245) (lf 107758515421232) (lf 3326245) (lf 3326245))) (node (node (lf 127554691580040) (lf 107214061436974) (lf 118759872757796) (lf 127554691580040)) (node (lf 15906611397) (lf 6443089944) (lf 15906611397) (lf 15906611397)) (node (lf 2023543) (lf 1135007169977778230) (lf 2023543) (lf 2023543)) (node (lf 3539279) (lf 1099000917779185732) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13745036271623) (lf 13086425104) (lf 846751500763267080) (lf 13745036271623)) (node (lf 1387172460931514418) (lf 1117010366271782998) (lf 972880885550907442) (lf 1387172460931514418)) (node (lf 53332555767837) (lf 138546787385372) (lf 53332555767837) (lf 53332555767837)) (node (lf 68726792364093) (lf 882780300131205128) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10000416900) (lf 138551552344088) (lf 107762072191012) (lf 10000416900)) (node (lf 4362575931) (lf 119858310889488) (lf 4362575931) (lf 4362575931)) (node (lf 7986798631) (lf 11275206752) (lf 7986798631) (lf 7986798631)) (node (lf 3162371) (lf 14965669924) (lf 3162371) (lf 3162371))) (node (node (lf 1826971) (lf 138551552704636) (lf 1098989369685868618) (lf 1826971)) (node (lf 12027736546106338197510) (lf 100066832859160) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584210991) (lf 9150404811357684154414) (lf 7584210991) (lf 7584210991)) (node (lf 3178801) (lf 134148203995184) (lf 3178801) (lf 3178801))) (node (node (lf 129205167055019) (lf 100066497658934) (lf 1062960569982205988) (lf 129205167055019)) (node (lf 63227757748243) (lf 100066832859164) (lf 63227757748243) (lf 63227757748243)) (node (lf 16577781943) (lf 9150566947541339553850) (lf 16577781943) (lf 16577781943)) (node (lf 3277149) (lf 122610043666506) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 286739) (lf 3178861) (lf 129756869156972) (lf 286739)) (node (lf 91277957943850287122169870) (lf 1116999922454822970) (lf 972885282792177702) (lf 91277957943850287122169870)) (node (lf 1531274456545771588) (lf 11543642140) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 141303956283609) (lf 105560633245760) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 15944059559941) (lf 10939531280) (lf 8707908112678497615880) (lf 15944059559941)) (node (lf 9076653869361651925142) (lf 11542921232) (lf 8560172059089269456956) (lf 9076653869361651925142)) (node (lf 942181) (lf 95668786593838) (lf 942181) (lf 942181)) (node (lf 139104127525053) (lf 105012756086796) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1261025489527685128) (lf 117660831105052) (lf 107762072191024) (lf 1261025489527685128)) (node (lf 532543) (lf 864793387331960848) (lf 532543) (lf 532543)) (node (lf 16712016103) (lf 981884785868357686) (lf 16712016103) (lf 16712016103)) (node (lf 3326221) (lf 127556167467044) (lf 3326221) (lf 3326221))) (node (node (lf 319523) (lf 11543642179) (lf 1062940778772611108) (lf 319523)) (node (lf 1908873) (lf 819750793317302296) (lf 1908873) (lf 1908873)) (node (lf 7718199347) (lf 981880382318870574) (lf 7718199347) (lf 7718199347)) (node (lf 3408193) (lf 1098983324787834936) (lf 3408193) (lf 3408193)))) (node (node (node (lf 872488965) (lf 3375481) (lf 7231754255613330292744) (lf 872488965)) (node (lf 1369129474381430800) (lf 1116998268757762112) (lf 846777889042399280) (lf 1369129474381430800)) (node (lf 16711885015) (lf 1116992771199516700) (lf 16711885015) (lf 16711885015)) (node (lf 8389615731) (lf 117654187327572) (lf 8389615731) (lf 8389615731))) (node (node (lf 11745222791) (lf 95668450738200) (lf 1098955282677268492) (lf 11745222791)) (node (lf 136901614297257) (lf 102258473926672) (lf 972892981386952772) (lf 136901614297257)) (node (lf 1925315) (lf 102265856458810) (lf 1925315) (lf 1925315)) (node (lf 2105595) (lf 12819005488) (lf 2105595) (lf 2105595))) (node (node (lf 12550627467) (lf 13087637672) (lf 1098976175546335282) (lf 12550627467)) (node (lf 141300197728441) (lf 7516880912) (lf 141300197728441) (lf 141300197728441)) (node (lf 109412288176133265261412394) (lf 1116998272247857216) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3490077) (lf 1004410480452206634) (lf 3490077) (lf 3490077))) (node (node (lf 100617059360903) (lf 878307492130979886) (lf 1062947375842476068) (lf 100617059360903)) (node (lf 1941707) (lf 864793387331960856) (lf 1941707) (lf 1941707)) (node (lf 8121131109) (lf 864791189650931766) (lf 8121131109) (lf 8121131109)) (node (lf 3342663) (lf 118760410701892) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4764803079) (lf 3383707) (lf 1098959682066612232) (lf 4764803079)) (node (lf 4094107699) (lf 6443139139) (lf 118761349333040) (lf 4094107699)) (node (lf 8191345281055680184474) (lf 6443089948) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250171) (lf 138546787516512) (lf 16846250171) (lf 16846250171))) (node (node (lf 10403094675) (lf 5637431320) (lf 8560181039900245147660) (lf 10403094675)) (node (lf 138001394393267) (lf 119858042454032) (lf 9003002008747719229510) (lf 138001394393267)) (node (lf 15906709733) (lf 117659019165780) (lf 15906709733) (lf 15906709733)) (node (lf 8658067553) (lf 14967046292) (lf 8658067553) (lf 8658067553))) (node (node (lf 221207) (lf 11275075651) (lf 1098981673104474172) (lf 221207)) (node (lf 1459221260487139394) (lf 102258473926680) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1639378441600868458) (lf 1135026964408533082) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3309863) (lf 111063492804656) (lf 3309863) (lf 3309863))) (node (node (lf 1400875) (lf 1116988376039227438) (lf 1098981670956531748) (lf 1400875)) (node (lf 1062970471896088716) (lf 7516880920) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 8121147447) (lf 864793388674187322) (lf 8121147447) (lf 8121147447)) (node (lf 3342675) (lf 1004418178912763974) (lf 3342675) (lf 3342675)))) (node (node (node (lf 11342520455) (lf 13087604752) (lf 7748479262460251439112) (lf 11342520455)) (node (lf 1499191) (lf 119859854573658) (lf 8117450195821876772914) (lf 1499191)) (node (lf 16980353243) (lf 95669055717422) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792889672121417788) (lf 1004418174752014344) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1677910035) (lf 13087604764) (lf 14496727076) (lf 1677910035)) (node (lf 8389107771) (lf 138550008840208) (lf 8389107771) (lf 8389107771)) (node (lf 15638257863) (lf 138549740404848) (lf 15638257863) (lf 15638257863)) (node (lf 3227907) (lf 122608700391460) (lf 3227907) (lf 3227907))) (node (node (lf 1826959) (lf 107214598930486) (lf 1062964970713350226) (lf 1826959)) (node (lf 1035945575395639430) (lf 11275075608) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911023) (lf 837765194645454894) (lf 16040911023) (lf 16040911023)) (node (lf 3162419) (lf 1004410480989077554) (lf 3162419) (lf 3162419))) (node (node (lf 8633913990596238000266) (lf 1116992774085738550) (lf 120960775323684) (lf 8633913990596238000266)) (node (lf 102158438002440724053245970) (lf 11274977308) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66528440393833) (lf 1116994970223247418) (lf 66528440393833) (lf 66528440393833)) (node (lf 3440993) (lf 1044946171204460618) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1204357) (lf 3342701) (lf 1044956072647655516) (lf 1204357)) (node (lf 131403384971431) (lf 105558753935395) (lf 6936804527508742930474) (lf 131403384971431)) (node (lf 65426781003847) (lf 837765192095219740) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905641107641) (lf 9298276011418640646208) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1206980094371930116) (lf 136350381572112) (lf 846758103201841164) (lf 1206980094371930116)) (node (lf 4362543159) (lf 105557411430416) (lf 8560199080687033729084) (lf 4362543159)) (node (lf 942115) (lf 1116988376374771758) (lf 942115) (lf 942115)) (node (lf 9445872513899808129212) (lf 882782499154460684) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1261038684137005064) (lf 13087014940) (lf 14496727088) (lf 1261038684137005064)) (node (lf 1581247) (lf 1116994970222805008) (lf 1581247) (lf 1581247)) (node (lf 136904835899561) (lf 1135007173199233078) (lf 136904835899561) (lf 136904835899561)) (node (lf 3490065) (lf 134148203995172) (lf 3490065) (lf 3490065))) (node (node (lf 1400995) (lf 136350985551939) (lf 1044928579017981988) (lf 1400995)) (node (lf 58829979639883) (lf 95663149137944) (lf 58829979639883) (lf 58829979639883)) (node (lf 16443662515) (lf 1135002771931168814) (lf 16443662515) (lf 16443662515)) (node (lf 3522881) (lf 1004418178241675324) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630618117) (lf 3506553) (lf 81372987654152) (lf 4630618117)) (node (lf 3959873587) (lf 13086916686) (lf 909830483788398640) (lf 3959873587)) (node (lf 67626206978131) (lf 102261024309276) (lf 67626206978131) (lf 67626206978131)) (node (lf 8255332443) (lf 1117012562409111636) (lf 8255332443) (lf 8255332443))) (node (node (lf 26939175854089) (lf 107214597963800) (lf 8707628891700623392780) (lf 26939175854089)) (node (lf 136351858475176) (lf 6442680336) (lf 9002956971651933814852) (lf 136351858475176)) (node (lf 8929278100447367282850) (lf 105564391194688) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105535) (lf 105015709696056) (lf 2105535) (lf 2105535))) (node (node (lf 51129237069837) (lf 102265856147491) (lf 945857086750343224) (lf 51129237069837)) (node (lf 1153027620231151776) (lf 119854284357648) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15906726059) (lf 136350985551950) (lf 15906726059) (lf 15906726059)) (node (lf 3440927) (lf 1044940128319766570) (lf 3440927) (lf 3440927))) (node (node (lf 8486285992611741450374) (lf 95663149309998) (lf 118759604289572) (lf 8486285992611741450374)) (node (lf 14832722061) (lf 102262098051096) (lf 14832722061) (lf 14832722061)) (node (lf 139104933028083) (lf 100062001217590) (lf 139104933028083) (lf 139104933028083)) (node (lf 3260747) (lf 1004423676336767044) (lf 3260747) (lf 3260747)))) (node (node (node (lf 11208302727) (lf 3506559) (lf 1044909887320260616) (lf 11208302727)) (node (lf 7852236851) (lf 7516880963) (lf 1098999263142838320) (lf 7852236851)) (node (lf 1810525) (lf 7516880924) (lf 1810525) (lf 1810525)) (node (lf 68727732084829) (lf 122608700391487) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 14161207443) (lf 117660831105048) (lf 9003001976861882023948) (lf 14161207443)) (node (lf 102816351084699) (lf 138549740404752) (lf 9003002010946742485066) (lf 102816351084699)) (node (lf 15906676933) (lf 136350717116500) (lf 15906676933) (lf 15906676933)) (node (lf 8658034753) (lf 127558315311208) (lf 8658034753) (lf 8658034753))) (node (node (lf 778263) (lf 11275206723) (lf 990899680093896772) (lf 778263)) (node (lf 11953940565910645915652) (lf 117653515763736) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906726061) (lf 136350985551984) (lf 15906726061) (lf 15906726061)) (node (lf 3244331) (lf 14497079344) (lf 3244331) (lf 3244331))) (node (node (lf 10994736874783047434250) (lf 878304194132918326) (lf 1044942872669356068) (lf 10994736874783047434250)) (node (lf 12322920488879339913230) (lf 7516979224) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7986667575) (lf 9150449853951027707962) (lf 7986667575) (lf 7986667575)) (node (lf 3408215) (lf 1004423676470984774) (lf 3408215) (lf 3408215)))) (node (node (node (lf 5033271307) (lf 100066497314832) (lf 7748515291257270468616) (lf 5033271307)) (node (lf 93694038668630720082395158) (lf 13087146080) (lf 8560136028093227171896) (lf 93694038668630720082395158)) (node (lf 778331) (lf 11544100942) (lf 778331) (lf 778331)) (node (lf 139105067245789) (lf 1004423672310235144) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3691175955) (lf 13087637532) (lf 134150351650852) (lf 3691175955)) (node (lf 68723839311901) (lf 95663149137936) (lf 68723839311901) (lf 68723839311901)) (node (lf 16577781959) (lf 864786797510000686) (lf 16577781959) (lf 16577781959)) (node (lf 3318163) (lf 111057050353700) (lf 3318163) (lf 3318163))) (node (node (lf 2214830097) (lf 107215270019136) (lf 129756868804716) (lf 2214830097)) (node (lf 1908935) (lf 95669054717976) (lf 1908935) (lf 1908935)) (node (lf 70926084186217) (lf 864786791201767470) (lf 70926084186217) (lf 70926084186217)) (node (lf 3408183) (lf 118760075051058) (lf 3408183) (lf 3408183))) (node (node (lf 130303739125901) (lf 878307492936286266) (lf 1044956066809085988) (lf 130303739125901)) (node (lf 120410953375891) (lf 11275206684) (lf 120410953375891) (lf 120410953375891)) (node (lf 113643749955258445950943288) (lf 105560633098304) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (node (lf 3539297) (lf 1098989367538212938) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 90117) (lf 3342691) (lf 1044950569250971730) (lf 90117)) (node (lf 1062952877763674252) (lf 102265520914490) (lf 1099008059235991588) (lf 1062952877763674252)) (node (lf 1089988771729391762) (lf 102266124582940) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136905775554793) (lf 105560633147456) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 11476770955) (lf 107215269134352) (lf 9002893888271801679880) (lf 11476770955)) (node (lf 135802102669491) (lf 136350381572208) (lf 972886383511781432) (lf 135802102669491)) (node (lf 1585337444088922204) (lf 11544100976) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 141304224719069) (lf 1062972116733624328) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14429642899) (lf 107214866432028) (lf 801734202092830762) (lf 14429642899)) (node (lf 139101174472877) (lf 837769590141796368) (lf 139101174472877) (lf 139101174472877)) (node (lf 66528037642343) (lf 1116988376643207214) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227913) (lf 14497079332) (lf 3227913) (lf 3227913))) (node (node (lf 6509830169) (lf 119859855065178) (lf 1062977065341255784) (lf 6509830169)) (node (lf 1777861) (lf 11543412760) (lf 1777861) (lf 1777861)) (node (lf 111225898279995991999184944) (lf 864786793483468846) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3391803) (lf 1062972119552196658) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597575) (lf 3482023) (lf 1062977062656868447) (lf 1597575)) (node (lf 1071961176664260750) (lf 981891934036115520) (lf 8707746001783609655338) (lf 1071961176664260750)) (node (lf 135804250415315) (lf 95665028186140) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445854497302812360920) (lf 136347495596110) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1140973579) (lf 11274575896) (lf 1062930885316018188) (lf 1140973579)) (node (lf 66524279136281) (lf 7516389392) (lf 972886384317087812) (lf 66524279136281)) (node (lf 1876163) (lf 100066833203254) (lf 1876163) (lf 1876163)) (node (lf 1056863) (lf 1062954524816015372) (lf 1056863) (lf 1056863))) (node (node (lf 6107144219) (lf 136347495456796) (lf 828760197903614002) (lf 6107144219)) (node (lf 35738222010417) (lf 105559559241744) (lf 35738222010417) (lf 35738222010417)) (node (lf 8255283307) (lf 1116994973712973882) (lf 8255283307) (lf 8255283307)) (node (lf 3473689) (lf 1004418176765280294) (lf 3473689) (lf 3473689))) (node (node (lf 10847144907794593103878) (lf 878301994572759086) (lf 107756703318052) (lf 10847144907794593103878)) (node (lf 12175328519691862294538) (lf 837769590141796376) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16309182643) (lf 1116988373153480750) (lf 16309182643) (lf 16309182643)) (node (lf 3260741) (lf 891820484734795844) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221601413) (lf 3375485) (lf 891794099207192584) (lf 13221601413)) (node (lf 133602945163411) (lf 13087146062) (lf 1098981670956531760) (lf 133602945163411)) (node (lf 50033349713947) (lf 105558753935388) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980599027) (lf 136347495825492) (lf 16980599027) (lf 16980599027))) (node (node (lf 10035244966473436872712) (lf 105557411520536) (lf 8560136003903971360780) (lf 10035244966473436872712)) (node (lf 94902964506261946789871642) (lf 95668786282512) (lf 8560280149878373056580) (lf 94902964506261946789871642)) (node (lf 7047258149) (lf 105564391473216) (lf 7047258149) (lf 7047258149)) (node (lf 2023647) (lf 122608701046852) (lf 2023647) (lf 2023647))) (node (node (lf 10478164998020239958042) (lf 105564391104576) (lf 1098979474081218616) (lf 10478164998020239958042)) (node (lf 614467) (lf 136347495825424) (lf 614467) (lf 614467)) (node (lf 15772246187) (lf 138550008840276) (lf 15772246187) (lf 15772246187)) (node (lf 3195173) (lf 101161445556272) (lf 3195173) (lf 3195173))) (node (node (lf 128105521160329) (lf 95663954444323) (lf 882808885621522468) (lf 128105521160329)) (node (lf 1941725) (lf 105560632983576) (lf 1941725) (lf 1941725)) (node (lf 136355885498596) (lf 963870383332311094) (lf 136355885498596) (lf 136355885498596)) (node (lf 3440975) (lf 1062972120760156228) (lf 3440975) (lf 3440975)))) (node (node (node (lf 13356032135) (lf 117660831105059) (lf 8117333079141820743688) (lf 13356032135)) (node (lf 7852236837) (lf 117660831187030) (lf 8117396152626348228658) (lf 7852236837)) (node (lf 51133398294557) (lf 1135026961187029020) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727329366109) (lf 105012487553032) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10000416900) (lf 136350381572120) (lf 97866467393572) (lf 10000416900)) (node (lf 9224227824150619963546) (lf 11543363600) (lf 1098999269853921372) (lf 9224227824150619963546)) (node (lf 7986815079) (lf 119858042634330) (lf 7986815079) (lf 7986815079)) (node (lf 17249050817) (lf 105014769303588) (lf 17249050817) (lf 17249050817))) (node (node (lf 1564833) (lf 138549740404771) (lf 1062958373643583558) (lf 1564833)) (node (lf 47834057990151) (lf 138546786828312) (lf 47834057990151) (lf 47834057990151)) (node (lf 1957999) (lf 819750795330633774) (lf 1957999) (lf 1957999)) (node (lf 3457327) (lf 129755190755376) (lf 3457327) (lf 3457327))) (node (node (lf 102815948431499) (lf 963870386754863158) (lf 1044943972181000228) (lf 102815948431499)) (node (lf 50033483997203) (lf 1135043453861691416) (lf 50033483997203) (lf 50033483997203)) (node (lf 16577880279) (lf 102262098264122) (lf 16577880279) (lf 16577880279)) (node (lf 3391835) (lf 1004418179181199434) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 90119) (lf 3309929) (lf 120960775348316) (lf 90119)) (node (lf 26941189316623) (lf 1116994970222805027) (lf 6936804525309719674918) (lf 26941189316623)) (node (lf 64327672045651) (lf 117659287601180) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905775456441) (lf 963875880890449984) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 7453250302387237781643) (lf 117660831105040) (lf 990910674404868104) (lf 7453250302387237781643)) (node (lf 135801968418983) (lf 1135043458626453624) (lf 1062968271664152632) (lf 135801968418983)) (node (lf 1585337444088922144) (lf 837765199477293102) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 139104664527069) (lf 122605479755788) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 963870385950048390) (lf 5637431324) (lf 97866467393584) (lf 963870385950048390)) (node (lf 138551150198956) (lf 100063074762768) (lf 138551150198956) (lf 138551150198956)) (node (lf 1621361843598311524) (lf 100067101491254) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3195149) (lf 120952655151140) (lf 3195149) (lf 3195149))) (node (node (lf 1573025) (lf 13087637600) (lf 846767993437601828) (lf 1573025)) (node (lf 14564237449) (lf 11543642136) (lf 14564237449) (lf 14564237449)) (node (lf 7852679251) (lf 95663954706478) (lf 7852679251) (lf 7852679251)) (node (lf 3522875) (lf 118759604609080) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597587) (lf 3277173) (lf 666609719791681544) (lf 1597587)) (node (lf 62126769446959) (lf 107215269527616) (lf 846774590507466800) (lf 62126769446959)) (node (lf 9076798002144061571222) (lf 100061195714588) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445854497302006923448) (lf 7516979278) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 5301723143) (lf 11544059928) (lf 990868890009763852) (lf 5301723143)) (node (lf 66524816023577) (lf 11542954000) (lf 8117477227315245695044) (lf 66524816023577)) (node (lf 1892547) (lf 102265856311354) (lf 1892547) (lf 1892547)) (node (lf 974959) (lf 14966489124) (lf 974959) (lf 974959))) (node (node (lf 6107389979) (lf 11544100899) (lf 118759202390066) (lf 6107389979)) (node (lf 96718788228421268288176160) (lf 6443089936) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 8255266891) (lf 981890283426496576) (lf 8255266891) (lf 8255266891)) (node (lf 3391773) (lf 93464864096298) (lf 3391773) (lf 3391773))) (node (node (lf 127005338443943) (lf 864786790262095907) (lf 828760191729549348) (lf 127005338443943)) (node (lf 1053962173196812426) (lf 100063074762776) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8389566579) (lf 837769592691966006) (lf 8389566579) (lf 8389566579)) (node (lf 3211591) (lf 1004413780731969604) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1006706695) (lf 3506557) (lf 990873291009523720) (lf 1006706695)) (node (lf 1089971177395601554) (lf 117660831105108) (lf 990899676335603760) (lf 1089971177395601554)) (node (lf 104576584825608357357895706) (lf 1116998268757737500) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315739) (lf 1117012562409160794) (lf 16846315739) (lf 16846315739))) (node (node (lf 5570256915) (lf 5234778136) (lf 8707745985290935238668) (lf 5570256915)) (node (lf 94905178124557991190806554) (lf 11274928144) (lf 9003056050843736145988) (lf 94905178124557991190806554)) (node (lf 7852564549) (lf 11275075662) (lf 7852564549) (lf 7852564549)) (node (lf 9445859000902036996286) (lf 115461539922002) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 270363) (lf 117660831776854) (lf 118759873478716) (lf 270363)) (node (lf 1663171) (lf 11542954008) (lf 1663171) (lf 1663171)) (node (lf 68727060930661) (lf 119858310938714) (lf 68727060930661) (lf 68727060930661)) (node (lf 3162407) (lf 122608700391472) (lf 3162407) (lf 3162407))) (node (node (lf 1044936279962468488) (lf 95668451278894) (lf 990895278289027108) (lf 1044936279962468488)) (node (lf 14832672909) (lf 7516831768) (lf 14832672909) (lf 14832672909)) (node (lf 8121147507) (lf 1116992771199991862) (lf 8121147507) (lf 8121147507)) (node (lf 3162451) (lf 909835989198389318) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13745036271621) (lf 10938974224) (lf 972878683709046792) (lf 13745036271621)) (node (lf 1387172460663029796) (lf 1135024766928781398) (lf 9002857882564526833714) (lf 1387172460663029796)) (node (lf 68725987057693) (lf 136347495825436) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672658419804) (lf 1004410478170505224) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10000416900) (lf 11274575900) (lf 108861583835172) (lf 10000416900)) (node (lf 35738222026781) (lf 11543511056) (lf 35738222026781) (lf 35738222026781)) (node (lf 6912794663) (lf 136350717116512) (lf 6912794663) (lf 6912794663)) (node (lf 3187075) (lf 122607492284452) (lf 3187075) (lf 3187075))) (node (node (lf 1237135) (lf 95669055676462) (lf 118761349873746) (lf 1237135)) (node (lf 12027736550504384708614) (lf 102265856147480) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449960527) (lf 9297978763947629002798) (lf 7449960527) (lf 7449960527)) (node (lf 3211569) (lf 134155384815664) (lf 3211569) (lf 3211569))) (node (node (lf 6862972516324592599178) (lf 107214598307894) (lf 118761349333028) (lf 6862972516324592599178)) (node (lf 63228026183699) (lf 102265856147484) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577650871) (lf 102262098362426) (lf 16577650871) (lf 16577650871)) (node (lf 3318163) (lf 990902975072010314) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195245) (lf 129756868477023) (lf 77978150488493595035746308)) (node (lf 91277957943850287122137102) (lf 1135014320964337722) (lf 8560172046994641551398) (lf 91277957943850287122137102)) (node (lf 1531287651155091538) (lf 136350985551900) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 141303956283577) (lf 1116998268757999680) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 9887580933094851559428) (lf 13087014928) (lf 81373255991308) (lf 9887580933094851559428)) (node (lf 9076653869361651826838) (lf 95660598820880) (lf 8707746011679214305340) (lf 9076653869361651826838)) (node (lf 876647) (lf 963865989043896366) (lf 876647) (lf 876647)) (node (lf 9445872513900345131228) (lf 860285394758287372) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1261038684137005078) (lf 119857706909724) (lf 108861583835184) (lf 1261038684137005078)) (node (lf 516155) (lf 102260219002896) (lf 516155) (lf 516155)) (node (lf 136904835915945) (lf 100067101638710) (lf 136904835915945) (lf 136904835915945)) (node (lf 3375377) (lf 127550328922148) (lf 3375377) (lf 3375377))) (node (node (lf 352291) (lf 13087637616) (lf 801734195516096548) (lf 352291)) (node (lf 15638143113) (lf 837765192095219736) (lf 15638143113) (lf 15638143113)) (node (lf 16577896691) (lf 95663954755630) (lf 16577896691) (lf 16577896691)) (node (lf 3440961) (lf 882810542942093372) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483101701) (lf 3408249) (lf 8117197971152999383048) (lf 2483101701)) (node (lf 1369155863667154990) (lf 1116999922857476160) (lf 118759604289584) (lf 1369155863667154990)) (node (lf 16644776150) (lf 1135007169977434140) (lf 16644776150) (lf 16644776150)) (node (lf 8389615723) (lf 117655261069396) (lf 8389615723) (lf 8389615723))) (node (node (lf 95667109314694) (lf 107214061027352) (lf 8560036924712169029644) (lf 95667109314694)) (node (lf 136902151184553) (lf 105557411463184) (lf 8117513256112264724548) (lf 136902151184553)) (node (lf 1925283) (lf 102265856589882) (lf 1925283) (lf 1925283)) (node (lf 2105591) (lf 14966489136) (lf 2105591) (lf 2105591))) (node (node (lf 14698111115) (lf 95668787241006) (lf 846777894948012088) (lf 14698111115)) (node (lf 869299194305118368) (lf 136347495596048) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16040960235) (lf 1135012670757371968) (lf 16040960235) (lf 16040960235)) (node (lf 3522845) (lf 891817740988891178) (lf 3522845) (lf 3522845))) (node (node (lf 127005875364007) (lf 107214061289518) (lf 1098976173398310948) (lf 127005875364007)) (node (lf 1663117) (lf 102259816349720) (lf 1663117) (lf 1663117)) (node (lf 8121131093) (lf 864791190456238134) (lf 8121131093) (lf 8121131093)) (node (lf 3162443) (lf 118760409915460) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4765048839) (lf 3408255) (lf 846751500763168776) (lf 4765048839)) (node (lf 3825623077) (lf 13087014996) (lf 120960775323696) (lf 3825623077)) (node (lf 9224371956933029675162) (lf 117653516222492) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846119099) (lf 1135043453861691488) (lf 16846119099) (lf 16846119099))) (node (node (lf 12013707411) (lf 5637693464) (lf 990910674673303564) (lf 12013707411)) (node (lf 103916399583387) (lf 11275075600) (lf 9003074066341757288518) (lf 103916399583387)) (node (lf 16443580645) (lf 119858042454100) (lf 16443580645) (lf 16443580645)) (node (lf 8658067521) (lf 120956211945564) (lf 8658067521) (lf 8658067521))) (node (node (lf 221199) (lf 13087604832) (lf 891820488291565636) (lf 221199)) (node (lf 1459212463387459588) (lf 105557411463192) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1639378441399517284) (lf 11543642208) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3326247) (lf 111057050353712) (lf 3326247) (lf 3326247))) (node (node (lf 58827831894059) (lf 1116999921649516590) (lf 945863679390810148) (lf 58827831894059)) (node (lf 61028197556295) (lf 136347495596056) (lf 61028197556295) (lf 61028197556295)) (node (lf 7986896983) (lf 8043645209526441345082) (lf 7986896983) (lf 7986896983)) (node (lf 3391829) (lf 118760544133190) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11342520453) (lf 11544059920) (lf 8117414143935113560072) (lf 11342520453)) (node (lf 30239992635415) (lf 1117012567442522202) (lf 9002893911361545863218) (lf 30239992635415)) (node (lf 16913244378) (lf 100067102228534) (lf 16913244378) (lf 16913244378)) (node (lf 114852565098911132447113276) (lf 118756383383560) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1677910023) (lf 11543011356) (lf 120956211920932) (lf 1677910023)) (node (lf 68723570860061) (lf 819750793317302288) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638257831) (lf 1135043456814514296) (lf 15638257831) (lf 15638257831)) (node (lf 3252619) (lf 108864469516324) (lf 3252619) (lf 3252619))) (node (node (lf 8191210140627507527822) (lf 102266125443130) (lf 1098993767732379730) (lf 8191210140627507527822)) (node (lf 1630405) (lf 11275206680) (lf 1630405) (lf 1630405)) (node (lf 131407344877742) (lf 837765195719196718) (lf 131407344877742) (lf 131407344877742)) (node (lf 3391797) (lf 891810589130145842) (lf 3391797) (lf 3391797))) (node (node (lf 8633913991695749628042) (lf 1116999922186387510) (lf 127557845188644) (lf 8633913991695749628042)) (node (lf 102158438020455122562727954) (lf 117659019165724) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 70926621122665) (lf 1135009369001164858) (lf 70926621122665) (lf 70926621122665)) (node (lf 3473761) (lf 1062960575552520266) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1044956066809110620) (lf 1335429)) (node (lf 131403384971407) (lf 105558753960000) (lf 972878685990748202) (lf 131403384971407)) (node (lf 47834326425623) (lf 864786790262095900) (lf 47834326425623) (lf 47834326425623)) (node (lf 141303956185305) (lf 117653516222542) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 11610988683) (lf 136352529055760) (lf 882786900220870668) (lf 11610988683)) (node (lf 3825655833) (lf 5234688016) (lf 990910677894529084) (lf 3825655833)) (node (lf 106994141370981130044981282) (lf 1135002774884286510) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9335178535360133824700) (lf 118760074739724) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1269787) (lf 10939662364) (lf 120956211920944) (lf 1269787)) (node (lf 1564859) (lf 105558351282192) (lf 1564859) (lf 1564859)) (node (lf 15638241449) (lf 864793394579767354) (lf 15638241449) (lf 15638241449)) (node (lf 3522833) (lf 134155384815652) (lf 3522833) (lf 3522833))) (node (node (lf 1466531) (lf 136352529481848) (lf 1062942977795899428) (lf 1466531)) (node (lf 50033081278475) (lf 95663954444312) (lf 50033081278475) (lf 50033081278475)) (node (lf 16577880275) (lf 981880382721572910) (lf 16577880275) (lf 16577880275)) (node (lf 3547567) (lf 118760075132988) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3539321) (lf 801722106659618824) (lf 4630814725)) (node (lf 63225878437907) (lf 117660831105102) (lf 118759872757808) (lf 63225878437907)) (node (lf 51133398278171) (lf 102262098051100) (lf 51133398278171) (lf 51133398278171)) (node (lf 8255332411) (lf 1135026961187029076) (lf 8255332411) (lf 8255332411))) (node (node (lf 18143082815497) (lf 102258473984024) (lf 846753699786522636) (lf 18143082815497)) (node (lf 136352328261800) (lf 7516422160) (lf 990910678431400004) (lf 136352328261800)) (node (lf 1876069) (lf 105564391243840) (lf 1876069) (lf 1876069)) (node (lf 2056439) (lf 103364025901116) (lf 2056439) (lf 2056439))) (node (node (lf 51129505521677) (lf 102265857007674) (lf 118759605043256) (lf 51129505521677)) (node (lf 1153027620231119008) (lf 1135026961187029008) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040943819) (lf 119858310889556) (lf 16040943819) (lf 16040943819)) (node (lf 3473695) (lf 1062942977796333610) (lf 3473695) (lf 3473695))) (node (node (lf 8486322021408760414342) (lf 107214061338670) (lf 990893079265738788) (lf 8486322021408760414342)) (node (lf 15906463885) (lf 1116994970222805016) (lf 15906463885) (lf 15906463885)) (node (lf 139104933028069) (lf 1135007169977630774) (lf 139104933028069) (lf 139104933028069)) (node (lf 3293515) (lf 1044942878508122180) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13355786375) (lf 3539327) (lf 1062924286098178056) (lf 13355786375)) (node (lf 7852154917) (lf 13087146068) (lf 1062977062656868400) (lf 7852154917)) (node (lf 53332555817045) (lf 136347495596060) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727732019293) (lf 107764958093380) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 12013756563) (lf 119859854393368) (lf 8707908114877520871436) (lf 12013756563)) (node (lf 138001260109995) (lf 95669054717968) (lf 9003074068540780544074) (lf 138001260109995)) (node (lf 16443547845) (lf 138549740404820) (lf 16443547845) (lf 16443547845)) (node (lf 8657969249) (lf 129752305074271) (lf 8657969249) (lf 8657969249))) (node (node (lf 86441664369572614215221262) (lf 13087604848) (lf 1044942875622441028) (lf 86441664369572614215221262)) (node (lf 1876165) (lf 119852807454744) (lf 1876165) (lf 1876165)) (node (lf 16980484325) (lf 138550008840304) (lf 16980484325) (lf 16980484325)) (node (lf 3309867) (lf 14496292912) (lf 3309867) (lf 3309867))) (node (node (lf 10994736881380117200906) (lf 864791194952532022) (lf 1062957271447273508) (lf 10994736881380117200906)) (node (lf 1728595) (lf 136347495694360) (lf 1728595) (lf 1728595)) (node (lf 16712130803) (lf 9298023806540972556346) (lf 16712130803) (lf 16712130803)) (node (lf 3424599) (lf 1044943972181205062) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2885902347) (lf 107214597963792) (lf 972885280778911752) (lf 2885902347)) (node (lf 93696104730989123407855654) (lf 136350381572192) (lf 9002857885863061717048) (lf 93696104730989123407855654)) (node (lf 778327) (lf 11544100948) (lf 778327) (lf 778327)) (node (lf 139105067245757) (lf 1044940126038065160) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 5838659603) (lf 95668450738204) (lf 91269397610534) (lf 5838659603)) (node (lf 8389107741) (lf 95663954444304) (lf 8389107741) (lf 8389107741)) (node (lf 16577781927) (lf 95669055029294) (lf 16577781927) (lf 16577781927)) (node (lf 3326211) (lf 122609103093796) (lf 3326211) (lf 3326211))) (node (node (lf 4362346525) (lf 11544059982) (lf 134154915315828) (lf 4362346525)) (node (lf 1630345) (lf 100067101294616) (lf 1630345) (lf 1630345)) (node (lf 62129722695729) (lf 864786791604420654) (lf 62129722695729) (lf 62129722695729)) (node (lf 3424567) (lf 122610043469874) (lf 3424567) (lf 3424567))) (node (node (lf 130304812884109) (lf 107214866595898) (lf 1062970465587003428) (lf 130304812884109)) (node (lf 133605092909203) (lf 136350717116444) (lf 133605092909203) (lf 133605092909203)) (node (lf 13872528070710259515448) (lf 1116998268757852224) (lf 13872528070710259515448) (lf 13872528070710259515448)) (node (lf 3162467) (lf 1099000918181838922) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 155653) (lf 3178857) (lf 1062964968028889170) (lf 155653)) (node (lf 129754989961356) (lf 107214866743354) (lf 828753594659766310) (lf 129754989961356)) (node (lf 1089990970752647314) (lf 105564659515420) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 136905775554777) (lf 1116998268757901376) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 11476787339) (lf 10939383824) (lf 8560199052099731406856) (lf 11476787339)) (node (lf 101717107859607) (lf 136352529055856) (lf 972888582535069752) (lf 101717107859607)) (node (lf 1585320401457348640) (lf 136350985945208) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 141304224719037) (lf 1098953083654496264) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12282159239) (lf 105564055535644) (lf 828755799857102890) (lf 12282159239)) (node (lf 105565801365676) (lf 864791188308672528) (lf 105565801365676) (lf 105565801365676)) (node (lf 66528037642341) (lf 1135002775152721966) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293449) (lf 14496292900) (lf 3293449) (lf 3293449))) (node (node (lf 4362346513) (lf 11543511075) (lf 1099005862360285288) (lf 4362346513)) (node (lf 1908933) (lf 117659287601176) (lf 1908933) (lf 1908933)) (node (lf 13577380161132323242032) (lf 9150449847353957941294) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3440955) (lf 882810542673657912) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1204363) (lf 3506545) (lf 1099005860212703327) (lf 1204363)) (node (lf 1071961176664227982) (lf 105564055797824) (lf 1098997067743658026) (lf 1071961176664227982)) (node (lf 119311441748119) (lf 1116988373152940060) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445854497302812360888) (lf 138546787287118) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3154255887) (lf 11274838040) (lf 1098959682335047692) (lf 3154255887)) (node (lf 4362543129) (lf 136347495104528) (lf 8560181070686570725444) (lf 4362543129)) (node (lf 1876131) (lf 100066833334326) (lf 1876131) (lf 1876131)) (node (lf 1007735) (lf 1062926485121916940) (lf 1007735) (lf 1007735))) (node (node (lf 3959644179) (lf 136352529055772) (lf 846774596413128754) (lf 3959644179)) (node (lf 96716463925156082222497824) (lf 105560632983568) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7315742795) (lf 105564659630144) (lf 7315742795) (lf 7315742795)) (node (lf 3490073) (lf 122610043371558) (lf 3490073) (lf 3490073))) (node (node (lf 10847144912192639614982) (lf 837765192095219747) (lf 14495907876) (lf 10847144912192639614982)) (node (lf 99740291233317385788735498) (lf 864791188308672536) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224480056519836713138) (lf 1135002771931398190) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3293509) (lf 1004411581708681284) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221666949) (lf 3391869) (lf 909808497716707336) (lf 13221666949)) (node (lf 133603213598867) (lf 136352529055822) (lf 891820483057057840) (lf 133603213598867)) (node (lf 67626072629275) (lf 981890277923356700) (lf 67626072629275) (lf 67626072629275)) (node (lf 16980599019) (lf 138546787516500) (lf 16980599019) (lf 16980599019))) (node (node (lf 1204243) (lf 105564055535640) (lf 8707709956493916209164) (lf 1204243)) (node (lf 94905178124558541550665770) (lf 100066832859152) (lf 8707854102468317904964) (lf 94905178124558541550665770)) (node (lf 7852630117) (lf 1116998271979421760) (lf 7852630117) (lf 7852630117)) (node (lf 2023615) (lf 108861584040006) (lf 2023615) (lf 2023615))) (node (node (lf 85837127663781805736280076) (lf 13087604814) (lf 882808890990297148) (lf 85837127663781805736280076)) (node (lf 680003) (lf 138546787516432) (lf 680003) (lf 680003)) (node (lf 9224444023324234301610) (lf 117659287683158) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3227941) (lf 105015977410608) (lf 3227941) (lf 3227941))) (node (node (lf 101166412513416) (lf 95668451147822) (lf 891816085010481188) (lf 101166412513416)) (node (lf 1810573) (lf 1116998268757737496) (lf 1810573) (lf 1810573)) (node (lf 138554908754148) (lf 100063075106870) (lf 138554908754148) (lf 138554908754148)) (node (lf 3457359) (lf 1098986074036666436) (lf 3457359) (lf 3457359)))) (node (node (node (lf 7305658333200028598407) (lf 136352529055779) (lf 8560054936911655288840) (lf 7305658333200028598407)) (node (lf 1387141674337452068) (lf 117655261069347) (lf 9002839868166017318962) (lf 1387141674337452068)) (node (lf 68725718605853) (lf 7516979228) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329366077) (lf 74773166325768) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10000416900) (lf 136352529055768) (lf 101165002326052) (lf 10000416900)) (node (lf 9224227823600260169882) (lf 11543412752) (lf 1062977069904658536) (lf 9224227823600260169882)) (node (lf 7047274567) (lf 1117012565630582874) (lf 7047274567) (lf 7047274567)) (node (lf 17249018049) (lf 122606955348004) (lf 17249018049) (lf 17249018049))) (node (node (lf 1269911) (lf 138549740724348) (lf 1098987170662613062) (lf 1269911)) (node (lf 12027736550504854511682) (lf 11544100888) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7584211047) (lf 819750796135940142) (lf 7584211047) (lf 7584211047)) (node (lf 3506479) (lf 129749620613168) (lf 3506479) (lf 3506479))) (node (node (lf 129205167038635) (lf 963877534855512118) (lf 1062958370958917668) (lf 129205167038635)) (node (lf 63228026216531) (lf 11544100892) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880247) (lf 1116994970223018042) (lf 16577880247) (lf 16577880247)) (node (lf 3178845) (lf 118760813355082) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 155655) (lf 3342697) (lf 122610312216668) (lf 155655)) (node (lf 25841409253391) (lf 1116994973108994106) (lf 972878685722312742) (lf 25841409253391)) (node (lf 64327135158341) (lf 119858310889500) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775325369) (lf 981890278326222912) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1155085) (lf 119857706909712) (lf 8560280116893024223240) (lf 1155085)) (node (lf 7010591510958326464662) (lf 1879244816) (lf 1098997068683182136) (lf 7010591510958326464662)) (node (lf 843877) (lf 864786797241565230) (lf 843877) (lf 843877)) (node (lf 139104664527037) (lf 105012755988492) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 31337759301641) (lf 5637693468) (lf 101165002326064) (lf 31337759301641)) (node (lf 138551351550124) (lf 1116992771199516688) (lf 138551351550124) (lf 138551351550124)) (node (lf 1621361844068098150) (lf 100067101540406) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3244301) (lf 122610311200804) (lf 3244301) (lf 3244301))) (node (node (lf 1335331) (lf 11543642147) (lf 118758396182564) (lf 1335331)) (node (lf 1908953) (lf 136350985551896) (lf 1908953) (lf 1908953)) (node (lf 7986896947) (lf 1116988373153202222) (lf 7986896947) (lf 7986896947)) (node (lf 3350935) (lf 122610043519032) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 3309941) (lf 6272523563778688778248) (lf 7158066364012550996100)) (node (lf 62125695688721) (lf 1116998268757737507) (lf 118759201587248) (lf 62125695688721)) (node (lf 9076798002144061472918) (lf 100062001020956) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445854496202495295672) (lf 136347495694414) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 5301985295) (lf 11543273496) (lf 1044912086343516172) (lf 5301985295)) (node (lf 106115288719529) (lf 95660598853648) (lf 8560199085085080240196) (lf 106115288719529)) (node (lf 1892515) (lf 102265856360506) (lf 1892515) (lf 1892515)) (node (lf 974943) (lf 105014501736486) (lf 974943) (lf 974943))) (node (node (lf 12550627475) (lf 11544101027) (lf 1044932980017791026) (lf 12550627475)) (node (lf 96718788228421268019740704) (lf 119852807913488) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 8255266859) (lf 105564659777600) (lf 8255266859) (lf 8255266859)) (node (lf 3440925) (lf 122606955397162) (lf 3440925) (lf 3440925))) (node (node (lf 100616656707719) (lf 864786796906020910) (lf 846774590507466788) (lf 100616656707719)) (node (lf 1663173) (lf 1116992771199516696) (lf 1663173) (lf 1663173)) (node (lf 68727597867093) (lf 837769593765707830) (lf 68727597867093) (lf 68727597867093)) (node (lf 3227975) (lf 945863680263340100) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1543577607) (lf 3539325) (lf 1044916486538067976) (lf 1543577607)) (node (lf 1089973376418857106) (lf 119859854393428) (lf 1098986069003108400) (lf 1089973376418857106)) (node (lf 138003407855819) (lf 1135012667535654940) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846315707) (lf 1135026961187078234) (lf 16846315707) (lf 16846315707))) (node (node (lf 5570453523) (lf 5235040280) (lf 9002893890470824935436) (lf 5570453523)) (node (lf 103916399648939) (lf 11274977296) (lf 9003074065242245660740) (lf 103916399648939)) (node (lf 7852564517) (lf 136350717116494) (lf 7852564517) (lf 7852564517)) (node (lf 8658067577) (lf 122609640570962) (lf 8658067577) (lf 8658067577))) (node (node (lf 270359) (lf 11275075619) (lf 990895282047385660) (lf 270359)) (node (lf 1728707) (lf 95660598853656) (lf 1728707) (lf 1728707)) (node (lf 13429788193594314408036) (lf 119858311069786) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3211559) (lf 108864469516336) (lf 3211559) (lf 3211559))) (node (node (lf 1044936279962468488) (lf 107214061568046) (lf 1044938474622779428) (lf 1044936279962468488)) (node (lf 15906414733) (lf 119852807913496) (lf 15906414733) (lf 15906414733)) (node (lf 8121147495) (lf 1135007169977909302) (lf 8121147495) (lf 8121147495)) (node (lf 3195219) (lf 909835982755938374) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1188959098322862084) (lf 13086457872) (lf 7231970428395444469768) (lf 1188959098322862084)) (node (lf 1387172460931465252) (lf 119857706958938) (lf 7305793456577180106802) (lf 1387172460931465252)) (node (lf 68725718556701) (lf 138546787516444) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672658419772) (lf 909801897895477256) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1220740) (lf 11275624476) (lf 111060607123492) (lf 1220740)) (node (lf 68723839311931) (lf 11543642128) (lf 68723839311931) (lf 68723839311931)) (node (lf 16040927463) (lf 138549740404832) (lf 16040927463) (lf 16040927463)) (node (lf 3195139) (lf 107764957872164) (lf 3195139) (lf 3195139))) (node (node (lf 1564823) (lf 107214062059566) (lf 990907376675291218) (lf 1564823)) (node (lf 15503909063) (lf 105564391079960) (lf 15503909063) (lf 15503909063)) (node (lf 7449731119) (lf 7084387489496965791790) (lf 7449731119) (lf 7449731119)) (node (lf 3244337) (lf 882810542271004722) (lf 3244337) (lf 3244337))) (node (node (lf 8633913991695816810658) (lf 100066497790006) (lf 990907372917112868) (lf 8633913991695816810658)) (node (lf 102158438020456222141603906) (lf 105564391079964) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 9150697582724241866934) (lf 1116994970223116346) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 3375457) (lf 1004423676739420234) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1106053) (lf 3244397) (lf 129757339123820) (lf 1106053)) (node (lf 91277957943849737030778894) (lf 105564055650368) (lf 846770192460939306) (lf 91277957943849737030778894)) (node (lf 1531287651155091524) (lf 138550008840220) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 136905641238745) (lf 1116998268758130752) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1206973497100812292) (lf 10939662352) (lf 81373256089612) (lf 1206973497100812292)) (node (lf 9076653868811560468630) (lf 100059182202896) (lf 9002893916859104002108) (lf 9076653868811560468630)) (node (lf 942187) (lf 95668786692142) (lf 942187) (lf 942187)) (node (lf 9445872513900345131196) (lf 860288693293219852) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1261038683667218440) (lf 119859854393372) (lf 111060607123504) (lf 1261038683667218440)) (node (lf 516151) (lf 102261024309264) (lf 516151) (lf 516151)) (node (lf 15638257833) (lf 100067101769782) (lf 15638257833) (lf 15638257833)) (node (lf 3408145) (lf 129755190755364) (lf 3408145) (lf 3408145))) (node (node (lf 417827) (lf 136350985551907) (lf 846770192460890148) (lf 417827)) (node (lf 1044953874094915720) (lf 864786790262095896) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16846332147) (lf 95665028497454) (lf 16846332147) (lf 16846332147)) (node (lf 3473729) (lf 1004410481660166204) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630585349) (lf 3424633) (lf 8707493781512778776584) (lf 4630585349)) (node (lf 1369155863667154960) (lf 1135012670153392192) (lf 1098979471933243440) (lf 1369155863667154960)) (node (lf 1794139) (lf 864793387331960860) (lf 1794139) (lf 1794139)) (node (lf 8389615707) (lf 119853210615892) (lf 8389615707) (lf 8389615707))) (node (node (lf 9346855575561) (lf 100059182293016) (lf 8117333081340843999244) (lf 9346855575561)) (node (lf 105565532897448) (lf 5637373968) (lf 8560235113882099269700) (lf 105565532897448)) (node (lf 1990851) (lf 1116994973444538426) (lf 1990851) (lf 1990851)) (node (lf 2105583) (lf 105015307042866) (lf 2105583) (lf 2105583))) (node (node (lf 14698373275) (lf 107214062026798) (lf 882806691967041592) (lf 14698373275)) (node (lf 1153027620231151800) (lf 138546787287056) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16846266603) (lf 11543511118) (lf 16846266603) (lf 16846266603)) (node (lf 3359007) (lf 118760074985514) (lf 3359007) (lf 3359007))) (node (node (lf 6715398561535624495238) (lf 95663149137955) (lf 846777889042399268) (lf 6715398561535624495238)) (node (lf 15906463941) (lf 102260219002904) (lf 15906463941) (lf 15906463941)) (node (lf 8389566549) (lf 864791191529979958) (lf 8389566549) (lf 8389566549)) (node (lf 3195211) (lf 122610043617348) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9597689991) (lf 3441023) (lf 118756382900232) (lf 9597689991)) (node (lf 7852204083) (lf 7516880931) (lf 134154915053616) (lf 7852204083)) (node (lf 9224371956933029609626) (lf 119852807913500) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2072701) (lf 1135043453861691504) (lf 2072701) (lf 2072701))) (node (node (lf 14161191059) (lf 13086916632) (lf 1062968268711362572) (lf 14161191059)) (node (lf 138001394393259) (lf 11275206672) (lf 8117513259410799607882) (lf 138001394393259)) (node (lf 15638241477) (lf 11275075668) (lf 15638241477) (lf 15638241477)) (node (lf 8658034801) (lf 122610311659612) (lf 8658034801) (lf 8658034801))) (node (node (lf 778267) (lf 11275206691) (lf 945863683820109892) (lf 778267)) (node (lf 1459221259480481796) (lf 5234720792) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1639378441600868452) (lf 136350985551968) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3162411) (lf 122609103093808) (lf 3162411) (lf 3162411))) (node (node (lf 10994520702000933650442) (lf 1135002774548742190) (lf 118760409694244) (lf 10994520702000933650442)) (node (lf 43435743043599) (lf 138546787287064) (lf 43435743043599) (lf 43435743043599)) (node (lf 7986896951) (lf 864793389479493690) (lf 7986896951) (lf 7986896951)) (node (lf 3424597) (lf 122610043633734) (lf 3424597) (lf 3424597)))) (node (node (node (lf 92368171745412) (lf 13087637520) (lf 8560136001704948105224) (lf 92368171745412)) (node (lf 65424633258023) (lf 1135026965952036954) (lf 1098997068280528946) (lf 65424633258023)) (node (lf 1826911) (lf 102266125484090) (lf 1826911) (lf 1826911)) (node (lf 114852675792886373586534460) (lf 122610043125768) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 3691192343) (lf 11544059932) (lf 127553281785892) (lf 3691192343)) (node (lf 4362575901) (lf 837765192095219728) (lf 4362575901) (lf 4362575901)) (node (lf 16040911047) (lf 819750801236213806) (lf 16040911047) (lf 16040911047)) (node (lf 3285391) (lf 108858027065380) (lf 3285391) (lf 3285391))) (node (node (lf 1318945) (lf 107214867365946) (lf 120960775782492) (lf 1318945)) (node (lf 14564253893) (lf 136350717116440) (lf 14564253893) (lf 14564253893)) (node (lf 62129856946281) (lf 9150422825756193669166) (lf 62129856946281) (lf 62129856946281)) (node (lf 3424565) (lf 909832140035276850) (lf 3424565) (lf 3424565))) (node (node (lf 103915460059277) (lf 1135014320695902262) (lf 129756868476964) (lf 103915460059277)) (node (lf 102158438020456222074355730) (lf 119858042454044) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 66528306077753) (lf 105558754050112) (lf 66528306077753) (lf 66528306077753)) (node (lf 3490145) (lf 1062960569982378058) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1597573) (lf 3375473) (lf 1062970465587028060) (lf 1597573)) (node (lf 131403384938639) (lf 107215269298240) (lf 9002857878166480322602) (lf 131403384938639)) (node (lf 12618104422856248672326) (lf 95663149137948) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 141303956185273) (lf 119852807913550) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 11610988677) (lf 138549404860432) (lf 118757189058572) (lf 11610988677)) (node (lf 8120639543) (lf 5637341200) (lf 1098997068951617596) (lf 8120639543)) (node (lf 1892581) (lf 864791195288076342) (lf 1892581) (lf 1892581)) (node (lf 9445872510601273245884) (lf 118756651819020) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1946378259) (lf 13087146012) (lf 127553281785904) (lf 1946378259)) (node (lf 1564855) (lf 105558753935376) (lf 1564855) (lf 1564855)) (node (lf 16712016041) (lf 102266124795962) (lf 16712016041) (lf 16712016041)) (node (lf 3375385) (lf 122606686961702) (lf 3375385) (lf 3375385))) (node (node (lf 1315106069256880132) (lf 138550009159804) (lf 97859890708516) (lf 1315106069256880132)) (node (lf 12175328519692063694914) (lf 95665028186136) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16577880243) (lf 95665028595758) (lf 16577880243) (lf 16577880243)) (node (lf 3178821) (lf 1004423675799896124) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9463472261) (lf 3187075) (lf 828743704423890952) (lf 9463472261)) (node (lf 92487031319406406267060242) (lf 119859854393422) (lf 990895278289027120) (lf 92487031319406406267060242)) (node (lf 67626206978123) (lf 1116994970222805020) (lf 67626206978123) (lf 67626206978123)) (node (lf 8255266907) (lf 7516979284) (lf 8255266907) (lf 8255266907))) (node (node (lf 26939175837705) (lf 102265520603160) (lf 8117369110137863028748) (lf 26939175837705)) (node (lf 1531963) (lf 136347495137296) (lf 1044953873959944260) (lf 1531963)) (node (lf 7315726437) (lf 963875884648546368) (lf 7315726437) (lf 7315726437)) (node (lf 2056431) (lf 122608164175932) (lf 2056431) (lf 2056431))) (node (node (lf 51131384569869) (lf 107214867333178) (lf 990893083024130104) (lf 51131384569869)) (node (lf 1597507) (lf 7516979216) (lf 1597507) (lf 1597507)) (node (lf 16040943787) (lf 11543511124) (lf 16040943787) (lf 16040943787)) (node (lf 3490079) (lf 1062972119015325738) (lf 3490079) (lf 3490079))) (node (node (lf 8486322024707295297670) (lf 963865988708352046) (lf 1044936275599491108) (lf 8486322024707295297670)) (node (lf 1810629) (lf 1135009369000722456) (lf 1810629) (lf 1810629)) (node (lf 1135043461982863588) (lf 963870381587464246) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3342667) (lf 1044942872669577284) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11208351879) (lf 11275624515) (lf 1098953083654012936) (lf 11208351879)) (node (lf 4094107685) (lf 136352529055828) (lf 1099005860212703280) (lf 4094107685)) (node (lf 68725987057755) (lf 138546787287068) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727732019261) (lf 122609103093823) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14161240211) (lf 13087014936) (lf 91269397528612) (lf 14161240211)) (node (lf 7010609527555859234970) (lf 100067101294608) (lf 990910679370924114) (lf 7010609527555859234970)) (node (lf 1099008067021611204) (lf 117659019247702) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 8657969217) (lf 129757338566764) (lf 8657969217) (lf 8657969217))) (node (node (lf 1319067) (lf 136350717116451) (lf 1062957274131955780) (lf 1319067)) (node (lf 1613957) (lf 6442680344) (lf 1613957) (lf 1613957)) (node (lf 15906676909) (lf 1135043457082949752) (lf 15906676909) (lf 15906676909)) (node (lf 3326251) (lf 14967046192) (lf 3326251) (lf 3326251))) (node (node (lf 102816082665643) (lf 878307492667850806) (lf 1098986069003108388) (lf 102816082665643)) (node (lf 50033618231379) (lf 138546787385368) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130791) (lf 102261024473146) (lf 16712130791) (lf 16712130791)) (node (lf 3490135) (lf 1062958370959122502) (lf 3490135) (lf 3490135)))) (node (node (node (lf 5033517067) (lf 102265520603152) (lf 8117450172732132589576) (lf 5033517067)) (node (lf 93696104730989123407855638) (lf 136352529055840) (lf 972885284000137272) (lf 93696104730989123407855638)) (node (lf 778319) (lf 117659288272982) (lf 778319) (lf 778319)) (node (lf 139105067180221) (lf 1044909887320743944) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 3691175943) (lf 100066497314844) (lf 846767999343362086) (lf 3691175943)) (node (lf 106115557187757) (lf 95665028186128) (lf 106115557187757) (lf 106115557187757)) (node (lf 15503777959) (lf 981880387821846574) (lf 15503777959) (lf 15503777959)) (node (lf 3350935) (lf 115461539381284) (lf 3350935) (lf 3350935))) (node (node (lf 6509830173) (lf 13087637582) (lf 1044956069761974364) (lf 6509830173)) (node (lf 15638143175) (lf 102266124582936) (lf 15638143175) (lf 15638143175)) (node (lf 70926084186161) (lf 7896071250339426730030) (lf 70926084186161) (lf 70926084186161)) (node (lf 3506487) (lf 990889780932476978) (lf 3506487) (lf 3506487))) (node (node (lf 103365704237196) (lf 107214866645050) (lf 1098999263142838308) (lf 103365704237196)) (node (lf 133605361344659) (lf 138549740404764) (lf 133605361344659) (lf 133605361344659)) (node (lf 13872496543863466164280) (lf 963875879145603136) (lf 13872496543863466164280) (lf 13872496543863466164280)) (node (lf 3195235) (lf 122610043732050) (lf 3195235) (lf 3195235)))))) (node (node (node (node (node (lf 286725) (lf 3211625) (lf 1062972121699680338) (lf 286725)) (node (lf 1433647) (lf 102265521045562) (lf 846767993437683750) (lf 1433647)) (node (lf 8929206034056095482002) (lf 11543363612) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775554745) (lf 1135012667535818816) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 11476885643) (lf 13086867472) (lf 8117513223126915891208) (lf 11476885643)) (node (lf 135802102669479) (lf 138549404860528) (lf 990910677626093624) (lf 135802102669479)) (node (lf 12987084341976450695200) (lf 138550009200764) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 141304224653501) (lf 1099000913752653832) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14429642887) (lf 107215269134364) (lf 846770198366617642) (lf 14429642887)) (node (lf 1135012671898730668) (lf 100061195714576) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 13282196226605860044900) (lf 837769597792239670) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326217) (lf 14967046180) (lf 3326217) (lf 3326217))) (node (node (lf 6509830161) (lf 11544060000) (lf 1099008061383540844) (lf 6509830161)) (node (lf 1613961) (lf 119858310889496) (lf 1613961) (lf 1613961)) (node (lf 13577380161132323209264) (lf 9298023799943902789678) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3473723) (lf 1004410481391730744) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597579) (lf 3539313) (lf 1099008059235991647) (lf 1597579)) (node (lf 8781505959233624260750) (lf 107215269396544) (lf 8707908131370195288106) (lf 8781505959233624260750)) (node (lf 9076798002144061571270) (lf 1135002771930857500) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854497302812229816) (lf 117654187327566) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 5301739535) (lf 13087604760) (lf 846753699786424332) (lf 5301739535)) (node (lf 8120705081) (lf 138546786795536) (lf 9002902928456405270596) (lf 8120705081)) (node (lf 1925351) (lf 1135007172930797622) (lf 1925351) (lf 1925351)) (node (lf 1007727) (lf 1098955282677751820) (lf 1007727) (lf 1007727))) (node (node (lf 6107127827) (lf 138549404860444) (lf 882803393432158258) (lf 6107127827)) (node (lf 96718788228421268288241712) (lf 1116998268757737488) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7315742763) (lf 105564659679296) (lf 7315742763) (lf 7315742763)) (node (lf 3522841) (lf 1004423674323501094) (lf 3522841) (lf 3522841))) (node (node (lf 100617059377319) (lf 837765199141748782) (lf 120952453464100) (lf 100617059377319)) (node (lf 15772377291) (lf 100061195714584) (lf 15772377291) (lf 15772377291)) (node (lf 2007157) (lf 9298276001523035996206) (lf 2007157) (lf 2007157)) (node (lf 3342661) (lf 909834889686761540) (lf 3342661) (lf 3342661)))) (node (node (node (lf 882786900221427845) (lf 3416479) (lf 945837294735736840) (lf 882786900221427845)) (node (lf 837769598262853778) (lf 138549404860494) (lf 945863679390810160) (lf 837769598262853778)) (node (lf 104575551798932480008470554) (lf 105559559241756) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16980599003) (lf 1135043453861691476) (lf 16980599003) (lf 16980599003))) (node (node (lf 5570224147) (lf 105557613084696) (lf 972885281047347212) (lf 5570224147)) (node (lf 94905178124558541550665754) (lf 102265856147472) (lf 9003002007648207601732) (lf 94905178124558541550665754)) (node (lf 7315693637) (lf 1135012670488936512) (lf 7315693637) (lf 7315693637)) (node (lf 1958111) (lf 111060607295562) (lf 1958111) (lf 1958111))) (node (node (lf 10478164998020038606860) (lf 11274977315) (lf 909830488754569276) (lf 10478164998020038606860)) (node (lf 1614019) (lf 1135043453861691408) (lf 1614019) (lf 1614019)) (node (lf 1941613) (lf 117659287814230) (lf 1941613) (lf 1941613)) (node (lf 3309861) (lf 107764957872176) (lf 3309861) (lf 3309861))) (node (node (lf 127555698237606) (lf 95663954616366) (lf 909830483788398628) (lf 127555698237606)) (node (lf 1941645) (lf 5637783576) (lf 1941645) (lf 1941645)) (node (lf 138555110105316) (lf 1116992771199860790) (lf 138555110105316) (lf 138555110105316)) (node (lf 3490127) (lf 1098986069003329604) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1122313) (lf 10938941456) (lf 8707628889501600137224) (lf 1122313)) (node (lf 11363716799950966112292) (lf 117660831318102) (lf 7231970451485188653106) (lf 11363716799950966112292)) (node (lf 68725987057749) (lf 136347495694364) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727329235005) (lf 882810539452432392) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1220754) (lf 138549404860440) (lf 103364025614372) (lf 1220754)) (node (lf 1548349) (lf 117659287601168) (lf 9003074085033454960744) (lf 1548349)) (node (lf 7047274535) (lf 1135026964140097626) (lf 7047274535) (lf 7047274535)) (node (lf 141304157634752) (lf 12818186276) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 1269903) (lf 138549740404803) (lf 1044946174157324362) (lf 1269903)) (node (lf 12027664488512300269574) (lf 95668786282520) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7584211023) (lf 819750797209681966) (lf 7584211023) (lf 7584211023)) (node (lf 3522863) (lf 129757338239024) (lf 3522863) (lf 3522863))) (node (node (lf 102816082649227) (lf 981891933365026870) (lf 990902974870536228) (lf 102816082649227)) (node (lf 50033618214931) (lf 95668786282524) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577781975) (lf 1135009369000935482) (lf 16577781975) (lf 16577781975)) (node (lf 3244381) (lf 118760812568650) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 155659) (lf 3506539) (lf 127557845188703) (lf 155659)) (node (lf 61026049810471) (lf 1116994970222878778) (lf 9002857875967457067046) (lf 61026049810471)) (node (lf 64327672045637) (lf 11543511068) (lf 64327672045637) (lf 64327672045637)) (node (lf 141303956283625) (lf 981890279399964736) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 15944059559947) (lf 119859854393360) (lf 9003001974662858768392) (lf 15944059559947)) (node (lf 9076653869361651925158) (lf 11274485776) (lf 972885284268572732) (lf 9076653869361651925158)) (node (lf 876645) (lf 95668786544686) (lf 876645) (lf 876645)) (node (lf 139104664395965) (lf 76972189581324) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10330428900450345598984) (lf 13086916636) (lf 103364025614384) (lf 10330428900450345598984)) (node (lf 1564735) (lf 1135007169977434128) (lf 1564735) (lf 1564735)) (node (lf 1621361844068098148) (lf 963870387358842934) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3293453) (lf 127550328660004) (lf 3293453) (lf 3293453))) (node (node (lf 303139) (lf 11544060016) (lf 990883183660941348) (lf 303139)) (node (lf 1777801) (lf 138550008840216) (lf 1777801) (lf 1777801)) (node (lf 8255332403) (lf 963865983540953134) (lf 8255332403) (lf 8255332403)) (node (lf 3375425) (lf 1044940129259290680) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1089541) (lf 3252619) (lf 6936606350433440595976) (lf 1089541)) (node (lf 62126769446929) (lf 1116998271643877440) (lf 990889780730806320) (lf 62126769446929)) (node (lf 9076798001593970114710) (lf 100063074762780) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056315) (lf 138546787385422) (lf 2056315) (lf 2056315))) (node (node (lf 11745222795) (lf 13087637528) (lf 1062926485121433612) (lf 11745222795)) (node (lf 136902151184567) (lf 100059182235664) (lf 8707773037675025088580) (lf 136902151184567)) (node (lf 1990891) (lf 981886984623177786) (lf 1990891) (lf 1990891)) (node (lf 115457138689183988937637950) (lf 122606956216362) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698111123) (lf 11544100931) (lf 1062947378527305778) (lf 14698111123)) (node (lf 106115557171361) (lf 6443139088) (lf 106115557171361) (lf 106115557171361)) (node (lf 7181262891) (lf 105564659908672) (lf 7181262891) (lf 7181262891)) (node (lf 3473693) (lf 882810541734133802) (lf 3473693) (lf 3473693))) (node (node (lf 127005875314855) (lf 864786790463569966) (lf 118759201587236) (lf 127005875314855)) (node (lf 1810635) (lf 1135007169977434136) (lf 1810635) (lf 1810635)) (node (lf 8389599349) (lf 9150422830154240180278) (lf 8389599349) (lf 8389599349)) (node (lf 3293511) (lf 1004418178778546244) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2617319431) (lf 3359103) (lf 1062930885047582728) (lf 2617319431)) (node (lf 8929061901273685835922) (lf 6443139107) (lf 1098987168514752560) (lf 8929061901273685835922)) (node (lf 9224371956933029675210) (lf 5637783580) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250203) (lf 136347495825504) (lf 16846250203) (lf 16846250203))) (node (node (lf 10134659219) (lf 13086867480) (lf 8117459182130410602508) (lf 10134659219)) (node (lf 103916399648923) (lf 117659019165712) (lf 1062968272603676742) (lf 103916399648923)) (node (lf 6778560549) (lf 138549740404814) (lf 6778560549) (lf 6778560549)) (node (lf 8658067569) (lf 14497079444) (lf 8658067569) (lf 8658067569))) (node (node (lf 778273) (lf 11275624544) (lf 1062952876085444668) (lf 778273)) (node (lf 1613893) (lf 100059182235672) (lf 1613893) (lf 1613893)) (node (lf 1639371844329750628) (lf 1117012565899018330) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3227943) (lf 122608834625584) (lf 3227943) (lf 3227943))) (node (node (lf 127555698237576) (lf 1116988373152940067) (lf 1062952873400696868) (lf 127555698237576)) (node (lf 15906611341) (lf 6443139096) (lf 15906611341) (lf 15906611341)) (node (lf 8121147479) (lf 9298276005921082507318) (lf 8121147479) (lf 8121147479)) (node (lf 3277139) (lf 1004413780866187334) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1188963496369373188) (lf 11275624464) (lf 7453331357280361742344) (lf 1188963496369373188)) (node (lf 1387172460931514404) (lf 119859854442586) (lf 972885283597484082) (lf 1387172460931514404)) (node (lf 12839492374438441861204) (lf 1135043453861691420) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 114852675792889672658288700) (lf 1004413776705437704) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1237015) (lf 11274838044) (lf 115458653700132) (lf 1237015)) (node (lf 4094124061) (lf 136350985551888) (lf 4094124061) (lf 4094124061)) (node (lf 16577798375) (lf 136350717116528) (lf 16577798375) (lf 16577798375)) (node (lf 3219847) (lf 107758515421220) (lf 3219847) (lf 3219847))) (node (node (lf 1564815) (lf 100067102187574) (lf 1044950572203835474) (lf 1564815)) (node (lf 14430036103) (lf 11274977304) (lf 14430036103) (lf 14430036103)) (node (lf 16040943791) (lf 837765193840148526) (lf 16040943791) (lf 16040943791)) (node (lf 3326257) (lf 882803389875388466) (lf 3326257) (lf 3326257))) (node (node (lf 8633859947400709554314) (lf 107214598438966) (lf 1098993765584617508) (lf 8633859947400709554314)) (node (lf 102157552558725185994768402) (lf 11274928156) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2039929) (lf 1135009369001033786) (lf 2039929) (lf 2039929)) (node (lf 3408225) (lf 1044946177043005514) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1138821) (lf 3309933) (lf 134155385634932) (lf 1138821)) (node (lf 96218744414351) (lf 107215269249088) (lf 6936777505910978658346) (lf 96218744414351)) (node (lf 1761367) (lf 819750793317302300) (lf 1761367) (lf 1761367)) (node (lf 136905641238713) (lf 1135012667536048192) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1206980094170578948) (lf 13087146000) (lf 828743704692326412) (lf 1206980094170578948)) (node (lf 1515577) (lf 102258473893904) (lf 8117459208518689669180) (lf 1515577)) (node (lf 876579) (lf 95668786823214) (lf 876579) (lf 876579)) (node (lf 9445872513900345000124) (lf 882810539720867852) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10330428900450345598984) (lf 10939531292) (lf 115458653700144) (lf 10330428900450345598984)) (node (lf 516143) (lf 102262098051088) (lf 516143) (lf 516143)) (node (lf 16712016101) (lf 1116992774689718326) (lf 16712016101) (lf 16712016101)) (node (lf 3457297) (lf 129757338239012) (lf 3457297) (lf 3457297))) (node (node (lf 1368227) (lf 136350985904248) (lf 990885382684229668) (lf 1368227)) (node (lf 1663051) (lf 95662746484760) (lf 1663051) (lf 1663051)) (node (lf 16443662547) (lf 1116988373153251374) (lf 16443662547) (lf 16443662547)) (node (lf 3506497) (lf 1004413780195098684) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483134469) (lf 3449251) (lf 81372987555848) (lf 2483134469)) (node (lf 1466419) (lf 1135014321366990912) (lf 882808885621522480) (lf 1466419)) (node (lf 51133398278219) (lf 102260219002908) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615675) (lf 119854284357716) (lf 8389615675) (lf 8389615675))) (node (node (lf 26939175854093) (lf 100066497314840) (lf 8560054939110678544396) (lf 26939175854093)) (node (lf 136352328261814) (lf 119852807454736) (lf 8707809066472044118084) (lf 136352328261814)) (node (lf 1990819) (lf 1135009371954053178) (lf 1990819) (lf 1990819)) (node (lf 2105567) (lf 122607493087282) (lf 2105567) (lf 2105567))) (node (node (lf 33537051025421) (lf 107214598897718) (lf 909828289731313720) (lf 33537051025421)) (node (lf 9445602264933595545760) (lf 119853210615824) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15906726091) (lf 11543642190) (lf 15906726091) (lf 15906726091)) (node (lf 3408159) (lf 1004423674591936554) (lf 3408159) (lf 3408159))) (node (node (lf 8486322024707362447522) (lf 95668451049518) (lf 882806686598234148) (lf 8486322024707362447522)) (node (lf 15906611403) (lf 102261024309272) (lf 15906611403) (lf 15906611403)) (node (lf 112434676557187077582389332) (lf 9150449851752004452406) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3244363) (lf 990899676537126980) (lf 3244363) (lf 3244363)))) (node (node (node (lf 10134560903) (lf 3473791) (lf 990866690986508296) (lf 10134560903)) (node (lf 4094058533) (lf 10939662420) (lf 1044956066809086000) (lf 4094058533)) (node (lf 9224371956382669815962) (lf 6443139100) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732084845) (lf 122604673818632) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12013723795) (lf 117658683621400) (lf 8560280119092047478796) (lf 12013723795)) (node (lf 138001394393243) (lf 136350717116432) (lf 1098997069891141706) (lf 138001394393243)) (node (lf 16443613413) (lf 11275206740) (lf 16443613413) (lf 16443613413)) (node (lf 8658034785) (lf 127553281785951) (lf 8658034785) (lf 8658034785))) (node (node (lf 188431) (lf 11275624560) (lf 118760410349636) (lf 188431)) (node (lf 11953940565910645915652) (lf 5637373976) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16980484331) (lf 138550008840288) (lf 16980484331) (lf 16980484331)) (node (lf 3195179) (lf 122609640030256) (lf 3195179) (lf 3195179))) (node (node (lf 10994736881380318601250) (lf 1135014320159031342) (lf 990899676335603748) (lf 10994736881380318601250)) (node (lf 12322920488879339945998) (lf 119853210615832) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7986798647) (lf 864793390553235514) (lf 7986798647) (lf 7986798647)) (node (lf 3359063) (lf 990900776048754758) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2885787659) (lf 107214061027344) (lf 8707709954294892953608) (lf 2885787659)) (node (lf 65424633159703) (lf 10939662432) (lf 972880885953560632) (lf 65424633159703)) (node (lf 794719) (lf 105564660367424) (lf 794719) (lf 794719)) (node (lf 139105067245805) (lf 990866691188293640) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 5838675991) (lf 11543273500) (lf 129752305074212) (lf 5838675991)) (node (lf 8389140541) (lf 864786790262095888) (lf 8389140541) (lf 8389140541)) (node (lf 16040911015) (lf 837765199745728558) (lf 16040911015) (lf 16040911015)) (node (lf 3293443) (lf 111063492804644) (lf 3293443) (lf 3293443))) (node (node (lf 2214830105) (lf 105564660326464) (lf 127557845549160) (lf 2214830105)) (node (lf 1777863) (lf 138549740404760) (lf 1777863) (lf 1777863)) (node (lf 62129856946225) (lf 9297996778346138517550) (lf 62129856946225) (lf 62129856946225)) (node (lf 3359031) (lf 1004413779524010034) (lf 3359031) (lf 3359031))) (node (node (lf 130304812884139) (lf 864793393975787578) (lf 134154915053604) (lf 130304812884139)) (node (lf 133605361377491) (lf 11275075612) (lf 133605361377491) (lf 133605361377491)) (node (lf 13872528070710259515496) (lf 105559559356480) (lf 13872528070710259515496) (lf 13872528070710259515496)) (node (lf 3514795) (lf 1062972121162809418) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138823) (lf 3441009) (lf 1099000919389798492) (lf 1138823)) (node (lf 855780147877691534) (lf 963877535526600768) (lf 7453367404769078444074) (lf 855780147877691534)) (node (lf 12618104422856248672278) (lf 981880382318559260) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303956054201) (lf 6443139150) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 94567463469188) (lf 138551552344080) (lf 990873291277959180) (lf 94567463469188)) (node (lf 35737953558553) (lf 119852807421968) (lf 8560280145480326545468) (lf 35737953558553)) (node (lf 1925349) (lf 100066833104950) (lf 1925349) (lf 1925349)) (node (lf 1056891) (lf 990868890211549196) (lf 1056891) (lf 1056891))) (node (node (lf 1946378251) (lf 136347495194652) (lf 129752305074224) (lf 1946378251)) (node (lf 1564847) (lf 963875879145439248) (lf 1564847) (lf 1564847)) (node (lf 1117020816129425576) (lf 102266124894266) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3408153) (lf 1004410480183771174) (lf 3408153) (lf 3408153))) (node (node (lf 1368103) (lf 138551552737404) (lf 101158828245028) (lf 1368103)) (node (lf 12175256455500754599946) (lf 1116988373152940056) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846315731) (lf 1116988373153349678) (lf 16846315731) (lf 16846315731)) (node (lf 3195205) (lf 1062952873400983612) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000343173) (lf 3219847) (lf 846758102933405704) (lf 10000343173)) (node (lf 102816619585683) (lf 10939531342) (lf 1044938474622779440) (lf 102816619585683)) (node (lf 51133398212635) (lf 1135009369000722460) (lf 51133398212635) (lf 51133398212635)) (node (lf 8255135803) (lf 136347495694420) (lf 8255135803) (lf 8255135803))) (node (node (lf 10035172900632860393480) (lf 102259078152216) (lf 972878683977482252) (lf 10035172900632860393480)) (node (lf 67623924949035) (lf 138546786828304) (lf 1062968272469459012) (lf 67623924949035)) (node (lf 7852597349) (lf 981890283158061120) (lf 7852597349) (lf 7852597349)) (node (lf 2056415) (lf 107764958527556) (lf 2056415) (lf 2056415))) (node (node (lf 10478020867438799962124) (lf 105564391079971) (lf 1044936278552674360) (lf 10478020867438799962124)) (node (lf 565315) (lf 136347495694352) (lf 565315) (lf 565315)) (node (lf 16846250187) (lf 11543642196) (lf 16846250187) (lf 16846250187)) (node (lf 3522847) (lf 105015306240048) (lf 3522847) (lf 3522847))) (node (node (lf 101716168335497) (lf 963877534318641198) (lf 1062950674377408548) (lf 101716168335497)) (node (lf 1941701) (lf 105558753935384) (lf 1941701) (lf 1941701)) (node (lf 1135043461982863588) (lf 100062001266742) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3359055) (lf 1062957277017636932) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13355835527) (lf 107215269134371) (lf 8707610875103090622472) (lf 13355835527)) (node (lf 7852236857) (lf 138551552344148) (lf 6936804531906789441586) (lf 7852236857)) (node (lf 53332555816989) (lf 119853210615836) (lf 53332555816989) (lf 53332555816989)) (node (lf 70926889558109) (lf 122609640030271) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 14161436819) (lf 10939662360) (lf 93468420816932) (lf 14161436819)) (node (lf 9224227824150620029098) (lf 102266124582928) (lf 1098997070428012626) (lf 9224227824150620029098)) (node (lf 1892455) (lf 1135024765116842070) (lf 1892455) (lf 1892455)) (node (lf 8657838145) (lf 134153237594228) (lf 8657838145) (lf 8657838145))) (node (node (lf 1319063) (lf 136350717116483) (lf 1098986071150985284) (lf 1319063)) (node (lf 1630279) (lf 7516422168) (lf 1630279) (lf 1630279)) (node (lf 16980484269) (lf 6863008546213539004462) (lf 16980484269) (lf 16980484269)) (node (lf 3359023) (lf 120959097602096) (lf 3359023) (lf 3359023))) (node (node (lf 96218878664843) (lf 107214598160438) (lf 118760543928356) (lf 96218878664843)) (node (lf 63227757764691) (lf 136347495825432) (lf 63227757764691) (lf 63227757764691)) (node (lf 16712130775) (lf 1116994970222968890) (lf 16712130775) (lf 16712130775)) (node (lf 3539287) (lf 1062972120894373958) (lf 3539287) (lf 3539287)))) (node (node (node (lf 9597722763) (lf 107214866432016) (lf 8560172030501967134728) (lf 9597722763)) (node (lf 93696104730989123407757334) (lf 138549404860512) (lf 8117450199120411656248) (lf 93696104730989123407757334)) (node (lf 1827035) (lf 119858311528538) (lf 1827035) (lf 1827035)) (node (lf 139105067049149) (lf 1062954524547579912) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 5838921751) (lf 107214597963804) (lf 882796796362391590) (lf 5838921751)) (node (lf 139101174472891) (lf 1116988373152940048) (lf 139101174472891) (lf 139101174472891)) (node (lf 9076870068535266164902) (lf 95669055127598) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178761) (lf 122609640030244) (lf 3178761) (lf 3178761))) (node (node (lf 2214797329) (lf 13087637588) (lf 1062970468271489116) (lf 2214797329)) (node (lf 14564253833) (lf 105564659515416) (lf 14564253833) (lf 14564253833)) (node (lf 70926084153393) (lf 8043645202929371578414) (lf 70926084153393) (lf 70926084153393)) (node (lf 3522871) (lf 1044940128856637490) (lf 3522871) (lf 3522871))) (node (node (lf 129754989961386) (lf 963877535123947578) (lf 1062977062656868388) (lf 129754989961386)) (node (lf 1089990970954113218) (lf 95669054717980) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13872528070710259417144) (lf 981890277923520576) (lf 13872528070710259417144) (lf 13872528070710259417144)) (node (lf 3228003) (lf 990907373118521426) (lf 3228003) (lf 3228003)))))))
set_option maxRecDepth 524288 in
private def p34426 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x202c382c7eb0e094c9e0cb84f3036d1d7e2c393270ebd1636052821289d313a42c682750936069437e880285c70c6c171539f86361924171539d8a8602240f8539b8d9a16bc3374225863e08929ccc4c10a1507560c9807703a94e5e11093958ae215bc25c4353867e0d4a9c9c19300ee076a9c8c37107294e3e2608356a71b1aec358862aa7171b3c3375389863616542cc82e4a70f00e41ac5385832601f40ed4359898e0d623aac4c70a4e0cfc0c980770072076c3aa83588f4b1fac3d250878d1e170283ed087211e103483e52fb89fa4bea3acc6e30d311c5e0c386db08ee15a418b80a5057a1fb43f9885110461cd43af884f0e2e20849c182130182030c2c2858703a2139c02780770062149c25e81db0eb61d643f5882f0dee1ffc3a780130936069407c85d502b61abc08d862f05c54e0e2b48317045a029410853818dc60ce29bfc6d306514df623b86db09114dee19f84c706a94de69af86e10d954dde305861d0d954dd603e81d88ee320f43b85373a6e6133426492cca6e7476c26291dc880f037c203427d862a09f29b8c6f30f3d4d1e1889346a6df00d41aa405f8692017c1b8536d805a4bfc1218290a6d71e3c9b4c8510ebd4d9e23b848902824d963f79363908e1caa9b0d3270f7d4d7e322864309714d7629d85728373065c0dc52fb832e4bea19dc3190dca0abc19d535b86320cea9acc4d30c2e147a9abc15301814d56091844aa6971e5c3fac7f70fe94d261818694a68f062419653418c7e04ac163533d88fe0c6c32986caa677168c06f824aa50f164c25c85dd0b8549de24d934b0aa542fe275805306d520568d9870180da1be63a186f3907e1c0202dc05b2512135493e84d309a24a2c9a390bf23724a3412d913b24c2034c976405b80b641ac8dc93550df24a1425d927709b24a2c29291b30e8a1bcc40a9287267a1532943d27709b24a2c9a0928d0cc60ef49435277a3724d0494684a5094249f49a4826304b644ec93b926101a60934166921b26764bb485f534980b641ac93e93550df24a141a184bb269118b603183948c5318b43598628a6ab00cc8dc46f98df20cfc9aa46f98df24d561d6927ca6a71bbc3a246f9a6a61e9437c8747069e4d049468501094a12848dc84dd0776098c12d90bf227649dc930933b01a60934166921aa6a712ec1aa53518cc6154a9a7c6f3102a153a9a6c7a90f394ce63d286f90e8e46ca02dd33900b54d2e408883d0ff54c3e2bd854e8dd714942a7405b80b600fc89d405ba372016c9a0928d094a128c016825b2276034c930419d8af6142202dc19d0dd649dc8dc8037217e016c90d81f52695016e0ce8059241a4d34945819100b64a0c272804924660824987921ea69b13648dc803b24f91bae9a0928d04c646e20cec6eb033a46e29a5c015013d201e1aa85530e971e84377c82f1029067602c920d032212ec0ce46eb8092016c94187410dd61d2c02c920d032213940d186ef2436082491946ef80b64a0c2728059241a1d04375874b009206440d18207094a127c0f786ef0aba4a2a377c4bb0e861bbc403805b2506139499e8508a68312ec26d91b924fa0cfc01d934126931d1c37c87a506a94d068dc84db24fa00ec25d91b28eab4d043aa5347a372151c01b928d031e12ec25284a1067e0d3c26e934724c244ec13180d3049a49dc15e82cd243601dc29381db0eaa1bac3ce881106b216d42a9534789a646e49a2c25b25194d0e2f5810905211ece3d99341907a1e7299fc3c1217d4cf62bd9232a67700e40c984cf03394ce689d9337804a005c07253358bd60424215533382fa056c243873510a21fb2998c0970f6620f4384460f8c06183c365532f81ee173c08b85ff265b1c943fb88388c3705840af82250d820a4a076c64708a5039e076801901cd1826041809e8aab182430d86ca8aa315542478550a657033c07153298a4a154a990c4b90ae6165436540d189261422067c0d1019e05ca935d3210e951a7618f82228d371a6c358869c8ea7066c93546fd8dfa1d4a3d7c7eb0f5d4c469888754a64f214440e5325907a1eca3d4c6eb0f514c8e3d49321907a201298fc83d0ea94c662939318a43f001c001852703b11f3e2938525243d1bd637a87cea63b142c98dc6ef100d1eae37787aaa63320442a953178f761d6a98ac55326271ecc988c83d10214c3e98781a28e9b20fc3a6421f863e087a3ddc6f90f754c3e3a6883f0ead4c3636a85faa61720f43a55309905e1d62983c4e70a154c1606a80eaa6071fcc980c8230e2d041e081810700594bfe082810100590ce618c8338a5fb029411480c2a5f7018c0dd4bc58f022144421432b86220caa2e3c0d3049517062e384a10b812eb65d68bc505520a745d24bc5975a36dc14d8bc4975b0a9c14c82a5175949ae06985990495497e14082b6a367063c0ce51ad832e12a412081bca35746ac92f91ad23a2094c93551aba356097c128825d236548d691a825f04ba46a28d6c25504c246b297cd2f51456220c11689b0a5eb4bd44e68229112d49968d0825b2455497e92f91aba4ca096413191aaa4cb470412b9264a5ef08ac1178af4a46b467c1319234a4bf46d492f825b24f54bd6115822f10ed4bce02e806102e54bc6115822f15fd4bbe35b86b1026a114a976c04101d54bae97580310066424a975d037006e40aa974c1890651) (ReplayFast.packedGroup 6 0x50960e88200a6af4d5c0a254238bd61b2aa10c56707ad507e9a98552a81f05f4a07541d904a161aa0dc1350ca61152a0cc17d27e9505e0bd94158dba0caaa09c7190f2d504636f832aa81f4fcca06d3650289502e3fa8764a813029c1eb54079042161a413c799104d5016374879ca8074fe424554018e4a1e5a9ffc1230c6a4ff61ee8448a7f74fd49fcc7f510494fde2b682128e5f4c0439753db8c6a11229e6d3f5277719c49d8c82b0fdd4e5e9f9930301851d763ae873ca71f029406140578df61fb202ac05500ae05ca9bfc6f70e754dd60ad8800a6df007c03a536d814e030a8d1d1a3099646a29b3c6d108d64fd29aac40d22214d4641085848f171e2c3fc533381be168c12652fd802a008407552e98cde1314338471786361c5a42dc041013d21661a5939090af064c9dd4855863a4db2429c4772665201e19f88068447065c11148518b9e4f6a274c19109d1213e18f9396908f05f49b3481580662052243c6d7090d21162629350908311e49e6483f806a4e3a2c6c3170b1920f618f93b0906f0c449bf4359867e0d62417c33f26dd208e29793748fef11e49aa461b82c6186a3f5c03d013d1f1e26191b2865b0c441964211862e08420ebc19303ad076e0c981da83b3064c0ec43a586860e921d0c18525f90d961a0836486d70d041b5427f862a09fa0d2c1910349068e0c881a2834306440d04213862e084a162c343074109ee18a827a84f30c5413c423d86260b1210ac317042906560ca823c8f370c44974432986220ca2193c311064d0c96188832486ab0cfc1aa4351867e0d421f8c34507e10d9e1a0836686d30d041b443ed868a0fb21fac34507e90fbe1a283ee888f11e4223444b88f2112a1ebc47d07ad1cd63cd87348f331e6c3cc478b8f361e2a3bfc79b0efd1d9e3cd87668e4f1e6c393471b8f361c6a0adc7f702b51cc63fb87308f1b1fdc3e347198fee1c62392c7f70e49004e3c680128edf1e343b747498f1a1d22388c78d0e211c1e3c687068def1fac37b470f8fd61c3a410c82310411f1641187c48ec7208c3b147d5906e1f523bac8370ee91f6e41b87da9057211c42247e3908e1f8a3e9c8470fa51e0e42387828ee7211c3b947fd90a21ff237dc8510df51f8642887e08faf21443eb47bf90a21efa3c0c8510f011dde42887769037206c41547e990361fa2320c82f0c811f9e41787e68f6f20bc3db476d905e1db2386c82f0e191dae41f876a8e7f20f439f46e9907a1ba23e5c83d0f951abe42b86ae901f216c357480390a61aba400c8590d5d1ffe42a86ae8ffb213c357464190821902298c80f0a61126e3ff849a8ff71ff424d473f8ff6126a39ec80309351cee400849a82b71cf40ad47398e76056a39ac73f02b51cae39c815a8df71cd40ad40138df6004a37bc6f700251bc637880128ddb1bb400946e98dd2004a244c17d08ee12243f788470e564f72165c31305950b0e18982c2858f0c4c16342c986260b22224c4790891107623d841c883f11ec20f442188f610821ecc47d07b10e7e1a1839e87470d0c1d1439d86860e721f9c34507e54fd623b8486890711dc241448588ee12129f0c18927c14f2e18d93ca81db11fc07653a786324e9a9dfc199277d4eae18d93aaa7730d349dc53f3830e4df29a3c6df268d4e162979384880f168c203534186264d0285fc341217d088618f8220844f0c7c11341eb833207aa0f7c19903dd07b60cc81ec889f11fc22743ab86960eaa2e3c19b0b8d0a3e18e828e85270c741494295863a0a521ffc34d07fd0b9618d82e485bf0c6c16f42dd86360b720ddc197037506de0cb81b6837b065c0de41f1833207c2123c19b048d092e0cd824a88030d3420041b5832e06d2217c481085d10b6240842c88571204215428d863a0a32148c31d0521093e0cd824e8493066c124424d833609320f9c19903e50dc61a48370880b0d3420244278902109a214c48108510cd618c8334866f0c6419b433386320cca22bc47f08ad114e23f845288a311fc228445588fe11529f3c34927cd4ece1a693b2a73b06649ce533589024cd299dc19b26754d0e18e9342a7e3134c2df53ef82264fb63f88721906e1c82111c1b5037613dc11147378e6e056a9f5c4d30a3e12a42df53e9808a038a3eec7f70fb91dee41b877a905b1e94416462d80b218b29f3c06309fa0dc29f2c0b1015e00b21abc33f06ad4f8e255802303714f8623b86df090d4f7e8b5840d22ad100e1a68402a7bb04840a153db8dae11ec9e683dd0fc21f8c42888470fda1f64243814d083d4f6636b93d788d2383c9eac17d27a71fe40a187338f361cca9e8c18927814f3e560822f19054f36095863f07ba11229e5c64905bd4ea69d490e8891711dc245503f8fe220d641b88349c1f11dc0be8469090d382e7018e0b07ba383a815d03f209604f481553c989e6147a9e3c059007e01d29e2c6b30d761a4a201c5a308054f0e24085e706da10b2201c0df08054f0623b86df090e4d2c19553bf8696150c25c42e186360b829dec05900e94eee293807709360764401875d8f1a1d729dcc0d508094ede00e802300e94ed60108074a3d747ac20491d4a76711fc24083fe89f713ec27b86caa763077416f53af845a36129d6c34d01aa100a9d5c64905c14ea6877840921e54e9e3718336a74b0d3420153a389ca0144285806f2743)) (q (ReplayFast.packedGroup 6 0x2bba6ecd31b0ff50cce0be82fd06660a5c56b82ad154a2c346d7c0f5022503f60be93670fde4d8c3f887210da211ac24480a101fa38546f88d5905fa0ccc14b8cef055a2f7c6f28dca81fb02840be846b26ce1fbc9b1882b0da2122411680fd1bb234c46c281dd1c0a16d433a81490a8e02341004a0b834e088410f86c1141503f6235817d26ce1fbc9b187f10e4203f46d78c851bd20a5c1568b8d1bca345a6f4c17d26ce1fbc9b187f10faa11ac9ad86b11a8216d40a184130236048c6a783db1bbe4bba6d7c22d05fa0ccca2b829719320ab45cf8de51ad115de3538577277503f60be93670fde4d8c3f887210da211ac2448cb501fa0a5c1568bbb1b5e379607a8149017a043a07ec6d108d6122465a817d26ce1fbc9b18de501fa4d6a6f2c153016e051207ec6d108d612241168d750d661ad45078daf0d6205f49b387ef10564d8c3f887d501fa37a433a85b51bc94d5e1ec83d709ca51941d14de98c6a37a432b8de50286104c08d83db08a6377e1d7845681fb11ac0be93670fde20ac2d587f326024d8c3f686d109124eec97485770a9203f2507c1a7044a282e0b5829281fb282c507817d286e1efc23b83150ffa175c24d873d0f6e03f44cac0bd029103f618a8a0b141e05f405f808f0122004c07e88530246377c1d183d6814302846258abd132a49062338c5a9bf708dc11c8c31034e0a3a518c12903b128b609282c6932b265460949cf987a266617e9456932b061c36893f50fde20ac4ca82fd187a18dc33785b518b5265691e83c529410286368817d08d64d9c24487ed0fde1fcc3df936310564c0441094370142273c516899515de26646ac9357011e02442d592411a7128b65168b2716320bf419c4a2d8fde4d8ca1b87f326024d5c0478091145a4dfc19c4a2d8fe6208498087ef10561fb43df8e15146228b42d592411bf54dfe3f9882126021fbc41587ed0f7e0bf46f88a0f141616ac6ef9241814e159c1eb83d9018616142c3852509ca01442a5937e8b5716ac318938a939f32144e78ad6a4730d5404a87110f4d273e0be846b26ce1fbc9b194370da21fcc98087ed26d212249ab808f01220234a18923d07860ebc1de9241040648e491b81d10686149426389cf1be2153ca2c88111b464c94052946d0589273e3f993010fda1efca30949528b2273ca028d8ca92b282c6ef9405814e159c1ec80c300a250141aa543188d6195437386d109120bf465a50bb8f4e0d52050c17d08d64d9c3f79363286e1b443f9930110421fb43df87f9091211dca4a80a11a62265457789991ab24d6c9ab808f01220ab45c68d17062a03d4a5340a182fa11ac9b39431247a0ce41e28b271c2a37645188a2d2176023c048871701423612a18d431164e0bf458c54318da205f423593670fde4d8c3f9930110421fb43df93690ff24d5c0478091011a525c70a8dd9146228b40508d85014a15a49c180c30b1a16142938db783b6013c37b875a814338540be93670fe6208436881dd0142158c2c28547040102860ee8a2d146205f49b387f310424c043f687bf0ff21b4423b9431044202840d380c31bf636dc2b383d9062a16142c394a50a9603d49d1549782fa11dc9ad82fd055a37c45078a0b177636bc07a8315294a377aa4ad49501ce443aa4ac6d108d61224a4b8d230caa1b9c35c86b70d6a0cc4a4a549788d6525ca5183c5247952560be93670fe6208498087ef26c61fb43df93690ff211ac3688aef1ab24d5ca4a8d03295205f49b387f326021fbc9b1846b15de4d5c048808f1ab226644ca88210fda1efc36880a10186526c69c54a995de02440478999132a05f423b82250d3a069c1698d1702e60c5407794a79a725296053856707ae0f6406187350b0a14940288123023a0e8c378c7b70de1528e2359497247a52861e18204a93f142ca4ed31b0f3d525e32a86e702fa4d9c3f9882126021fbc9b186d108d6122419882fd292e2c62a4dc56707b216142c384e500a2152c28588050286526608e86e8a92f525c0e780670186054c0a154979be214042c385671bbd52560528569018616342c3949380ce067ca48c5010399523e9d893f4a91b1c843c9832ca917134c2e1547982fa51e47075489893e12bc2e154878fb61fc2a42c7e30fdd520e3988796a903029c0605457a8b2077419c815d02c2515aa3fc16106711f5e3eb87ed0915515609082f328a951f6144824aa8f7122ca3cd3ed023151de26d85c2a8eb1acc35d8698a8e71c4440c54718bc61b2aa37c56d07ad16762ce86caa8db15b4108546ba6361d0aa34c79728cf1fd424554658f761ceaa31c039012d51862b487ed0fe64da441093830b0a07442a38202a8bf0774a188167273d517617c86d30655516e36893f4a8b3077435886b505c6059ca184717845a1c5aa2bd4310d7a0b8aa2ac6370591514e3ff87db0841514698d870aa807500c2c2544f8a8e0f42a26c48b27da045a9ddc6db27764fcaa25d31b10255126033819f0391511e10f82250ade07c2a11c48128455116981848aa8874da4389544183c21512a1fc3292802045aa1ed2ff052550ee05683d8a873194c22b5437823a050a9e0c22f278150262b39408a86b0caca0980c0a8671934096824505c950c60ee869ca85f209c2c2542d8e5a50ae3908112a8531f84394484da6c61cda399c7331099509e0a2872f0181) (q (ReplayFast.packedGroup 6 0x1d043a38745264a1c3c3d286ef0746025c2a9846520320ef41aa8fba8ff70f7c264875f806646ca385c4f309be0f7c75084c91cf600ccaa38f39236601dc3a087470e8a4c7c38786ef03b202542a785530ad202f4367875f0b19137e29385251e72551c7f743df89be3ad41ef8e8d00720e1c77644df87be3ad473180311d190f7e1ef8eb52aee1c2a1efc70b1d5a3b9c77184f31e2215ec25e831d063e01640de84df095254e47798eb5001200040038ea90a122014405931b0f521e941b58351082e4eb477e83df08121fec784852507723bda771cf15078e3ad478a8e8d0072558a75acee31d6a1c2e1e08eec8de71c2c379806caaab13942844ee3aae213cc18f83191e223a3478a84bd2aaa3b8c29382011dce15ec6808d2f0a9e08a4abd8816aaab13cc78895552af955fe04b9473265155f62798f111d5a54e477995471dee149425e84e50a12512c2a7557b8e1e5522abcce6700a23e82ab8ceb52ac70efc77653278eb61c3ca8f4eb5aac63ad275cc22d045e2e5275ac34f09e63ab4a9c95691e223bcc7738e6309ca014441787a70f3e1c1c98d806d0a1255c42bd83c71e2913ce2798ea909e63ab418e831f264e070475a8eb8aabb165c9d244f3863a3ab418f84f32ab955de01d80351cc53ad612995531d6955d603b80792ae73cbcaa38fa6aae33b9c05e8e8caadf00d41ab937100d955b610281fd0a7207caab5d517236554d698f81da9eff554c7bf41eb86360c7418f81ed2a6a07aaab4d5690986130477655699f76133c788472b8ef61caaab3c0f729924cb69968112aacb08bc1168d7aaac70e3c781556180a201baaafc4af0b7d557697e81bc836b06fc0da555b8d1a1712aacc25b1ed9555e3a1931b2a1d55562bd8ee6aaa70c6c18e831f2aa3092412384a92a9f00840de554d86360c747e295211ed9552e04181f2aa9301dc04a554786360c7caa2c543011207caaa1c7dd10015506a33877c8df31be48d9553f863a0c6415a553d88fa02b40ad553b8f561bb2a9cc31d063e54de27e8063037954d6253801f037954ce03c94c1012d54ae03c952aaa6313941b2552f80fa14bc1d1552d8efa1c94089552b8e8e1c3c04b552986360c7406f85a3049d50960469424aa4f1bbc2a955258dde1532a89c31b063e544aa91c4bd261d54862cc8248aa3f01dc04b551d8a4e4e4a756c0e71d59546e3868744aa330c6415b55178e8e54563d28354aa27020c0f545078e864c6c3a286ef098615ec2a784930a0d5446272805106d5543e2729398aa1b1a34183550b8b2e4ee20dac31d063e01640da54a38ad2528aa84c2f7106d541e18986370ff954163bb878ea86b1b740c2822f28694ce601d933906a1540e0cc8197044154061fd842e8b3b16842ce54ff8ba208e414e827aa9fb18dc338423d805a4f9411e54fb8d3a08940f081ab097151be056946ea9f3117431a86d102fa4d9c17d92eea92f061c0539497091553de027803500de4dc41a954f581ee1b5ca79c1832997532c08954f1826a194c229537f8da24dfaa09d413065953be09094ed8c6e0b1aa75c301273d53a6368845d27e952060c39480a9cf176407f827ea9b30acca6c54e585e63482a71c46b0289538607b85cf083d537e3bd8784a9bb11ac66d54dba76219d2a6cc6e526b51dfe3bf87f8a9af159c2c254d588ca118c720540d82fa048c22f940d27e9534e15180dca9a33454a67c2a301ea174413f54cd821210baa65d3ed0915490631a9240a993173c2fd54c781ea03dc68740dd81ea530a06cc0dd01b205caa62c0f729871b5ca26c1832899530623283a2a71718d4230938aa97f060417b86d3054a0ca2a3ed1ad28f920b62658355105a16da2d5c0ff0b5552f616487830f21527ea4f8354a8230624a0854bb8b32170aa5cc18527061b749b4878f065952de0918463028552d6053817926ce52ce98180c0a88b061c05cd4450185015e23b80f700ae122a05bc121062605e405c813f016e02f43958721021d02e639687290e421bec05c810ea937526c0978246a963135c2df54af809e0692a56c21f02d60a52a4dd33b29360922a55c54103e152a60a18151021d529e0bb8142a94b18d433854a3845a1612a50c22d184950b6a1681489247248c0a1549b8b42114aa4bc3d7292b1f143f9534184724d02a32c239058d5186233818326fd515e1169460a863034c1235405821210b29e6c22d1a054dfe9fa92efa76219ba6c6c0a7014a3632920c6d12799384e11281a903620ae2702d3e50449247e1a6834b08a116ae2ec827c8143028463380a1167e02842d5891f1c2537ee1d4813308a9247e32a85c1123d273e2da9180923f05e471f846d139e247a6f4c7350f911cbe061872f02853796156935b0d661ad45074a318e6605124e7c9cf1c7e16d492182fd1aa9273e1168d9f13323552491c7310f11247e71f8ded0b6a048431b81430e664e2a2d5c0a11c9d15de390872a866711ac244423d83be1a7207ec1230891028605080fd189631ac55e822d184a304c4e78abd18d6490431b831317f6061c1168923123e1b4423b93f50aee4eec3f687ef0ffa152c2a48781105616ac19982ad186208e42eb823d09364c2451882c6866717246128923123e4d6c6fd86b5058e08f4507812903b230c498485d7093503f6368817d08d64d9c24487f10e4203f45938b190666) (ReplayFast.packedGroup 6 0x4f1a73cc40f202d386e70d90169c7310dc71c4e1b88fe103c71c8e3f08be316a279c43909e53156391854726a113ce279803900623ee41c38e7889e7407c76c808d09e60f441c1900c89e713cc1df8fb889e7315420090010b1613cc25f8fed00f20d0c23f840d06ae1e743d387110e7e14bc70d8f371a7611fc2af81f7012e38ec17d8f9c9c371004800834309023abc1cc8e1a89e7120427384e51e4e4f9c7ec44399db213cc21c8fb9098200e41aa87a70e9246cc7864eaf87ce1ba47578fd900a240341c78e789d5f12049f38f2706f6013c73c4c55831e3c3221cc43900f202341e88c551f123ddc2048fb5071e3abc735803100f2025c20487090e1e4c943a3830f091e46cc7784f77a7663ebc26080391d5e3dda7c4c079276610dc2318faf098200e47bbc0970e2242ea62ac08d07a210e403c93b318aa10dc7d784c100720d5c3d38711012e04f42328f990d1a55f275ec5390ac1315623f8c55011a3af41e84f5d8db6500a21cd3b31fc63fb47d584c1007210241ab879d0f963d747fb84d708723aa47bb85990b8a1a347c8813d1f2d10e67f693b31fc610247fb803909820d5c3ce8345090210e47c48e311c3e293c1f283e701523fa41bb8fcf09ca0d8c39f86e90ad601dc298c3d70f1a14c27c4cfed09ae117c7c88efb0b8a17042cc8f7704a63e2430c8fe89f23157c6044f5d811a513a279ced9077e0e0c1c383731fd2403480a8e751faa12f401884e509e620240ce8f5c89e71edc38684f29d7b11fc7578e351a7611ac2af8e3a9d5f11fc234846d1a96157c7264c0d886e11fc7578d3b181a11a46a54eaf886e3abc76e84bd0a4a0c3c99288112b1d3abe7c8813d1d7a3aac2618eae9f2311fc62a8c5f08ce157c6314eaf806e07dc7c88eaeab1f4c3c75944f38dde13caac6c0d304993dfe2cc8f7eab17060c36b93f52b1340fc2ff558781ee060c3689585a7de4fd21acc7b306b1560e3ce8350a6634cc41d155818cc638eaabec47f18ba38ec22f8e40aaf7131c403557988fe02260448543075555de06995758b320932ab9c68f08e5106e32a847287ab106c20c83d507a64dd2055c01f013d02a605480ab0dd155c641a85feaa6708bca994ed981ce3b62ab4c2cd0609558e06980e8aa9b0ce415b55478b321712a36c0ad28d954f601c9514aa734fe49fa55338dba159c0c29529a80e0cb2a8bc6db27e64fe69fc8586a80f501c3ca4401890211fc20053b38b2e4eca200c0d50801544e1a68406aa1b12042f78432a673130499c54cd8da219d29a9cc5d08ba31529a7c653026a0b8a98ac197038d46b623b84670b5a121c818d03f0bf54086a4e8508a0330a048d6824a9fe7014c0d14fef8f060b1a7e5d03b04b640da7d8c28104490fc61f8800d06d53e4629780770f7b0e8c38587bc9f1f191c2274f8180f202527bfc2cd04993dd603c8f6286d3139402883689ec714941624f5f850206ea7a8c6490d293d3627394ae9e73139428546ed8e9a1bb2799c28104953c562f594cc9e2301e4292931505893c2601b803320613bf60f1813105b93bde3b6874e9de71d343a14ee386360c64a864edf89a6165c30a85c29d9707d4a894ea9819a3aa275ac4cf007646ca756c4cf26713aa62c883f29d4754f44004ea189ae171274ac6b904ae3db2749c7470f4a3a46267803b06a93a3630c85c09cff1e6441d480ba732202c3d283509cf7039c7544e638a4e154a730c31b06320c223efc04126091bf637e87a68d731ae418d831d28623aa235cc2370d72133c266954c8d731ae43ef95291d96396c76f840d2671396e18d831d2a41211601282468fbf0c6c18e94308d730c6c18e94311d7d137e3e7854e87bf149c42240c99d5a554c064430f80f210dc1d140c981920f7c26f84c3061e1ae4ab58f6c8e171d248d946b9861e032479f83df09be130c1df83ad23663e047ba87450af614949a7430f81920f7c01d80371eda0f0474941b5a6a6153a064c0c9078206d41ef84df09863ab4a9c830f23661ae43a28f4d0dde548c29385251e66551c7e546b989be139418781b507be130c8d987410e8e1d143a193250e1e1bbc98d819d061e03240da83df09be130c74883ad077a3d447af84f3a6521494a99430f861e3a8c06481b507be137c2618f6323661d1c38783ad1fe601e404a80bd070e39fa187c3bf019313cc0da83df09be130c0c78ead2a720c3c35c806723661d043a387430f521c143d2931b0e16396c7d08e972af20d0427295612aea0dac036850b02fe03dc37480b50192033439a87df29c11ae60da83df09be130c8d981b507be137c26187470f4a0d54733838f1f6113ce0da83df09be130c2798f4723661d1437783c71cc513ce0da83df09be130c8d983df09be130ca8b41b587be00cc01b803b1d5a094c12d8e61036a0f0473341b589e63ab435c831d0d8a0c7c02c81b5037a3e147c8849d09520e2c31585c29cc339840da8e949cc70f7c26f84c31f7e4c3c29385252ae5137e2798ead09be06d47c783df04a63dfa26fc4f31cf6137c7318e8d1f761c2c3d387490ebe0f7a746c3c109bd398e1ef84f32ad213241e6902089bf13cc26f90211cc613cc1df95689cc713cc26f902107be39ec01991b309e61d1c3d2870b077e3eea3fdc07905891c2e1ef803306a9137e2798ea107be39ec01984c909be1c2c7f780790ff6)))) (q (q (ReplayFast.packedGroup 6 0xcfc01c818f1e36100477f8409270e1d543ce87a70f420af43e587110dde55dc04b85531dd6119475443df88d638d21b5d49d2731063e19f840f07be1d2c9c340cb8b663912049c0312745012e78b800d800e3b640258093001a3b74065818f0802401a065c48109ce1394065418f88fe063c26183eb06d6148499b83aa87d700dc261874123650dae1a2931f0e7e4e4c2c8858b057a3e0cabb9028801b00341b58eb287cb013c40a436b8126001c0068ed906d610047ab436b831e130c01b8481068a0f947a793e71e3a139c8d987410e8e0eb4a8a836a87cb0d1429384e5075a0ebc7a58f61100e0d5420486630f3a1d547b5873f057a55dc2c88f4086d7149c98f873f2a3a16442c582bd1ee255dc7e440c784d21dd43c24093800e55e40068f2c809711fc00385370756009400b800d01c63aca006c0070762001cabc808d04023b6400487450dde1d1c387803709860ebc0068f3d2a9202f4741838f2029003623f857b261e15446a98d4d0a4e117479b40079db2003400384c3006e0f0c06380090e8e1e9402583bd06aa3f0a025ced9098600243a1931b0af6024c0258508818f003400383c31db2130c7aa8f670012024e292836a801300dc3e34007801a024c06383c31db200e420083eb000e0ef47d74007877a12f401c80090006001c2408fab1e9616dc292857b261e2044992873f07460f941f08e3287d70ef47e143e79bae08b46b640c7801a031c1e18f1686d3130405e9238818f024c0068ed906d2100477f80c70af63ba2063c547011a120423f8f1b018e081469f8d4707ba35321b4c00d01263bec76c84bd08020da41de852500f20d0c76c84bd09020d547d785b71e96162c2bd930f10224c9439f83a314aa0f7453243698a4a11fc1b487a087ab05e4397436b88fe1d141b4c6ef0836154a09dc03f276a03a207dc4e7009e068a065cfdf27ce3ca2063c47f2ae502ee29c81f08153062436f832d26964f82049c00d1d920ef476180391db213041aa87a10dde0f0c76e85252b1d003e37483eb0e7d003676c8439001a3b24770800f181a3b52007c48108fe3b341a684071d6e096c755400d887213cc006800f01260e0c20086b70d86188c23f90171ffa102c71c409389e610e4006800f0802543480b86bf0d6e11fc7fe840b086e0efc34995812029003e00786b70d8600461c18622801f12042198fe8801b13cc21c8ed918aa1004008833f098200e4006800f1fc63fec204858b06ae1e74025873f031e3bea025c48109ce139479093e71f9d003e01c8ed909820cfc200848108ea01e40548e5f2012012c207883f001e1e743d3879f0f524c2c99287070e224c6c1d182c5017610f40498fd127ce3c8c273804f1e9a068ca7b850b0a1217442b480f50be639d2049c4e500a20f4c049836a815300e4204830f0f660d5a025c40101510036279843918aa004476c8401092600347f1900900f214a4295804b01530e3c738404b8802012c05e8f568127142c03785f10be6550ca70404b881e003c01c84c106ae1e9c38880bb0f3e4c6c72f8475012604e49cc956f0be217cc0269374801f130402583d4801b1254279843918aa004401c8ed9098211d420483570f3a1e9c3d487cb0e2203ec72e8ffb0a6239bc05483f3001e003406380cb06d215ac05d813b07ab02d4ab7413b9bd20f5a05dc039027602ec049436986d217d2054ce5d0072130420483570f3e4c6c3ce930b0f52124c24084750c7a10ec05483691f9e4f9c790804f1e9a068ca7b850b2ade14242e8856901ea17cc05a80bb26e902a631e8039098210241ab879d0f961ea43d38497067e0fc41f383d5015201dc27043f187e217d61bb8fce87ab12041f383d500263f3c02793e71e41138604684e08a630e3c62a44e18ad60f442a3853087e3125424983f087ab0f9c1b186e881f713cc21c8c55002200e476c84c108120d5c3ce87cb092a124c03c843707da0fcc00680fb07aa0e3c74343d58f3e4c6c3d38707007213049cc850909c201bc36a82a92acd03ee24a843909e63154008840900723b6426083570f3a1f2c21b83f301960fb407d800d264a01e41cf879f2636124c1c7939909820d5c3d187e90f4e1c1c2f985f507aa16bc23743d588ea11fca7a8a9f014e061c245806f0fda395c37d4171814e5112008c4011db23eac7e48faf097e162c2058171071e16dc00883d51de1004621b8343061e1ee43dd86f50e7600441f945b78902139c2728f1f27ce3e921eace591db217c42f980370816162c25f8e6b07aa1c2c3e843d58a5211d429588010fba1fd421b807908fe0fb41f9800d01f6032c21084e109160f5471444e1827602ec379809282e33f242008faf0816162c76c84bf1cb211d473c8f7101a63bc40c784e109261484292852f1f863cc40b8931d105105c636381710b6e199c1308f951f0e0b340fb82471f6207b2270c40b086e162c25f8343061e1ee43dd881b0dea1cec2db83ed07e6138427184e50cb2197c07d94529cf3096c7784c5598aa3ed273ac43f087a4dd270dd3e70729315636184390d6e188c2798ed9098200e473c83570f3a1e9c3cf930b0e0e4c6c80b8e1b0bea17cc7c68eaf09ce3c1c73a804f1e9a068c73a80391db21304046850900de55bc07a817f022602f41e8856918a93c1e01f8f0704b6558c7bd4eaf89023c949f38395037e) (ReplayFast.packedGroup 6 0x47648568c77038e3e7410385729f3b33e410c91991d5654f43ad4f978cca473428d86b5066a3e0a332c66509a63e5607390f49f231c3c7c04f8d856617027c3c70d0e9d3d061c791f28ccb1af435a86951f0e3d047c686651ab53e3635e86b50d2a3e1c7a082970afa3e441598339055a05d43328d5d1aae34647cb848a8ccb19947c64f918d7a1ad434a8f871f2219947ca4f998ba217fa7cbc7f10ba255c27cac6bd0d6a1a547948d329f233d047c6c51b24013d0664386690cca47f490083c5072242c47a0905c9f0f1af435a8695239a3e1c8e84f7b806a3dea7c3c51b1f0e321a7c4d4791a7d3e1e33191cb078a429c1c88f4120a53e0e560822f18ed3dee0368f77a6e220ba7b8d03f09151986041866109a647fa330c0830cc2146c8ff481f8b0217fc41a881e8cc31af435a86950106473c90186611e593d8617b8c868cc3473c2b18c8719022b04330866727e63cf63f988210b01020e0418f3d0af61ad419a85011a5e3d847b591b51906073c03382f70e231c446ad4f6b854a2e2a7b3c2291a013d862bd86b5066a34bc28086bd0d821a543128d5b1ab23d54191866523813d562d782a724f53cf635a8083066a14048e791bf064631dc0e78f31871e47d2794c22f15e13c8e10c85729e43128424f849d0d7a3c8c140824b004204b40de821905c5026604c8d208dfb16d42d98d5c846b035c125409985de3042041cf3d052e14047aa8083013215ec11a81c900ce1bf41de84dd1e5a1c462dd8f308dfb12ec35e86b50d32356c3328669215647f48c784db09ce475c01c841ba0420d5211ac297083611641de84dd1e5a19542dd84710aa235646088d531a9a206436b82f502fa121c091876f0fe2211c11a8721017a04645c5441b8942127c35e86b50d323c846ad8f230cd20a042e390f28133020c28084bb215e02641d783bd23d2476c03c80391eae46440e484e706f6479402983550f3a1e9c3cf930b0e224c6c62a8f29012902660418f55215e140435e86b50d3247ec04c919103920d6c857849f097612748ed80390ae60dec10391e500a61bf462a4099827a06fc82d80bd0062026438887a71d66476c26d92030cce2bc2041cf55093e1af435a83c507820ecc34c841b0af63c846ad82bd0cd2475c8f385252a46204440b931f26161e949c28eb3232e415c04181bf03de463c1038c5506f6014c8f0441b8d7a1ad41e2869907660f0428084dd23b647a47ab91910392106c4028f6106f647927b0d50f1ebf17bc2e0441b893e4c7c985841b2336020c0f7820718aa0dec02991e49eaf127c24e81bf20b63acc3ce931f0ae6081c10c882323353d5628086bd0d6a3d548e7857b214e3d5c8c581c91ebe470c26d83bd0d2a47448e586631ab53d7e01c84e7093e12ec24e857306f6081c8e2805303461bf637e83549eaf06fc82980bd15d93d5625d83c10766473c2bd91c3238e1494a91881710261e9498d8eb320a606fc8c584e70a113c9624f849d1e493d3e292957a9e7b3cf4641857b215e3d0482d813b21ed3d2e9e78c769e6334fc6ac8c111aa61b5c7984f41817a2b0279ec6bd0d6a0f1434c8eaf23f6321c5f28f3788d6320221dc28108763d7a798d47917153cb66ad82fb18213ca611685089e4f19946ad4f25843206e400f81ee9e471af416f82e10432021c0f74f21982253946ad436980720da278fc4c1293d08f6a81823c9e3b4e54a7d4f1b830651ea02bc18300ad384e0588e1290ab12d442a4e878bc63a1a35fc45b0d7d3c5e01c83549e1b1b348d6419d897a0672784c45d24813c1e030947c9dff05f4a714efb8da251824e7c46d139d0cce17883329cb313b472c482982fa20a23dcc1870f711b0e22f86c29de300dc8d94eeb898e4ca2774c45f29a93b9611794b89dc3061c9e04edd88c64ffa243c477090d395e0828e569db300cc3e34ed580763c22766c5e32a013b2617994ee9d8705eca2e4eb782fa4d9a411c19310451e6e36f879a9d6713044174eaf8af6320a755c0771d53149c0ec4e8b89960d5a743c4b7096a041c016836f08593a0e2f5940489df13b427786ca9cf311ac9dd4e758ba209f2738c1dd269d39be041807f0d3939ae9fa949507b1397e9729555259d397629d83aa9cb314cc26884b89caf06b41494e39a256095c8784de9881e45f262ac4e703453036894825b22c92996896825b23092366953825b24d9235e2ce824c90b70604089483f832e0d2427e935e9053117c9fa481b91ae236425c480782f606140c08a8c8faf11a48ba47d187ba118c8b647cb847209a23dcc22d014a52cc9f94755814e159c1ec472f810607c2385c6b50d7a1a4a37ac6e10c451bce2b395168d87048c32f46bf9082521424246b782fa050a32fc17d028919661178aea8beb1b5ca6445f38ff21e649a345f18dae060c3eb94e08b6f020c0fa885a8b1700fc074456b906a17ea298c5991e6514a62cc85be89e74d4c62b44e18dae503224bc1dd29d5125601984c3033a11fe40687490f8d11d61e08394800f039c003443b8042092a21cd5250f41106e0c982091045101e26b955a88031c1c3d843f385020922003ceab000e3a2c76c83f307823b0a1f9c4c307e300ecab543eb84960b920c7c2a50097044c006d4010651001e00383b1001a3aac025800d000e3b64abc8ee5075e3c340c783ad1de1063e2938077097a)) (q (ReplayFast.packedGroup 6 0x320482e8c8705fe1a4c63a84592175088e85782231e960b9c85690bf990a2f9417385c105fe31d463d812127b23202856cac117ca05e404685bb215a321a857cc8317ca088c173808d1e961af435a8ac102f242bc64382ff0d2631d422c8c8121770484a0750af811a42b6640905d88d63adc9b28148a04315ec2fc40118a2e0042111c6091e96088c15780412042169c7a586b5067205745f286bd0d6a32041e283b30d32115464394f918fd408635a86bd0d2a2f946438c8505f616bc8a842238d6a0ce40b0815d0942127435e8223002a005c00c81bb04960b84a234609a042320a111c6c90d6a0ce40b08609013e087c00f8222a0b71b44199505980020d5264ec29b19393e5e36c8f96a05340a4154829d152940a6586829b154940361548ceea0034004154829d175540066e5829b17bd021e1548b9480ab0cbc36486c7277a01d404380549f2f0604a1f4f9583063c227c4c4710d253e0e09a82e49eab069c15b4f418ee61de2798c6d903024032754c3291cfe17fa747ce031eae38f26f4c5b322f5370e07b80f51b85032e2d780ca810f059c043821e9bb316bc366817f0a474cb42fd44d5826a0c2a1b4c2cf049909be0c180f50dae532a08bc12327b102868ad8de92309020e2d9826e80bb020c17380a100ba045c6418b8b1aa630441b48d591faa1b5c0338f8886d32e2c28d898d132212ec35a86c10bde189431585a709b616ec073837f1ab634fc87590f521ee43a477d86312a1e13942918dd8822f320c28d81ce80bb0284041829700ba019c26a8117055a0acc5c58d151ab203d408a85d10e3a1c943bb883904fa08e469082ff1ab6099e36685af0bf5045e0df81c300ce0a5c17384bb0d8234bc1b48d590db22bb45c5818506521e4c3908775056e09c413391f3231a045c27380f30a1249ac0d2426780ce0e2c08b84dd01de169c14a823704cd0da60338297056234545c580f50302045c39087930f36354a02ec0a101060da402e851b19050176197832119060ab415981c9171634546ac819f299e01743be41298dae01860c1848a80bb345407a83150942127436486c715da05fc0948d01037a029400a801f00c201740b9811b013e056c74780bd1cc904a668a83150d7a081c10e8219046634dc800876908fa029c98f815b02360b946908239025246c475491928157005405540118d6a1b0400884dc86d3135428d8083014213540e48369093e127415b81a70ae50da61738d2f052e2e2c1b485a70b76356ca5f87930eea09ba26ac0a119050da61ad84dc814302841b48f310a3613522d4c6410552407a26ac6b526b6057c1b484d509a6140425d85630d822d9428b8c850afa1b548df838d06f210b42d44f3181423e5c1b44f2585520a9c5bf4f01854a31da1b4cf3106d115f65b282a919090da61b4857b1f290da60e7905b0afa2b02050c0831e8202841b485170a36321436a84d509a6140414b84bb0ac62d9415c838d06f23a0c2d4c92b125e2b0463e8c7902fe11ec2e7932f1e0247dc8ea91df0bfe01ac2d985a906c220c41ab87fd0f3a148c39f436989a6480c28b851b0cc23212050cf31093e12742b980a10566072410c83690af64664293905923e60e0c26e8f830b8102860508ef69e1f1c143ad4ef7893e12742b940a1865e0c8410380a11dee15ec82c857b158202f4856804121e93bde8ff905b2322139c0278ef70afb02f47aa90ae8143158c79290290af641648cc8527032615ec8f9857b1e1e3c4c2be829705ce12ec1bb838323c613748ec8f830682169c30c90870142321c8fc86010cb620c441787fd0f4a172c2e6873a9eab43dc020c0411ea940a607390f68f5f1d443d790be9def068c77b8230a0432b041168c709e833d040414f838caa47fc8ec80352af53d5e0c48fce9e833e0c7ab81c31e633cc42bd8f409eaf3e0c28d8665040e3e0c0e482191eae15ec82c91990a4e12ec1ad91d9006a0d54abd879d0caa4c7c18382bd03ad3d5e3328f8306d3072410c91ff20b6466c1ad91db1eae47a41d98369215d407e548822d16f1405e67a822d15b940565bf822b16f14036a67950506514026698822b053e340c0d38d16a00f0a845bd408785a6021ca2350018d921b1c1258249059e035c0b94ffd96fe08bc5484ffb85fe09327fbcc77045631c27f6c19f034e53427efc6d9062215ec4c689910ac608a40c28d010652069c3cb878f1a6e34543c6847d0ba23f7c3fe4fe982263f8e0a8813e9fbf148c053857b07b213940ce880510121cfc37786310a993f660c08fcf1aa53f561548b8a9fa34f849a5879a9f9f1b7ca34879a9f934e840364fc389ce3c7a7dcc0511ef50da603b83689f6b34c47d8c22f15dd19069e68aee893714ac320849a9a470c841738aef171a345c69c80a101ea11f417f8c13016e348a7d7cd05045a2bc2050c0a11ab93eae6a185af1a813d560718f27804a027a334c17728591996332822d04562b82332ccf9045e2b6a330c5b318f5020e35a80830cc2199419a86bd0cd234bc7aa8323237a134c34a8f2723813d5635a83351a5e1af48e684d30d2a356c64185191eaa3562334c6b50cca0cd47cb86689f4b56242454f9d8212069c1494f978a363e0a334cf970d6a199419a86bd237a0c8c3348d330d2a16ec69882a916fd19a68de83230d6a0cd424f84bb093a19a48fc83bd078a) (q (ReplayFast.packedGroup 6 0x60c3b4481f8daa207a32cc1030809017604c80670022134426b86b50ac61b0426f8ffd21221b7432c90811ffa060411780671f6a0174a6994c3200e3fdc0ab80f70fda2b9c3df83d906be0e3c74150919ffa019c35a86c11a5a1b6c8488fb52103420431250918db61994a698ff7034e071c840c2971e35419e07a944c80bb0a5c02e81c6813302647a550659e12338a830c151108d417e0b28294a06b03d473a502d88aa113c09793a4a02b1b5c8044833905620ca804c1831e79401e36d848a9fb31b6c2414a6594ca43d2606cc0d21d5026600884d10392073c14b90071a5e2e2c04c8fd8a00f3b5400884d10392069c10c81cf052e3fdc7fe80f5200e08bc36e818110b61c843f8848b15d5401e07a831509be11f40cf86bd15c2029c0bf81130e3a1ddc37d8279023608dc11c82e51a353f7e2d985fa9f9307240d382b7039d3d9e2ad8d5a9e7b5504a674ed58cca2bb472fcf671a5d20267e49554819f033c085476b8ba20a8c2ff47698db63cf42454577824215362bb8112801b060417a800d0229142606d817280bb017480a8b8d034e401a04cc2e71e42026224ac6570ff909ee17a8fd080bb0aac8044041826a04b4202401180220174020876915da09ec5c5817f00ce146c24f849d0d6a1b042b98d37040e12541c78509038e18ac0d38d591a2a534c6a94509814e019c28d84bb0ac60a5c0df8ed50a9a02fc77887450e861bbc98d85088a9b1c4c98087bf0f2a0f5c1ec85252aaa2034404876f0dde08cca84854c892b146c25d837b071e0e1c24a91b30e864c6c72f4495807600dc865427b8976017400880410ed2146c57681c9033e073c14b849f093a15cc69b8219034e345413d8207092a3bc405e87410e8a1d0c98f86ef26363aac83285098a12124c2a7449580ba004402087690976146c0e781c9033e127c24e8573040e069c3b58d2f15da0a5c69b82191a2a09ec8cb902d216e3b6424a87450e86124c377931b0a9a143c32a8f2d1fbd1dae14b83210566419a13dc0a7040e158c3b591b30e821d143a1931f0eda4c6c119827b017a424482f850900ee124c0ec427b862a11f485c90db1046142428783d70926138c36c87c30f8a075c3bd86af057e09ea779c10905251da628d849f097612742b982070ed240d42bd8ed504323bcc77887410e8e4c7c3d28eab23213bce1c383f121913b5625d8ed51de21d04985837b070e0fc49098ff325493b5625d90b306f60e1c8688ed51de63fca81ac769097640d401b91b30e8e1e941c7838706aa4afa3b4c49f093a1da42b95035871e435276ad1b31de200ec8644769840e146c0e482190ed11dae019803720691da625d835b07e23b548d987410e8e4c7c3d287690af6464475590c88ed3488c8659081017a088a26fcd25045e2b8a020c01100ba137c8308ef70a360c8425d820704660d6c3b4876f0ed60fc4985880d10321d0c8d980010082464c2a784930a12068c910821924250106020915ca0cf2e2c5768d151ab208cc0bf94cf01ea1dac3be87430e4a46cc019810ea0c3004402e84df20c2146c24e81cf03920ab405581bd0976081c10c835b20ce0fc42bd91652441419e25d835b215e0fc4911505fa0ce086482f512d84722b7a85fd18f0aa51c4614d8b0489bf004428d808d00ba137c03390611a5e2bb45c581851a6e029c1c380bf09ba4c043ca82a5297e1c42830d0610af60e1c1c7851b09760fc495e506189760d6c1f8838f257d137e008851b00ba072485f8d2f15da08a46808219225a465c25d835b076641848d987470e8a1e943778e9109bd4186019803b20c14666a928744a32f12ec8c9c5270a9e463e4088819263e1d2490f91b2a25b44b45768d2f045242ba85fc51b039212ec3328219217e15ec8c79065006646cc3a387a523230d6c7489220a31f42fc2bd851b0cca081c8b2c4bb06b60ecc8b291b3006600ec83f51658e821d1c98f87a510463a4495650bf8a3619940e48219217e44b691390671db21d1c3d2835b1d22488a85fc665040e42be25d835b076642bc8d9803b00664202857c7410e8e4c7c3d288231d224aba7f9c4eb1fe5408632c8d2c9fef34241178adc86d3036c1b44fcb8ed61d0c8d947bd82f618ce17c883689ab3fdc6414223806e5524a8d91b2829b3f2c828414b89aa11520a4c139028f051c0a58148827316bc367872d0e6220d4425939b0cea1a94810401180ba088c008411982f20c5407a810f0e3a1c8c39087770df64c043f8827f017e1a8409c93f4822b04640a681148023320c5f280110b4e3d2c25d86b50ac62b0463c8179215e0cd41738c810db644b45b285bb18f6321c82e8efb29f2525c01b808f0c661ef2857cac117ca0a5c85f90aea25b321417385c105fe44b463a50bf852e2f945b28c8105ce2b0485f8c8705fe16ec63a8c85225b31ec894c12127b142fe0bc846b1d6e41743f887ef017a1c849b194a8a17705440a150af814e05e42d386bd0d6a158c3608339190205740af86db16ca198464386990b7611646428c7b27e639acab387f106be31f43ea842f215b0f6c209466185f60ccc75b8c750fe20b843ba823704d100466418ac10022321433080e7214a461c05e857b20a20e448c242239e961ad4111833526b605d47a590ad17ca0b9c0468c8120ba321c2dd90bea15b3d2c641808d17ca0b9c35e86b51582) (ReplayFast.packedGroup 6 0x4abe3608f9d082e15bc2b8820713164b3c36d899b25ca4abc0c190b3236a1fb43df87551d5d4b9645588af0971266e4cb899b09714b3e4bd897d0971262e4c3898b09714abe957939512de402445552af915e40244b84f9d855a3e72956c2a11f311c7e38f8f4aa54f060c9f78e0ea54b03dca6550ad820e10b2650c5970b8526568038e0f03062d2a300c4571a9917f630086a10bf91c7e5b28c810ae2004463d871f0a3e060c65086b5190631e456090070fe21fb43f787210f7e4d8c3aa835f254a31f407b90ad066a0b9c5f28469132a0442952c6b50d8210c4213842d0b2e03bc31390ad852e4ab2650c01119413abe43a887309713286496893127291c7e952871f01ce45e475791768e3f328478684310ade15c4008892d12621c7c2dc84b89e1b4a9c63d4ca196ca320463d80110d6a1b048568f0d0c4618ac14b82af0b8a165c650842b01de4ab60c18c831e7b1b6ca654f0d96ca3cf46428b65030631f464385cf0afa3c3279ecc85040e3cf2856d0ad08622d946408c7b030615bc2b880110d7a1ad42b1892d190631e45608931190e1b6c803949709721fbc1cb882b0e3e169c30c8597066a4d6c173815d2716115c63f50ad96ca320463d82070866321479ec183236a1fb43df87f10faa1b5c20b8c8318f22b04643875508ce16b41af90b31e7a31cc8568f14a54b31ec35a86c1254a4ab4953862b052e0abc65052a7a54e3212956c56f002215842b886b50d824a9c64286230c561a342dc82af0672057c0b0842d06924bec25c8199043d4a9e9538c80a54b15bc00885610d6a31ec9568433254a1c7a956cc8108623214953cb651582465c5f252a58d1a186419a471f8d6a1b0438f8625052e32866418ca116c949ee0598172a4db11c422a456b8fe216cc2b5526b8eee39d2920c5b30b5e336a91cc7f10fde20d441585fb0d4a4e6a32cc42d0cb2109a0f7c08503dd488e0c1919b090a054407a87ef24463002913c18301ea466a911d3630d6d15ae2e8856aa44319bc90fc7330285484ea4794fca1ab16bc86a51e98ef609f28f3c2f71fa147960c18f0d0b5a1a9477d51e38d4a19aa419c8330bf5478614b82ad0bf6174454a51c79aca08e46b851b7852e073a8dac6d7091546c63f887d5082546b69b28484a3374fbc242519788d205fc15486d72322464e05e9478a3230aa436b90612995463e0848294a0cb0bec75b846b0fe21fbc39093630222054435b4d2385f6417202ed48f2999015636b85af1ecd004602a8b8b00ba348c02a801109ae134485c8b8d0daa151c5c490650ab62e3a832c5af16963d9e2358eb705f6536a691c05516c9341e6aa82a31a25036614d826e80ab015406c8d071b8a004426b84d100ba33a485c8e4f0ba20a6c07a8b3d0ab637647284d078022015406c81831a2a03d414d94cb0da23d9a2c7d44929a5046603381c881b3046402e801109ae134406c90b900aa2bac0bf85470976163a08cc6b50022017402a84d709a2036485c81190db60ce4173935b052e348c1378add1802207e0c1848b0fde4d8ca658f1b02a202f409f41198022135c268805d01b242e402a8547097605d408c858f8ac635546898989130a34d45758c0f0937029c23e85d101ea0c5415486d50226207c6ec871d0a061ddc3df86fb0ffa39d41eb82c10246163c24d4769a7aa4fd208cc6db01b211dc02e801109ae134485c80551a0e073c0e380670ed2067c68b8aef182634e414d80a70231341e02e81750022135c26890b900aa0a5c1978d071a2e3c8607a94ca9a0f0a5c268826f15ba300424587f10fde3c6c390936300ce02f408981c902a23c8409f82ef1a0d036602a805d0022134426b86b50d8203649ad82970572188c2188ca1a2ca328206cc0550022134426b86b50d8205d406c86250c4610c414b8ca199021b6c24587f10e42044c59cc0f501ee328202ac49f093a01542b9476985520e3c02d40558022135c268805d0e3e01543b480d919051da615681a7038d036602e801109b2151c25d8c85190231e42ad80d88e3f1ad43608661855e189206cc6db17ca05740ba86bd0ac60aa424587691e361fc43f687ef0e421efc9b194f50226055c0a883d92a221ec43d487490f3a20bc06c86db190e16bc33040d982ea0b9c197813f001246da02ac6b500ba0ce41738de50022151c35e83b10786156c0a5805501b205fc674906519e1036659e8b451f2a2ce202ac0550d7a00441e1855b0d6a017419c83b102960b9c9ad82971bca0cec26c84d10a8e158c64286d501b20e541af91651902122c38f87ed02ae1efc1ec8c7881b312841bb80d8a2cb060c0bf8ad28e3f044c390871f0fe2401c67640d98d921b1c360843302123c5420280d901be087414a405580221ad402e833926b6379419d84d700aa0e3c01f8de9990a37a463d50eba6ca4fd286dc6d719dd100662b826f185501b60289511080201b238fc5af0d9a1c7c392882b1072435633686a50bf5434641594cca19752543aa50c98b5e355a85cc6b50d820acc31250b795d608b467f50b38f5e3fca857c5b32301017602e8f4a9b871b4423393f4817f4c0405f409987ba107a02ec05d0132004426884d71a5e2e2c0338dc31aa5424611b93aa9b871ad436086df2122356431282b10c4610c414b8dc32899424636f82ab1e35420623582f91fa1017602e8f4a8ed3))))) (q (q (q (ReplayFast.packedGroup 6 0x15ac576466585ea19922b5c56b022e16a472f4fed85de02da7efc067021d3f5636b930e9f9f057419c456b8b5235642d4856b1aa51c7e23692208ad71ad42b5833505ce16a45c586d705521c7c608498586ee10ba38fc6651a7d15ae2d48d591f9e0ab414b81170d7a15ac5758cff1712303c689817f014a0c5c4c280f50d461b340898d570e3a1ddc37d8e750236048411b8d1f05fe0b822b5c2970dae15ac5a58c091802060c38f456b8dae0a5c7ea8b8316f615ac7074fd5852e1b5c2d48d3f1a2a03d49534fcf822e18227dac6cd02fa34da7d7c12105de050a7cec18308ce56127ccc16505c93cf6091921f29493cb622e937e9e4314cc2b049859a7a303c4c28d128e3f03d438f4eaf832e066c1474de5a07e17f269bc2fb1a6d35261bb93349a8b05dc9fa87f10fde1c849b18d39a176044a69bc46b0b5e342e91c93f4924711b43e1cec905e60484491470181e600cc3808ed88ccb060c95384691c1e05449e945a9822e199430485a905661b0435a851d0c560e3c0e745a9822e16a4320c4a9095e15ca2d4c117203e42dc0c18d370c821b5468585a9298e1f0c80b45a9822e1ad43048665203e004436082ad26b60cd40af85a90521342e08b86411a6e42dc36a81831a72342c80b4d39822e1ad4304866500221b0408482ad05220cd42d4c5a905ce190469b866523ca3ebc7fd80d30b8616cc8a14d3799f608b45724d0b81ea1f0e151871f8ba220e2222c6cd0b5a17ea08bc1171716342c008871f022e1f0c6a98d3f1a6e004408b898f13264e5438f86b50d82147431185b9088a356a69bc1171aa6342c008871f0f862bb40c3898f13264e5435a86c10a3a17e43118297056616e47968fcf1a5d342e08b8b8b00221c7c08b87c315da354c0c38d3f131e264c9ca86b50d82342c6a380f70a3a11146ad85b92172189469782971a1f1b7ca654445822e351c36884672b0e11141528d2e9a17004438f811708621f0a5c2c469090a4fb408847c39aa6263c4c99395170a2e2c69b8aed014e158c6ac81870dae122c3f687bf07b21b043e18d471faa4a923e1cd590dae081c20b87c31a2a42cc8044b859a6e354c57680a70ac635640c386d709161fb43df83d90fe21dec4c78993272a1b045c5835f1ab2081c7f68433082e42cca678d150b6304242d88f14970345042bd913e932b0bec6024989a2f215ec8bb498581ea17440bb88388097060402548398b66148a3e1c1a702124cd42d8c5a30529110e15881c4822f045c221902080970bd40254443822e3ff408b84430f8616c2392c29b1a1116c639294c71fee0a6c2d847c3822e1f0c22147c5869a0d2421347c38e4a060c36d871f1fee17e407a829729951c9638f85f1834e0ac428e81c68b63060c79e4443822e110c7da8ff70546060c36d8f211fed110e38f81a7022e1b042218ef31f6a3c942d84443822e0a5c22185b183061b6c2d8822f254a2b9a2d8c1830db64a9469444438e3e0a5c0d3856f0ae20044360810908860a5226fc37d0391126e0cd834d0b4612e2221c18309be401c3f687bf08862b847578f5704820ba456f4443833608bc3aa897906be12e42d18f14822f1ad438f856f0ae20044360811708865364159815d066a126c4c5851d217218ac2dc830b27120e3c10c81cc89371c7ca6c815d0ade15c400886bd0ac61b6c2228b8125ca2a445a5851d2172169c2dc8597171e525ca7c83970be1111638f87c1298e1ad4159833505ce53640ae81750ade15c4008848b0fde4d8c222829b29b205d4a6544458d7a158c4b789711a162b74600851d0972525c85c83970b2e343422b94b71a21110e08b871f0f82110c5c48d351a2635146aa8d07298e2bac5c4856302fe1b544c28989181e559c08985b10e4a126c41c857b1f31110e08b871f0f82158c23b86db088635245c68d391a2e03dc0c183150bb2122c3f887ed0fb61ff420f83db15de11dc35e8563014e525c37d8397088a046c22b8d4e88871b6c08b871f0f82110c23b86bd0ac62e045bd8a91170a0c5407f85d1030e029c24594970fe21fb41cb87db0ffa1bec20f844502360f6c2f8c457170d110e36d81170e3e1f0435a818309161fc441a87c3066a4d6c0ae932905ce060c24587ef26c61af42b18d0b1a1e2b7460085f1292e0f6c1cb84571a2210dc22181428f871c7c3e082970db6060ca6394ca8f830ab46f281a70c35045e38f8117056617e635a86c1086214743154117822e1b0438f8f9d171a355468b83f78db60b0607a829b29e5045e2f780110e3e4abc3608f9d022e26545c48d351a26341c57585d101ea0c5423e86d50d7a158c053817f0eaa1f0c3e087c90f8a1dec41a882b0e6a1abc73a811b058208dc68f82e105fe303c1738d572192048c2fc8d4b0af60fdc22984590ce9265608b871f0d823e7436a8fdf17022e0c54890cb13293f7e36a818309161fc43f688350f7e3f7c967932985464c3e80494d329263e62967cfdf052e09ba7efcadd0eaa342a08bc6d50e3e1b047ce8417040e42cc08b8b891a26341c2e894cf1a7a1ddc4188fde822f105c103871f21660044957835f0daa1b0438f8f9d0d6a4b3c19a935b05ce05d40af848b085e1fbc1fb9363022e2e0c5a594b7170d045e8048d0d1802045c68852cf8daa0a5c9678b7b170617444ca90318b6640c2967c6d520122b7468691971801) (ReplayFast.packedGroup 6 0x18041c7943e8c031b5c55d8d3716890f3e08b90010c020a5c15695711cae061c36b848b0fe220d4ab98b5f175634dc2e88be10bf60c0c2d383ceaae7061c36b848b0fe220d41168b910ba217ec2d98b98aae355c472b556f860655baab8c26f293a08b461791971b8152761378c17232e358a300c1172002395ca4e8a8d02fa1b5c24587f1106a1802aa0c1830dae34dc1378b0ea93b060c15682970dae023435e91b50fe21fbc390936304de2abc69b91911fd22c3c22c82e72add400672b81171d72527415481830dae0234a3e950529264002a4eceb90306395c36b808d022e2c9ca4e8fe3156634dcaa08b28aa37073c0e380590101524e0c186d70d7a1ad440f951b232151f611782292926308a6dacdb5045e51f27f1c22b29722aec3cb804b05ea1cc47f1554183061b5c35e86b5236a1fc43f787f90e424d8c3cc94b92a1e2acc8c88fe92a371164a26c2e72013157c34c50018dae541469b94fa8b1f1b5c2c790089caf52a470a951b030650ac04681170d6a1b04a9e829705360cd49ad900105fa0c0c0af8e572a825132a9ec1170d7a1ad4a9e8303066a0ab4a718c6b06064b3c22c956f8abe1d62a9ec1832a7a39546918c6aa59f060c24292cf2335546e70a8183011a045c35a956f066a0c0ca8d556f96861b6c55e8e15052e0ab45868e5f81ea397aab5c6d72ab62d7c5dc8be1024211ac31b87331dfd556e1168b4d17260ccc5d0554381ce032c2e09142aa8308dca9e8df11caa31aca3dd47b0f8554f61168c251a46369a800d0012a4b08b46b450eb8dae0aa45468aa721d62a5aa8dcb3f157a348c5a3551585523ae27d2c6d71f49543e910950d84562ab2a7bc0df08092c9ea7b8b2705522a62a7bc2a5054e2a926dad4f71b69195e3fe86570bed54166249501845a306aa7dce17045a361a585d27d07e3133c1f84b03960a2c0c58554f7845a3582a7ac6d11cd553be2d785b3166953961818758a8570e34a155453a99a08b4a2954cda99a3082a71c22d1b3e0fdc6b454dba3c22c72a6ad26b1af5534636c86d51649225644a822b110151f61148d66960708ac5794773a8fa1b543b98aaf160e2c3c581817708da04e47d74fe982ee3fa2a66cd65265a3682727cd9f045a393aa65cb4115422c249968ab8a95b2c041158b44a93b2bdc57e8aad0dba524e0258151278150ae276942b275f14cc2b94e119c224eba7d2c5cf1f493846708822f29594ebea4e8b3ca5e32be458e822b1661384670882291b393856a4992f11c2a08a46d152f1a5e24ebaa49d4931685531e5d5822d172152a65ef8b9f045a2a9237cc6f900dd3ae6a548eb9153208ac54954b9964a488455d54ad845a3602a54cbc3154608a45ce549f97362f641168aa0a93b2bec1158b22a9274bc4593542b870a039ca15548fa6b6057c149547d96862aec5a2932d161551ee7278e5508d631aaa34cb3f168e11ac55e4d9b966e39241168d9aa8c317e415088b8a8bb08e43e14a3394660a7c4f952138abe2f823c3c46b24251b1e41087868a131b2436380d70a11514e6328e51265a3712a27c03b22ad513636082910102071a13cc0f504f150062cc824aa7474e8ca0054498dae1b64708544784b644ba754c6d91d5143ae09090eaa87f4a2c2bd9288a85b13940ce4fb9898e3ee2a15d15722f243c426483f0a81b0624a02c17d03062d4aa00ce1705f631229ffc53d03e54fbe2318e0ca7c3385c62482f31bad4f562d985af17a9215672b8854a15b1f148564c3f85d20bd417b8c3ea7a72f040bb8c46a79f03dc02553c78332080290cd39109ea0e5282ec17d20b9482e905820924314f060bd82f52442520c09f53a3a74608ac17a82f7184d4e8e17a82f718d9020636486bd0d8e1ad49d1407f810201fc0b953bd8086027a9d9c0db059e091a2d5c2390b554e8e27d81bca74305f46915399833e08529c5c1bd038d4e1e084849b05294dc60b382e4a6cf11b43688d44a6a70aac69c513fa27e1c729a8c46923354cbe41c8c1ca65b05dc36685af21914ca60778294a61f048c0ad50cb8c6a119409190ca9a1716bc36b8d0a90a7117c0918852a1d711ac8758efe978b2f149a052cf8fde05449b18140a55f03dc2e792a5855220e2935c6cd02ee2ac62d690c88ee703d493592a515622ad473a85b30ef21dcc3e552a5a4d608e4558526b82ee03d42e8883902262c4c38e823924d548e607a85d110722cba911c17d0242401c3c582c2879f1af435a8695079e1a5a8f0d2a702a24f627eac4691975397e9538b3293bb0a8c7ea48c981ea50aa300d1e10b662a722fcc8c9054627722d4c199032e066ca56456b85ea52da08bc5a91a7e2e2c2b5811700221ad43048aed1cbe5364159815d02be0cd42fc8d151aa6304423486b505660cd4173829b244517e636486bd0d8e1ad43608293052213ec69f8c111326263c35e86b50d8214742fc86251a8e100c2cc84b90b8a039c29d868f0fa21802910c17b05ea0ca28f3c1870915479623391e6a28311a413dc2a704f544fe09186fa9a73060417c846d106e1e4c3cb87210e6234e2865c1430e671ccc9cd50c981ea174429146658dbe0a9433250bb82421bea601c2f505d2300a859c5bf23554086148828f020a06e280fc6d11f39405e368846b1a893fde07b854c9f331af436082411f320a527eac183236a40fc7ea456b8b52)) (q (ReplayFast.packedGroup 6 0x1b6ca9c4c618b4653da3c5c4c726e517f63c585fc983f1b74a03941697030e340e54b45854643225a1c6db0306500a2fed40d27a517e62fc85fc967745b420691588d6f048c22f86b696331b741964b0da4920fc48d245f9a8c20aac2fc4ab78dba1612519d355222d287e0bb81409247062440fc6df09164d2ca0845838dba160a3e5c349068e0e523c5d40d030205ec5ae46718c6e0484338477383ba0c040ff4671a43e19c2380ceb70f1651522feca3311c9163e27a857289db1dd43e543e78dae3dc42fa43339cea0544163422384020b3410241a5a87e08bca7d4139a7624e6a08cc42f143d031e73f8266817f06640fe40838552173c07b8dd88097014c0d2400d822e1af435a86c1017e0034156833526b60b9c17e830302ea05740af8291046e4ccc02580832952527c36b955b16be2ee41998be08107020c0638119045a31b461d8c650b5e18dc9bf845908ba114c63041199842309c1548d0b08b211742298c1e818f528463540838106031c08c8deb1ca21f0c865845908a6366a08cc2a90dae207a063c22d055204646d08d710b5e031c764411985521b5440f40839c9e020c6f8947b1ca9020e11686db1aea0ccc6d3404b809652a45468a97154e527c2d7863708d64dfa025c1190096020c5a287791679046655e8abf15720aa4685845908ba114c55b408380961b54154808308b2114c08c8b4121962cda08cd01708be2cea041cd4516821f0c58a404b96322d1ca3487c2801b385475c804b01060034a828e03232e3842006c0831d72385402582a90db208a4611800d017a50aa041ceb90096020c11795051c2a1b5415481171c223c6c05e949281073ae40258e15023250fc9d181390106541209cc22918464d4c6ca41199d72385411794fb2a0a0bec041c7791c2101b6236814280973ae470a856329a22c9c03694b9164a2aec57e87930f1e0bd43ba883526d22cc42d98083009600347f185fd02ae019c28084c30392088c9cc406d964e3ae408c806d027201b408c8eb9164e3854a68950f04561e4c3ba883515f216cc041804b001a1c042fe41399c2a5344a6d8e1080db3ae4593811905ea2e0470a94d10ac6384458e947908d2383c95385b3255e1fc43f7815702a220d49b181410bfa00c40368e6b16350466a868ab2817f045c2b180bf05ce046417e830307ce13b409c94c7062a174414e877316be2ee45f082390c6e1b342c747738daa556ca4f41398ee604e46178dcd0ef2371209cc17f045a305c6af8d6b055204846b1846d0272050a3bcc2a9202d1dce2b1831505461744491877318da30ec36682390c6e40d43bc877b0f061ffc0aa82c68ee70a8c3b98df324d6378a3b9c0f505461dca491c0f50ba20a8c0bf86d5045a4cbc11682a3124609bc2d782a31ae2471c3e58f412069248e07a82a31aee1dce11c81211fda40d43548fef0ef113b6a5484ed2a4a372a276c17f09da08b46358df11caa08e4a3d44ed81ea0a6c6ba8c251b4e08e47648fed0f0a1ab48f443e78ac640a41f384ed15462a545468a97154e1b5418a85d1047218dc2c7cec90f0a1e0c3bd880302b239d2276c3e720521dca1f3d4a9161a2af458c8b4702ee08e44918b32823302fc17381171c2a3ae458184ed0b1e0c040bf80f505460464089871d0eee40d411c83e68b1f13b415b8eb91c2a2c0c151954305464002276ceb9160603d470a85d1054653445c0883925e104662e882a31d52140407a82a31f2e3cc4033819f1cad02fe05f81170d6a0814276951b052e397c19c81751686163c08c949f022e157ca2941198b1e045c05f820509da546c14b8e5f0d6a0ce40ba8b430d6a0ce40ba8117017e07f40e882050a8e046469b8b5f00aa484a69bc547045a2d3402a855f1741046636b951b052e158c8da87ed26d252740528215033e046478d458f822e02fc10284ed2a360a5c72f86b5067205d45a1815d0b1e527c58480f52996044c38e8777206a08dc11c93ab1629163e08b80bf040a13b4a8d82971cbe1ad419c81751686157c36b951b052e163c5468d37154d163e2c78db49687045ca548b431c9e54f405e855f1c9e538c63590651ca9397e27682b72a3536d6aa08aae89db045c05f82050a6613b42b94b43a9522d0c59f8b0d157a1b6c72f4b039b6a2c0a91cc2ef05e231328f1d1e304cd395e15b81cc8cd3029c0528d8a82930bec6f740bf817e023408b86b51cae0524a568303066a0ce414b82ad293e05d40ae8669247142461168d928cd351f46328dc501ea19a408986a30e3a3fb43bb8deb212240d2a3ec6d5045a30843348d64a4731ad408b8303067205d4a4f8335052e2cf458486d5247119a607a86bd0d6a432408985a70e3a1a5c3bb8459206a0964334542b85521b64a3e50ebaaca43ac7014b81830205dc5594149817e527ca568149017e045c04e809b1cae0aa4a158b8118ca39449968dc5055a550a5c0c6b50d8208b44e294cd13920ab497f833510aa0a440fd82fd2b1a2e02a56c0bf1c2150fea7d82291b4943ae1148d94a00308bc11694fb29aa54120a4c0bf1cae0234a4f8b3d15722d04154814908da2cba0a4c2fb02913f8e4038fe29caf393c59f46018312122a1e7d4ad165102fe72b942b011a045c35a9001079e0cd49ad82e703f60bf41818175039e019c300956b05521b5c24594c30fe6055c05f4601a1d6) (q (ReplayFast.packedGroup 6 0x4841614fa7821217ac9a18295034e0aea7c9c31501ea1cd23e9d3f5082a1f4c3f74f6d814e50d25eac2bb05252f4e9fa948508952d5e1759417024252f2468cbd111a22f3a469c6a5058d23465c18b57153a05e436d8fa71eda3e4c9be808d28ae2e644cc8bb516ae416c5ea82ef17063e9c4688bd30dca0cd446982af04722e9a7d3cb5706060bf45ea905b17693e4e54e8b8316ae05e47b6937d0f721fbc5cc936313322ed409082ef0cbd3db64688bd30dca2d5c2358f6d17a923464688b829edb116422f8bcd0c8e4022468cb6f1f260ab45d388d105ce0c0c17e8f6d17a93e16324855f29ca0f1410248d19f0a2ed44cc8b99179e039c5ab8a9d02f22f44468822d1d6e4df44188bd508b20f1c7d0c6490eb13e167c982ad174e2d5c1778f8504722f545e888d396ae2f3c54e855f11a6116422f87590c8e2f32469c12127e6503c3f6808d0f02080c0e882c291a32a7446988d113321c5c5cc4f939f222f542f78a9d16ae17049ea82fb1f0a2ed44cc82fd1732490c1168bd09f230c0ca3d4f8596ae416c5e74f6d84ce2ed27a3c49d09521712797c2f104cd3bb615785e10c553b8e11685690db64fe49d84e9798c23c5274ac3dd29c1399e08a81812919398628985190971033e06781729b9751248af46ed898e130426592e68d7313046e543818332487a0ebc5e10521068e37681a283433d1c0648e971d2a399c02786b91eda39847df83811e5e149c81a8eed099200cc8d98741263e4c2c0eb823903413a5e35c8f6d1e8e0e0481a8e611f7e0c6c18e831f1f7615ec6b982391acd3a567a38381206a0c6c18f8e9703863a546454e979dda1ae47b682531f093a561c086b91eda3d1c81a831d063e08e46444095817a02521c0ceed1e8e3a5474b8ee3017a399c7c9831f063655147d38e611f7e14940648f711f221d042bd930b1f763fcc1c04f93863e0c6caa28fa71cc23efc74a8e970a4a3d1c771822d1dda3e4626481b51ee13b8e74a8e97063e0c6caa28fa71cc23efc7768f71006e3afe7c887469d2b3bb47658e951f2539867308e951dd939867c98ebf0abe398275fcf931dda3b8c7e28ebf06360c74a18955887030e047d05035819208247974831a06a4252404c0bd10110176368805c8667130c76c946b1e71099e31b8239053a0ccc2e8883104cd0cce3bb8781066513b611c8ec909da1e12a6dc46b02fa4dfaa14d3b12696500a07ec46301f9210623194b728522102a6ac15f26b553462ef84268fb31a8434f83dd083e11243f187d8a27f44fc08954c7863e15c436541338266531a518ca310cdd533609a94390806194c17054cba826165c2c9816d0855531e097802ca87304d4a1c54b988e2113aa56c64b0c9e12e2a55c19d1e91000e23e8479000552a6207900a8f6700e4a4387b306a90e9623e847900fa14bc1d247e5a93e1f9433140038f5a1ea43db879d073e000c1aa548788fa11e4a4354a1881e198e23c84770cc611baa4fc47d08f214941ce549d88fa11eca98549380123a9aa43c079073d1f9699287e4a8fb1ea4a88412580a20d9a03dd31f00f6076c09286e8a8f71b8c19a43a38a4a0e8aa34c56708d24222210d007290e1082a30c46b05f23b823aec1930eb9514e18e85e10d954bce97981bca89343a412d9126a17b42ac12d90bca87f179c216543b85aa52aaa17c59d049150aea158a5f0b662a2aa15c5b50b5e2972058c2210d3a02c40dd459b8b3e166c36554158bc61b2c2cf842ea3a7102c8e951ed881a47b27e5cfcb0465504e2ca85930d9519ae31a84610cd54bbe36884670b6a18dc9778482a7ef02b49fb540d8bba176c25c5407830a504c0615403845e2c629d1c51127454fee32386430d7610c437a85bb0cb20db49af53b18db6479a9d1c51726bd4e663708692a68f0aac9a353918b721bd29c3c5df08594d561fe8456a5e34d5464b8ad50452330a875d0eb25e113e627c86caa65f49049975355a6aa08bc1158ac2a6ab32341168ac8a5c3102420792e0a6a3540c01693e500b20892997ccd90b6a33ca935ccc515ae08bc677521f832e089a90cc1851c9d484e1a5834707a1480617882f71ba10cae0c2832aa3ff15841e851c7a82603028d1c4d72abe1582693cae51a4e08bc69f4d1d9a4e0ba468e4caf995e446a8cdc49d094e15828cbc5350ac143be0468202864f1b74a178326a1971344253853526ee147a404c0510af612f440450c98a4a548a844c6db02fa54e281ac13d221d40a65f68cc705e632a2636c2ed18d9385e36d86d11c2d3116234845b188940066708ced08ca2fda6ecc4691bb13c5e2638f169e0f035c783485188b6214272fc53d1cbd366e2678d9a8f17151c3c54fef8daa51227f1c2a3206916c62f585b09f2f15b4a1d4f7189923bc2779c5eb1de53b360818ecc801f0d1400747cb8f964e427a0c7cb24313cc61e582049e474e1c99a47e79c02310c22f8dfe8f431f9c3d04ea9a1f210348774a3394664482657d121081e4442411c123024232ba2c1c58316311d76297875d104539fe36d93fb0b0937c66f88b189ceb3c542194e5f89ee3c8a72bc17d26a1209e0c1919a8b07209c2c14e4fa82a37c64138ab69bd7103c20490889bb3116c5fa4dcb899648026dac4c325cd366e26384c123fd357e26184c9099e4b2269bd1a3099a133c9264d0ba082411c206905098d7) (ReplayFast.packedGroup 6 0x12d43e0824f0242416c1778f0308be1b0ca0787290f024d044f74f0388ee3c0c7f689f49e0749647c889e711b60a5c159826f14e510de3e081791332023450289eb086e2a0478181450e521e04ac0c2391d9110de015834b069a496418192ed14de0bbc21b5263804e0074504809f11e2266401584b50f82093c47f89031232560449282b31f222284494829b04723c0c931558181b22282a5bc8ff1e2a2442504ca0911e252dc9098547141225a4ac08999127a256c17986371cf2254aac0c4a309621582a92c34b069a247c22781670d7a1a7286cc34b069a247c227815d0d620ce285ed0bd21b152de909855f141224c292cc34b069a3e3a5e2ca010236247a544c5671eb928265048bc5132528265e2899924b224745048a8920b629e292cc55f24252f163e0834706962f1492c899907a200ac25a824f24b2157c5248a1313ea517e23e8fed847224a4015801d11d2038c07a829b1fda442aa26c2390e55496625a802b094612c4909856104964b8c00e802b01c625c44be88af11f225d423e829b01ea3fb492c52e38dc60bfc7e793aaa4b30d1c87091ff87e244425e2c4a309620d1c1a5865523fe0d1c1a5834d07a2151c7818bc5123e113c0ae81670d621af419c81f70d392f164cc86cf0f8249640bc92e314de28144f582f3178a5602971d3f50fde20acac08a0105f63c2292cc919120624540c395249e072664781508fa11e11942358a6ea11f246422e89149e071f047818919120623fc22e8f2f122a249448f815d29b13c0e232846b14de28144f5891f1e5e0574a6c8a7c92f325e4236846b14a525e648784671231197e86c908f017a496208cc88302321ad435e8f03120e289c1a6834b089e288c0918179145625e436d845f27ea1fbc9b192e3011a517c32f944d146d517e51586db08be05e409193f50fde4d8c17d8efea5c70d1c1a592e307a13c0e4838a2b1106116451393f30fde4d8c0c38979142e28dc238855f144628740918f03011a05029ddc6e90dfe01ba781d4b71f5e0b9cac24a17910619549dd49f98862177c3e244198b6a1c7a08cc883144e241c51586db030e25e41a3834b25c64eec08c83d108b211c49fa8a230fde4d8c35b8faf05ce517c4fc411986960d3404683c502323e3c51141198db6061c50b8567014e11f41a4834d0246117c414940f1cd61fb43fa82e728ea517c4fc83130c7e200437d8f03083203bc08c53bb944e241c0c3834b069a28dc2358eb70fde4d8c9dd808d028a27e4a1c8a2305f61b0a9ddca27120e28dc75b87ef26c6061c971834706960f4417d847306960d34a1c89f9143a048403652e3830e28ac4bc834b069a151c2af83c3146e11ac17d93bb1e1218bc9715585840607744fc558185e653f2abec45b143952e61a5834d0c8e52e2971c44f14454b7696e92bb081a4b8a55bc22f156d55e60c482ed1e11510ea40944328d955ce0538a38aae30d241a680f501ee46be4f08f151495452613191ae886f451c8a68437229155aeaba933301b603b2ab2c2af0669557e15785e10522057c19d459f8b3e0ffaaadcad3045e3302800d00104c642fa800d0f904b2438a6eccdd920015506aa08ce8aab305f4aa1c45f0ed154c6a988956993b0a9464e50d189ae188a319c46b0c660be48688790aa832b4c1168c94aa7b14cc29a86caa4f74204554407f80fe49ea3bcc2fb0ef154e65b3822d151d4df69be8338aa632504117886e9e4717ac79153e18b6a4f82a92c2f11e11546e26b9034aa1f45ec878825b225554162ae8559097153ee9ca84b90a721a729f0c46700b937ce6748cd70fae2fe2636c6e10c5530ee9f08c6d18760be46f94c6d85d631b255dcabb0452308aa7bd18f01be4cd2a72c47101d9141e28391b2a9c70a948f254bd951e2db41178b72a3b7040c9fc51d98c561b842e24d9b8d821ad43154d5f9abe366c8ed84bd23b152362dc85bb097152163728eeca8e30a6c6b44fb19a623ec46ac5457a5f60892a24c22f1975376e17d8ddaa86332641168ad6a82f177c2f582b89ea31b8c7a84c558412149c62a800b03b13d7e32a8f5ea7f3177c215401180223c8205dc53901754b9e25792e6a6fb058411243fb86920db4081842b07f612e25dfc4c109ce106a0f6c8d1177d02ee05d81ed010a0892993d333268503f631c80fca627016c28f9288a36b061c8da518f8bd6463a1b5c36b1d654c3e993951ca5cf078442743e980a20d143d486e907d25442404c0311011487e26d85c4a24b096c1319124a17f454412b9130a023069c1124f9b87ba1a9c07e4f79814e05ec188847d280654cc3cb930f0f2a20843cb878d0e3208bc36e818529ae159c05384bd07ae0304292808f0aa64c4c1d1472b81ea1cac7f14f358aa64c449c2414582420bcc0a24f0382fa117c9be948508913b3e24f84af0b893b2e56c822f198d3a6e7678f9b06360c6418483051d36157c8084e9b86323b3c7cd831b061219540648f791e06132490f8e9b1d963cd47ac8209217d487e78184c906320c6c7678f9b06123de432a8fe58aa620643a48f709ef30c6c18f85270a4a3cd4aa28fe4986b30fc91c8c349d9f3b3c781831b063a50c412b8f78a06b165c2e2500986060ce27f9c48128e13f162ce824e9f7f039c6574857845e393a2ebc78108d618dc090945505e6541ca7e92e91dfe17542eb88569f77)))) (q (q (ReplayFast.packedGroup 6 0x141c2e288cf121e21c414b88d5096a128c2e288cf14be405c5294507868e21dc00e802b112e03aca278581096a128c44f868d0b8617bc9db851d07e2357c95f92490a0e4af244fc01d005603ac25a88cf12fe0c04126950e90e312d401583470696227c130825324ea4b5c960824d1d220af4166879d10e2489244fc4b500560d1c1a588f924fa093474882bd059a1e7498f889e91f34d14930489fa50a4e1490d4897912e00ac00e80e92295225e43b825707e20d1c00e926f2ac6455a445c02b003a03aa43bc02b003a038c87841b5806613240da91b290eb1b9419a4871a63e4e123e2c4e506d51dae22e95868caf096c92a45ff8ace29122c0c8710b020d241a38395112e147421b8a7923ce1fc441a8187150a14041a688e10ed627bc78a8a6705523e922ebcf7700dd16064388581068e2c322c0c349068e0e5428e84370a02175c97c8581112608b44e445818b023b8c9d889d30fe225b441a85ff0b92173c3e289be8bff17fc2fb82971f2216bc4eb458188ee221c44d88770ace0c5c43a888b14121fc43f687f3106a20842c085ff0cae0a5c7c8889e911717242e787c51115175e1a4834d004e08bc44d88930312401c3f88835255a21ec78a888b0bae21a2438c349068e0e54280895310e2256c4a286db030e401c77185670fe624d44108027045e161a478c6bb0d62189a025c4eb0095233e1a3834d11074f7c8bd485f8c4a1fde35d86948baf0aac7d2424f93ea3c5453540fd944e285c51b824f24b2288c07e808d004e28ac4d888832afa1ee2127c0fd011a28ac4418027136211643dc8a2681fb289c5158883004e26c412784590f72285c51b80fd08e2288a07ec883004e4be45158187136215a422c8e7f01fa4fcc50b9517097a3c443f693690b1a139c9c185270fc2217c19e9277120e18e43fb424f9456285c51b92592426288c2a3957d049d03f6441818714561b6c01389b10ad24be40528a17146e217c19e84591cfe4fcca8b8e6b0fda1fcc25e84e526d21efc3f093012706508406180770a5e00c493b855308e220444838a23143a0fa407e426790021fd4241424f804e26c42b4888325f21b0a08cc12105e618dc20c40278232009c12785d704cd20e689290be8baf23c42eb891d119e0a5c15989251142174436a817f01ea20e448748cf923a246436d88cf12523e4447c48cf9232228407a829b1f3a243a133c24f04ce0462361c1871cfd099e47f87c111e1093e08c80270bae11641a4834d02f21b0c4b8899904ce093c467893d13be276423e80a705e20c4c090863702861ca439886fb109603bc07b939b13ca27cc2ef842e927b12d4015824d02f20d241a68f150f82557c4b08945127a252c154847d014e0c4c0908ff6919f27d43e08968849f099c4b889990bae00ac25a8271049e233c524945f1425233e46782fb053628149b389fc909b03d418a884d294d233e0bc845928b9099e2eb8267014e233a133c9711332175c22c826711721f049db88c1024223a4179863702f212d401584a3003a0934071955f11ca16fc36685af029a28c405e912084cf25f44cc8267024223024bec47d119d099e4cc831502f223a446082f304ce056c3c4958084cf12d425184b109560d241a680ef01fe206c21785df04ce23924bac6c1044125c62eb8179096a128c25884ab12fa267c23e80a712621f044b8898b1d6e1fe44ba8f93115d264e359842e92eb0d2c1a681230242260ca1c897491b7236ca1c88c08d87046401386c313260a5c25a84a3096212ac4c589310f820acc4b8899b04de4b924c9c6e3096a128c25884ab06960d349ad833502ba0b9c33f84571326260c4c58fcf8db621fe09195588d87046437183030672057c7c882971332009c2eb817908b212d425184b109560d241a68fcf011a11c484784770d864b3c46d88e111a2230435f863f0db6159c9f9831310fd423e0bc8a41140a237423e80a7062604845e2884d02813f3e08c8f038606157c1024bc586920d3407a80f7123f27ac78a8a6290ff206c3f6842f0b921ff2361c349069a27ec5208a3d119e28e435f8a3b244e3c544ef45d79126225c436817d110e11642b386db27ea1fbc3fa93630bae226c43a86e5110e11f41a4834d133221fc434831302421b0c40085c9123e559419c887b02be1764217888a923f0b9ca53488f90f63c5444546c386960d3431786370c7e227c44786e306063f3c22b45d78d8621fc18986db08b221b40be888727ea1fbc41593630fea1fb42b3847d040e0cf443887c110f6175c2e8889f100211c431f888e8d87266443a40278232009c43886c30dca225ca6c82b302ea057419a8893123e21b417386db111e048caa14a09825221a2361c6c31112226c25a802b094600742e180e9215d1b0e444889308d221b221bc43714fa1b6c54244378daa1b5c53c40278232009c00e8a09011a027c4cc9263086e2f143618f0312d13fb625a84a30b893c0e25a8023094612ac371855f2ade3e4418183390d7a1a6c0b0822503760abc2e14eff86061a6a361d08f0d852f1686c81f52a491b0e0bc86c3028a24f2361d3630fde3adc4a944378f8205e44cc808d086e3c0c4fd89d9014e1b0c50992591fda117c50046c388ee3adc3f787f926c61b0c17390d9118228040918f928d873bfc3618bc49fdb3e4446082b323222842781c9990056) (ReplayFast.packedGroup 6 0x19541a6838f111645b482383c3006a55ec8b84361806a175a19ec417068e0d3421992b0858b1fb43f087f10fb6003c2e7841f02a2112431c84470a5610741278655067a0d1c1a68861121e0b1495992b1071a0f0c52d92b5256e139443242c590c2003c19e84cb06a21e74992873f06c20b1403c8a2684cf1fb43f087f10fb6003c2e7841f02a2112431c84470a561b5c20e8835067a17dc27291b110c2099c260880e84cf12d42518347069a170c95c424f849e2a042228267001e16b4366824f0f3611f425a84a30b7a04ac1a4834b069a28144b6891f287229bc230866b0d7e210c45083d30fba0f0c96d4445849e099c095834b069a11142308960888b1734133800f0b5a1b34127879b08fa04ac1a5834d140a25b448f943914de18d43378849108620d445084450ada272415380268b9b099c007824f0f3611f432e80eb10c625b44f585cd14f1218e1a4834d1ce91afe96883c325a5093e0078267049e119c35f87f1106a50ac095834b069a218c44389d92872279ca7c88fe910f174414e844490c70d241a68f1504ce12d425185bd0056007421980e9119d093ea1582670256003c1a5834d142650e453a845b0d7e1fc441a824f055223a23cdc267001e1e6c2d68a488f37099c095800f06960d3452489fb14821b34a1c847708ce1afc51e87f10fda1fbc3fa86350fb620d43f0882b0cd61e6c4ef85cf07ba107c0a893da8f371b3418a85d10bee20042ba8a4284cf28e42838a5f069a0d2c09589fd2872293431a8479001e1b341338a5308ba1afc3f687f90f321ff42b689bb0f36009a407c73f2b05141e18883170a0d1ffe0c18b448fbb0d1c1a5834d25564b5420692d88d7f1b5c24145ff86920d344ff8f1513b110de0bf8b44825704ac31b8437001e246448789790b5a0bc44df45cd923e1b3449e87ff106a111415188dc825704ac49484378256003c21b8a5f0bfe2a0436b817d0b9917fe2348a80886f25e421b88d5086e099c179800f0d9a18dc090831302ee55c42ff89bb147211f44eb45ff801e009c1558fd114a510de179800f0b5a1b3431b866f10961cc442488350242529c44b88b90bf504aea5c812a85430aac0c0940284cf003c1a4834d0bfd04ae0078349069a10dc0958a5b14f229c4428845b14ce3c544f782670542009c4e6856d14850a861508fd105d62472133c349069a21445338f1513de174431f847708b60c4c133412b886e04ac5268a6f122a18f60be84690b9b383c1f0c7ef26c63eba095c4370626003c1a4834d08f218fc09583e1123e294c49e88010fba17344f58f1514c60f74a7088dc8b9b11e421b893d001e247c4078893143a23740bf8f9287c310dc1f085cc8bff173c2e891ae8b9b18fc23c8313001e2224428888f0ba217343fe87ed141117362b3888687c304ac31f84790626003c0c393b10fda0f842e786bf0b990f869d887ed08f2003c1a4834d07c2292c78a89e10ba217363fe856714710f869d887ed0fc2061c23c865508b62f4c22483e10bfe241c43185cd0ba21ff42b38a3a8b9b4ec43f988210fda0cf431e87fd0b0a545c2e6852510cb141493b45ffa7621fe43f6818706920d342ff863d0ffa172421780ef0e6a029c4ef463d8ace277a2ffd3b10fda061c2e887fd0ace15a44d98027054250a2208d3231e71003e5358a7d08ee219419e8a85086e17fc53087ed0fe64da43df9301104218f43fe800f13a6226c0c39383294602941168ee30a4e030c25e84e30a1629144028f970f521cfc2e99510801f29f453087ed086e2a142ff87f310424c043df87f10faa24945398a5d10ca009c522889b0312116c1178ab72902029c3aa94972a2e030c2728399073612f401880510a160dac402800f082118f653087f310421fb43df8a7d14ba2494539845b150a17fc432833d0c6a18f431c8a11004e291444d822f156e1d54a8b84e5097a49da508c92514e618fc5088a6114fa297422d8a8510ca274c54580fd04564f441738ea29517274c4928a730c7e284431a8a8b14c22a1453e886505fe3a8e44d833d0e2d29ae1888317004e274a530ca7d14ba2494539845b086e120a492c92514ba29f4a5c8a8b08ce0d341a59439142210dc0be8e0f0fde4d8c50b45f38be6180251bc6d7105128c614b947a94574fb42434a278dae20a43f7936302fa117c091814091cb437c881825b22111e6e17b82a70f3522861a5834d0ffa541c31a8960912f0d2c1a688a111ca29f449286d103060bec23593f50fde4d8c35b8a17112d22862d782a911ba228417d94db0c6e18d446d485b81ee216a45cc4b5094612c42558349069a173c2e8881b1e2a22e248fc349069a173c2e8891e944711ec23c8a60943b029c52048db86960d3446d4a1785e64f724efc349069a277c78a8a3a911f0d241a6888e8beb049c9ed424f8dae0d241a685fb0bea174412749f386920d342e785d1296d275e2b68ea2937f536c9bf89b1830622824cdcffb274d25fe8f4878492fb1b8c80449718ace215a4b6c311062e009c4e4496194de50e450249458dba08ac2c3493d8ace2902459c22f045a009c4594907845e08b4483493585f2529ca4194be920f009c4df489f8bc2189a44bca11287229ca43bc079006e133c29783572a6a1e72438c5e1051d141e01389ba87eb11ec23c83f481d7225c1738877096a00ac251801d01d6)) (q (ReplayFast.packedGroup 6 0x13b60b489d511f613b43cb87310bae270407489a7061217322ebc169135a048c2328935116117360b489ad05f205ec090813f011a02fa2dec169135a0a944584507896e12942e244ed82d226b4a5f88b082d325ac0b489d5060612ae0cc855f03fd05a647d81690b7a268414d88b082d316f44d08507095605a427689a68b7b17340cd81970b030a3c14686b329a912ae255850782d2269c17788fa895723ec458850713a212ac4ea8169134e066c014801b0552038c2c085bd21c608e44d085cd855a24ca2dec19b224a0c0c4b545818336448c12d90e48a0f26dc0b489a7024222c42838177028611a44e245078e521e04396877b02d2269c0908029003622c40718507052e0abc4d080f5047214ae469827c895700a400d84ab1162038c0b489a70a0e0acc49945078336065c43889a1053608e489144ab8b5e27420b4c19b033223ec25b84a509564f2c16e89d502ba059c0b482fb0a0e14ac2e2856d833642fc8e8452b8632006c995450791f60bec25ac19b0052006c07184b1a24a439a255c2fd12d503a609a80e8894719d434f8672804f159c01344458c0a18443654439892610e21a6c4e70986142a1a3c6c10d6a188a133c5dd09fd075e93292428257118c23684691c9903f6418911a81d705f40bd8179164503a60cd81990ca60b92072c2f705ea3172015ccd728922b32013c6dd2a51007636d9444801f03ac25a84a3096212ac00e898b025603940eb838f14c6237407b889302fe044c39087932806254c013800f01f9007600e806703ae00ac09586db01ca260401188ae8057075c222802701fa003c09586db01ca229c4a5802381ee53ca007c00f004612ac1598267037a107200ec0eb01ca003c0158347003a0d341c780e90a0e235468586192079141e09586db01ca3c6a223c38f0839111609580e503123d5ca1482f510d9107e1598f908257003c4ad851d0256008c2558a7911c2107c01380fd037a0acc0e3441f825627bc0eb8a6701fe039420f4349a8161212095c12b001e0d2415780fd069a3c5407288e114ce29e407b841f8dbe53ca20bc6df0be504ae4708349069a3c5453380f7025606040728d0f14f1099e00786e5066a0bf420b412b801e03f4372802702564f8ca6a82c4825704ac28e800e8257073c00780fd0dca03ac2f084b500560e4c3128267096a128c09585c4849f11a47d740e581ca21a445780e511c222cc46a829700560d1c00e834d049e03f47c880e91fda28ca127c0e511ba23844598187103e039446a84b10956075c25184b5103600ac00e834d01d20ba446d83dd222d075e4fc800e81cb0a5c00780230956075c07282a5004e06f4127841d8a3a0732072c0e5082e0a9407e4417801e12d40158267849a557a0ebc00f082e03ac0728297276e0e4c0eb82670bc2107497a80fd0dca3e447f6862484cf03ac033800f08620a6c4f289eb10f611ec07b818301ca276418982a5004e04444d1871d014a42ec47f41d7801e105c0728297096a00ac1a3801d069a0a9407e86e526b63e440af824d01d23fb40eb8a3304cd02e605380b8883b003c25a802b034e09344384417882e0a940134417801e105c9db851d052e0a9407e838f001e1b9401184ab1dda4e2a20bc297001e24c428e81ce86971af434b40e5854a0a5c00780fd0dca039419a42c58bc20a4a072c0e5121e0d341a59439069203f414b812b01ca0bf41338f1514460b9c4c1899f02ee048c23294a70e5255c428388892ae61bea133c29b13c10396015801d01ca0a5c095800f01fa1b941a6834b287212d425183490b8a099c78a85e10c4a0b144948915122216d41ee9172858b00ac00e80e5096a128c2e2800f058a14744b442c588e6273a133c29b096a00ac12582970256128c2e2801d01ca27d42da913104a643e2127c29b126d04ae19e80fc801f003c133812b049e0aac20e424f869a0d2c0959439049e099c20b8183001e1b5c48789f3058a40c4243412b849e04ac481424f801e105c36b8267049e04ac20f89fd1c1e52e43f88a010fb6111495382a31d2a17fa222c267025603d407b85fe883f093c324834d069650e400784170dae099c1a484450556111c8f092a701de03ac21982e7085e1acc20f4447801e099c18884170dae2934ab888532ae62222222c24f0c920d341a59439001e105c36b8267004e03f437182ff083a107c2838a4d2ae226ec42980ad1471107e00784170dae099c1278349069a383c3f88835254e51e407780670b0210cc21785c90bf6169c34b83c30d29107612780fd05fe28c220bc267049e003c4b68bc5297229bc449817f143a246415483d388f244fa133c24f2972099c1628a4d121e117c52942c5858a116c2348914858b24642318a6e84cf093ca5c800f04ce0b1446e86d7090e383c4d842c5801e29344878a3714a5099e46a82c504ce0f7409588da858b0f4c3f88835001e237436b824f096a128c25884ab06920d3416243d382562302133c12b11821fc441a824f001e12d425184b109560d241a6826711ba1b5c162c81b11723c5416285fb052e17e419ec2ff28f50b1616288d484cf1fc43ea826714a6104c52982c58b66003a133c00f049e52e41338a4d0b66093ca5c91b11499099e00787f10fb6173c20f81510fda1f8422384490a56099c162833d00560d1c00e834d07a603949ef43d3849e) (q (ReplayFast.packedGroup 6 0x175e323926c8b9b133c35c45a9830a500a2c1c12f26a915b62ed93908ad71b7c70b452d801e081c05f93e488030aa420044e98d9a435225ac2f30ce112c60be876889571b443c344a582ee2e121c0c29d11910c960be906485d70aac9e7406d82ee01b216ec5e510a90b2614e932c857f0bec80b428f82ee348a146c6d11ecd09d61749238841f05ec2b5420d817e0834114822d1451083644a80be841750449b5821283a7082c13a819b0332074c9e580bf032e0a3c4b988f5130e04840be82dd0b52481c15f820f041a08e44b782c912ee0a3449642dd833606640e993cb0b990b2623b80bf062e066c0cb86df28221e5c3c7815b09d21ff2147c873017e08b44c74275833606640e993cb017e0c5c13a86e306720cd4105887302ea22ac4b988f5130e02940908477125a0a34159896f289a265a13ac19b0332074c9e580bf041625dc439838104524852105c4ab03a5082623294a682d30b1c0b482c883a7082c104899d03a60be447a41d383a6082c104899d04ea0bac14b8197056225bc45580f505ee12d4a5f818105ba1e4c30b87211fbe072213ac20b0412267436981d3017e0c5c0cd8197262a14044558181051e21c44b7898f053e15a41158b19064a160c9028f4324521e3c32e82750ff9082610581d3041215b41474325817e065c0cc920b24610826014801b0412249c17a80e309490b7605f8197033217ca104c29705ee0c942d4819903fe02fc0cd819705ba499412d91950412462a16ec7bd0f2220ac0bd86d30a8e18cc16e866c894b02fc0cb8199221e441c10490fc864b0bdc2d486d3052e06640ff8547094a0ac447e8325047220dc480879101d220ac48994a508ba245a252c0bf096e12940cb81990b7e17dc4904325830a060443342dd83360664317863705be280a105c1d3064a066c0cc8a350a5a175c4fb80e905ba12c4510811b13b611e42fc8325120a02fc0148197003623140718177109a443c10590fc8bf3119448245d7864a066c0cb85d713b617e415888708bf30c9451a80bf096e12940cb8199145e16fc2fbc5af0be7490c90782092439175e11c85a9817e066c0cb8199242e48ac10492088adb147498a452d864a28d417d890489d3172499444b3a9664fd2258c19b032e066416f82dd0d76417a192c325096e066c25291ab10ea16fa192c1d30566129425b85bf033600a400d832501c64002192c1d305660bae25284b70b7e066c014801b01c612c42b6428f896e066c25290b2851b066c0cb82ad051e0a34359815f066d09be159887483a724b44a7886f12ae25940e9893b11da18dc0cc82f308d6048473c940f0a8e43ba0e9c85d017e063438b8eb711d905a60e984e8817f02fc4c380bf02d2540c35e8199032e087c0b3826f144a0c9417583b3078a1154536819b05ca280c36085a913d214b41818a7f122e119411c922e864b02fc0cd8199032e05a410f81672a061af41728a030d8216a44f4816104de28942968117129e0c0ca6c8a7f1e5e29ea175c0bf130e02fc0cd8199032e05a410f81672a061af41728a030d8216a44f4826f144a14b453b8a3f06064f1c53f89170a8e1b3c11c94d70d8e3b22137c26f017e28fc4c38891030a29dc2b38f6d10ae0996046826484df02fc0b482e7064a280c2eb8a2505d6245a05fc0bf0be609bc25945f3817e21bc0c385f3128254c440f44b382d212cc4a045f3817e09be137892c8baf05a4173852c8b9b25cc17788f48a5b065c0cc9503043e1ad4a3f44b385ce0c9449d82eb11d909be0b480bf032e06644cc9503043e24ec35a81610bee0ce205fc26f032e02fc7ab8297038a0e4498a40bf8b9a05a413780bf06420b9c192852c817f062480387f30db606641179429103e0a5c17384b3017e25ea259c8212602065c2b3936d0b0e019ca4840bf83fe0f1c05f44ad8f420d42137c5cd0db605a4a8186c10b5209bc4ed85f3118a05a4a8186c10b52276c14b8197056e14740e4806720cd09be0b495030d8216a40cc8197043e058435a935b29b20a5c13785f910f109be0cc819702d2087c0b095030d6a536419c819b0d7a059c17286c10b52173425b84a5096612b40c3826f117a22dc4718f2f11ce0c0c972426f8332065c0b4821f02c2540c35a935b052e53642eb819b0d7a059c17286c10b5205ac36d85ff0392019c1bd842d0ce609bca6180f713c519ce83389f08bff14041bc842d0bfe27c45068a69200e1dfc2d545ff84de3e944f145d7832e0e3c1c681c88b9b05a40cb81992a06087c36086b502c216a44f685cd14524d6ca6c829711be09bc54145cd82d217342eb82eb123517e6433826f113117de18188ed20b625922f9c197038a4c5403388c529a6147451745d7aa061b042d489ed1eae0a7c46f45cd8336065c0cc9503043e1af49b88a0684e70afc139827526e916f605394068a5b220443e82eb10d513b623593d0870323d41758972864b066c0cc82dd05be059c35e8380858706144b8416982d225aa132c547278d07669b18791064905a647d8169135a0bd40bd89cb0dba16f4194879510421e3c3c087930eea13b42eb89a7024219542e693c1058e099413482c30d4e14b4266803700ee07643ad931f0e1e2044aa48e63156d175e0cd819906024f2a2e6c2391342066c0cb918f137a05a44d682f502f6272c36e85bd06521e4c390885b1161) (ReplayFast.packedGroup 6 0x19f434386ca91b70adc46bc60d0c3e1b2a24dc86d09352356370869491a71aec3588624919f062c0b94245848a12e2464c7690ce9231634088609183218425c441b8982106a45ece91252522e61409536916f190436948b389b640d2458c6710d2522be2578248915704cc22948a78f7a113a085c0d7021522860838428913b1674125489b8a7e0eaa44cc5271e69225e1d38544912b1ef422a4893a666506ca894891826200b2447c2632241223612e82532455222e096802c91134c6c286409580620252442c12926964d1a440c83921cd128e2d6846d094521f629682268b47037c2d18f3290f712fc983487990f221ec8b9840f22a921ee204840b22bd21e659d918090e7192417f86968cc3178433044f98bbe10c4315442d86f60e3c2164007800e13e2222c007088921be003942e80ff001c03f486d800e54f2067c007019d1556003855490d7001c7e24869800e531a433c0072829219600388d68b37001c2cd4861800e504a42ec00725e5210e00390ca902f001ca2944ef800e13ba2cec0070b3913ee00384fa8ffb001c9bb4675800e19d2307c0070c1d19b6003866c8d97001c3654173800e05ca0ecc17b05ea076410747c9800e065c33b86810aae13ec25c47678e864c6caaa451f8942147a395c4a90b851c6e5c580d91a291c1606993e88cb700940f84639952a0a6454c45ff807e558a2e7c29b1b65117622e8bf4800f001c1c685ce8bab134ca4584a90a3d173e0738ed08803100462d40c78312173c06345d39a86117469d45cb88ce116c6a8443f99da16bc675443d8b6a11b43374411a88e43da1d0c01726dd0e6e20895108733210c081842884e7134c30b852884574ceca1c420d8c8e3e22105c7092a3d08260918208831b463c15b40b9830e030203ec6db0b0d006e0e982e7017e0c5c1068569003611dc36d807d045608b4052818701d202e490c94352822082c3cb878f0f2a1c649b4882107424e0c2ff8031009e149c25e84e70aa6204440b8813263e4c2c382870f263654747a6806f2a3e142c09082730e5503a60c380a5045a1b6c23b85690f921efc3b3871b103a4e0c10980c30182528c2c3804f0062149c25e85531022205c98f930b0e0a1c3ca8e8f4d00de547c0908f928173083403e822b0b96006c0c380bf045a15a4a04875501d23d7405f85d307320e6c1a180a5045a063405c93f3109e1ee437987ed0062014425e84e50fc2154c93b88110c7201ec1f48448817302fc2e98187045a117c21e843f0172520498087f3200d02e61a18187017e029411686db08ee15a40e982e7062e3b8c80380b9097a1fb4018805126d21e043fe930f02d2084a2e9c39b030e029411686db0ad24e0ca21876526d21fd438c881d1052030ca518587006212f4abf40e98456083403e85cb2812006c05f822d0db615a41328765104a4e0ca518587097a03a22e5c1d3148e2854181897a845701f40e9889d045622041818872845701f4442801b017e08342b481d305ce08ac9e894110312393c3cb878f0f2a1e349b4882128de51b42ff84bd10d6117c074d52f264a4c6203ec01b00fa21ac43980e920b621f203ec01b030e083405f807d045a141e2b48f5c80fb01f42a380bf08d61ee404680a5045a213c03385692a2e14040cb93c710c101f605f822d0ad2029436d89090a0e507405f822d014a15a40c385070eca084c9c185490a961b6c23b81970a0201f43e4871b01860304033804f10ca072442e407d817e08b405285690a0e1d9410993830a92152c36d8477062e0634a048755068601f402985cb10ca52043dc871308ba196c3fe93570baa174c28745cb817e1d949c1940900fa0d0c11680a50ad2084c27385490a961b6c23b8317031a213c22e865b2a5e4d5c40087b50b964c72432c78903a60b9c05f8317031a00c4987951f0c6e1c24400807b02d1141e2a481870fea1c643c694e901860304018940900f24cc2132c7f52761038e1738922803722444c381d300360c0c1068a25017e0294116856903a60b9c132401b841a02fc11680290036141c071819b10c74484885825b21c1099690c8265286903a6074888d0246074c17382fd11021b7caac420d923629dc0e982e7041a218c543886514524f442348a5690cb074c181898e90c7074c173846b27a2263c51482fd10c508360e9820d131e0c0c17e8a8710c7416c5034861839224b242dc5170a2212e242bc6db2831215609a865329e2100c17048538d1e165c02093aa909f061c9cb4849817a00cc75f8f709087109c74185e304950b5e16b8308906f18d422e87fd0fda516a3d7c6c10d6a1892022c0452609143e3d7804a8a1b143c246850c89f313d427c40c7854e031ca84400f801e53ea418c00f2919207e00795049037003c702480f801e4b9a3eec00f1cc11ef600794ac8267003c099479b801e4d423c3c00f27451dfe00793fa8ed3003ca06472d801e50f2369c00f1cb108f6007823c8d8f003c78e46bf801e4e5235cc00f109d19d600793788ce7003c9434671801e4d7a336c00f2641197600792fe820f003c083402d801e00b225cc00f097114ae3c9878f0ef61e0429546338432080408b46018b6a119c33744ab82fa12aa127c17d049d17fe2b489448bf30b9c80044818902532a25bc18928510bae36c82ea85bb12dc16e45f78dbe18022f9c6e52ac9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x119c4b940e581ca275a529c5e114a529b617b8e4094d7455c8b5840922e9294e35f8a5293ef12bc4fb4a698cd2501a533cea921d1298e07a8dbc94bf297c8eb4a6188624e1a52fd2c704b649c2529c1b30ce92206131825724e517e62fc888094731b6c3678e40826743c48bd8263229501d6099845680130e441c78009007a01d497e8009078e0f1488c89891be527be65d841719a924d6360893493ab3a5c2194865849a1904432413b87e2372a06bc0d713a9002609d8387001127ae2f0862287ef327c66a83f719ad0e861d08b708f372da414c8b6c8743297c5a4400986f60e441c783a10bde00221d0c9eb071e0e444f783a1148e298453185c114723e446af879b0c1200bc5294a6394c237a47c8932f22f529864b7913a94bf2dac82d8b7694bb30ec61a82fb1d9527ae4f585ef071e0e441bd8009a2ae42748b0917721e2555c0044a53840e26241908fcb21e106ce0d9826693d70a5c1c7801b148e0dec03382bb05720c647418a530b821b8c52b8a5b13d5295e2af89290cee295a52dc3030409295e08b86ca94a70e3c1bd82b91d06019c51882bb052e234466c8cd5298a3342526c57b257d292e8888409222d2926a0d933294434e1ca6881650b2e2884a8d4a47871e0e1c5864a45a3423ab491b4a438046337a520caa9045a2f9a51ec6e10c4928eea9c8b7294731a34a3d4a378d1a546a51ac55f040208141809544944b289488649ad8dc626b229fc53b0a7d28c64c3950e945f090c14a489b9136397440b4a29a22200e484a4a278c262182512d0e104c24482511cf0116c928862eb840488ff11fc1a6496f92de0a941548cc4943b205c0dd4657a34a195c9164a158b7619d24f4c6e50bc227a2509c5410a7a23a2508c2232ae92836620946f1835280e01d8a0294131b8434b40b1863a02c2503c173042e0b123cdc1170f361822502c0392125280e01b909a94031aec35886228a3f12a428f49ff88124b7a176c2ed19763d5c66a42ed995a32ec1768cda93fb0f0c65749fba44632da4fcd2552492103c92949f7894215824fac22d191127ce5fc8cf119d212ac65949f1a86233ba380c70115b112d60bb846d096927be00c93b493db130c7e549eb990a2d9464094c518f927a6157948e93cf05dc5a247c98ab61f2221ec2fb087918063688600936f060c08944198d9a1062007c01b001d07ae10b81ea92a71324731481baa06206a407c49f101d1dfe3c3877e8d8f006c36346b980361ae22d0c5a1136d21ce36a8952909b1b8c439464b8dae383a2c1c64b0b051d7603980710e3f006c01644fb833e13ea1e9c17707a5068e0bb884c832306440d1449982ee1c7a20cc2a315610fa617d8418832712641f4407b832601ea1a1c3430eb92106177884090870bc497745338a66210a122c263228504b6096824493cb0484a5349e3998227861528b7093bf0a44757865c93b7080411181f293b3330467582ab16e1275e70382fb18851cb6757872c92db2f6c5db896d17b9173e2e782a505322ea2122c1d3048a0b8a4eac0db02e5274e7c094730dd50fae012813107d525ee4bd89c893a3274417a82ef1ba9274662382e9187127361598308939730b47978c38939333b45b88cd5198234e45fb49c59c72452a4dfcced05f62fda040d3ff003e0202122c1e5048a0b8213ac2751bb50fee4df9072805300a41fd49c1987e40a24dfd29f23960ccc94b49bd8bbe31b24ddcf25171a0a9469849a1a4fa0fc48dc4915922a1b2a4cac9a1132a34ca255c2f3095514262848246936f0b4412449b38dae16cc6f28e0e93632184a4549ad8c8e1b2a4d3c6bd0d31268e0bb811293430bdc17a8c14933f53c42018932836f067c0db84fb819213ea4cec4611a95265e62287e6931f53745f8498b82ca022c32e49878806220a4c1c2e3025a227416f498181ea407a3b5cdfd1c0207b4703876b1bfd25ee5b88cc1053e328a4bcc46908ce2ff2488c0cd0329179e2f3891087fb0ff4076497783a620c434a497388b6318a4b8cced1246331a4b7cb6d054e2dd24b6cf2f175125ae0bf8ab892d303d4a9694ce926f24dc1549470926f24dc5cf49659d0e0fec76649618ca2193442d495b89de4d624abccb10c6e33b24a9c6d70d9a39423c5c4cb099e1e2c901490585ca193448245bf90c216fa4a7c88311a1252e0918dd2928b1b0435a86269283193432887dc926b1aec49a493d8ed2188a49dc86d0ac124de14e8b90926b151447e49338ca63e0a498c6e509f124a62ad855711f9249e562829b151d249615981ce9243166c9d2491fa64e4cd248ed53703911986372866090bb0ab40e74689aa9e092a33fc67f0d1107ae0f5816103de129c42e40b191fa1b2a008d19b002202c248dc6e1102d1c065548701158d06ee27d81ba923305f40bc8ad287334cec1cc45cf8b9e2f0248bc6bb21a214d629a864d097124567f985e70971244e25781f092230db427f490f83064f82484cb3516662c1c7978b12920f20c43d749058ca212e2481d39d07a11a2634486ca920338fc723846b18b523fe637846718cd23f62f485e5097123ee3de88f582661152476c6e1040e02fc3038869106114fe29f86ca91d3181c30986ca817702ec11048e78a7212e2471c38f068d238605e90a891bf2d1c59f82bf1579063e403818e8f8b30346e587c502990b4e169830491bb) (ReplayFast.packedGroup 6 0x233ca0d864d05b60ffc6858cdf0ed643ac20b8a6d1489233eab69551266e17e2433c37703321b9c0cf80c9056e10cc14281af10ce207a3e2c5cd014207240cf80c90abe07dc0cc854703ba06ac0d3855d0786207c15b86190c3e235c437859b0f7a342c66f87c48b9b02840e4853903f206641ca862d09fa1734158953703be15741b8881f0ed2259407380468f8b316c0d681d68b9b02840e4839509fa067c064855f03f207dc0cc86e70b823d5445c9537050e543c59b93371c7e55b21a1c2812aa102861e380a082630ba45f5410b9ba20bbc62140a1814204c430c8c6e814304c40fe89fd01ce2a140e4810b01420b9c2a382970abe2ca2050c13106ee07f44fe80e7150a072408581a7078621e405085a3056e17bc3e2410b833e032400d90eb040e069c0d581a906ee207c1d8858906864ecc2d0925f0862235c085821d119d0d0e6068a6511ca372c27285cd26720d0c8764a8583fa039c02389fd05ce04c414b802b25e20ddc2ae83c310f2028454285a312ea4cea542cc0d1b960534272836b150a0fc42d980bd21612ca67088eb91eae243c59448d999be0fc446c8a5f1bb60ccc6a849fd81ce27f48888ead21c138de6ed8d5119be0ccc1f892449c3b46a41f8924c989b3d5c2348467189906360c68432987f0aec5e6c1a703912ca60d28b28945f3e1ca8f497592ea28ba5dac62d03790b969788b0c835b379c17281ad165b380471e822f165d06b67ca81ac85cb38745968dff058638da0d6cbb503da55e45e641318abe006c0d6855d0ab21da40fe80e7008e0c241728407271250cc098802d187e18b40e44c3f856a18b416742e583fa157c18481ad01ce011c00d834705ca07241588c3f1c8306ac0d4881f286608f2172c1ad068e28042af80e7056a0b94140822125e24462172c1fd06120b940b3869d25e2218a0d6c1ad1123072415d41ad83fa039c023855f00360aec2ae8309056e497c0d681af103e2414a1988909c7f193440f42cf82ca0b3c14a4e1799b6335466b8acd197651845f84c3faa6e0e5261ad1a707e2492a517c6b9043e05ac517852c966f385c1ca487b85f62cda3cfc79f263621ea13acc35187e09d259bc2f117d5119623584651c92383471482c3166d38e65f1846b16c120062b488009c4b21cc36886db1ca9041e08386ca9c2f21b42c786ca9bd7061c54448819d5a22046f54d0b9a160fc46f5434b8d6a0d2a440cead11011f2e8f591f0820b3c8c14a81050f95381e362842a9c0b32ec6648acd2a66335a6fec26322bd041e27d85728117022c0834df398c6317e62f929a9bd7470c933825b2529313e62c8c43156a0b0c627465d8cba0a522cfc6470b3d379e7038e451c4a0b0c59a4dd3a3a20fc494a4cdf9ba6337c6f34de98b364eb26edd2e11bb527fe4ff92dc9bcf474c8ee4ddba56a102c9654dd3a3fa47b48eb4d519bd641e4205908298b7480470382e91bcd27fe4ff840f18b527fe4ff92c0931f263c66a4c5fa53a103c9474a6d94da3802230cc6908c2317a69dd3b91e2934e617a8c569a4719244374b339b2e2ccc7218ee31c7d343e8fb83f12581342e12b826307e249ca66fc40f081247ba647cc611ce24cca637c55f0b8130e663482f1187131b699d85f898bb3174631cc6304b24522631d27504ae47da62ed29d24d2096c8e446c58d761b04362891498b7102c9584c3b800e12e23a5ce39251e0fc48e44087810e36122a7c74b0a9d2ac6558829b0552345a435cc75190e32044218c7a8cb7150416d865b10d5115e3de8456985b11b45fb4bd38ce21a525e2c0191e4d2e1601080b301ad2da6651829b16e12cfe33d844496773d8463b4abd96960a7c6004ab795b22b4c15f8aa895632dec14e8b8c89c32e245c68b4b09c22e1a545d07b017a431a543cad315522b642558ac6950b2b247ab8ad295072b24569927b15b12a062e8958a8e971d2c1aa498b82d6262a53fc649060929f663b8923190110e61aa8439083529ee0bc8aa094f3061c0be8a8c88bb11ac22e4a77890a4c0c05c9481014a323a53ac8710f3529ce04e804694e346648d949d788d23b824b0c2ff18e901961b7806485c348d417089d7248525166408c8318f22f94a348c7a925b2a245f748f1a2ca2a2244ec15f274d15f62ab84b88a1f159c70f44f1a9ae4d843aa434d83022c6202dcb651906016c1a6857d20d646e49448ed9190a32043a087a909e254449418373161513c60c186d5255e31ea02dc34d0afa14046428c810306016c98993c909e2483494180d91f4a143a313c92911b90d362f786271b364e34538928920d646e476c83330e864a0c98d834d241a4beca42891b11e231da210c35f08411e6e64e879a8ceb039ca8746278a22145c280892d19022d946418183113a288c53783190bc219d437285e10c4e169c18c8c83125a145c2808c87128a183caaf85990d7e31c47718ac0928b24b428885170c5e25843de8c7518fe0bc4796489d99022d94641892d0a22145c2808e9b20d646e444e860311f219d633a8c7b17ca045ca348c7891f3321c15f8be491e3320464391e518f5227674d88f1128a4a3447c913b01a629cc63b86e5102e2272539c4cd04c61b6c25b818f009a2052538ca230dca205c537cb65053631ca171c0db05c5275e13091a09117035c12642e1a46a48c20f3c2df05c2079c44549738256)) (q (ReplayFast.packedGroup 6 0xe3c0b682b70486543a0b6c6bd0d82162a072c029071e00a4072800882c7130440540e58a72039c0728c6f0c0e184c014801b0abe06fc15984ff103e21840b1816f063605b40b982752295039607380290abe0024072831905660ab40d6850905fa21bca8741ad8b1e220c8a5933b18c50396014800900e601c40df853901ce15741d883c30ab2006c2af85470b3a17bc1588267127a23ec07281f70442160a072c5f92676220c0728351247651640d6459d805200240df853901ce15742ac801b0abe0adc373831d11fa13fc40f859d2a1d162e01f858b260a034c2d2475b89ca3c7a3a5c28305a21b2a369c0730eba19360ef8b088b0719341a8d0eb1a6e444488e8e1d1d5a160c1a8464d91064ceca8745b1a3aa49bc12b928e8b071e7c8c4453986f600a20b9c309063605ca284c3310dcd0f3e6ec898e85af326c678822d15b105ce0b982d70d95075601b81d50eb64c7c38787bb0e82547caa487c7017a421483f908d10ee118ca9741a5834a0f3a014c3c700510ede5478ad915a62aa4568916508ba1b4417d8f3c831b297c85e83f1017a415a014c029071a0632115c22b04910df60af842e831b06342af8297059f197c3a5418d80520e34586801b005214542af818d055a0acc40f85c103820a5c28481f705fa0cc407383b706fa0b3a1dbc0470632140422c83b708e6160c584800d0b36253c441865f16662c1c5408b2e8a13170424dc0e702650df699d89ff0cbe2422167c0e70b82543a164c2c9086509062da85b30ed50636014824106fa157c31086e709a210cc15d81c10a2a0adc0c6831d0bd6126c78a42c98b620ada120c0290482157c28481f70592134415a853525e2088435c8f99059d14d6073911885930b240148241056a0a0430b86748a132c340fe82410abe4bc40ee82cf8cbe290a164c2bb048300a428e80290abe070416481f70ab21b9c15b801b09a223f418482cf0a120b4412086d30161142600d851512090b26014851d0a12157c01481fd0a72145415b86e703a6134445b8535059114262af81fd03ba0b2613a864c84f323f4120905f27550876aa8886f043a1422050d083017a4332014c0a1059209e4014830305fa07ec1e182970e96197c30c80e7122a219c48e898f139e33b2164c0a100520c0c13c82fd05ce0a5c2a382c919d615de2a382c910e60e845fb8ced1962459408c8cd48593389416488df030e122c3f7882b120233cca7e8cb485930e844f9874b22ca04a43f887ef0e4220d49b1882b09d22ff466781151fd202f454442798052072405082b3055a0bf418182e7052e067c2a3827910e62384467896d02fe23944e582c91b5604646df427991be09e45ed8c671b8e37b4716817f0aed09e6712818709161fc43bd896504f20afc2558bba84f32d846188c3d047209e24b2cbe30582373a472c17f18d237247178def0aef0c5407a847d014e15da467d1b50fe21fbc3f987210ef620d49b1882b104213a4472896501b23fa408a8dcd1b7602f42b388ce92cb2ef4a7f8bae91cb2d8c06c8c3291c323944b280d9155e1de4587465f961a2a2c1f888e120a900a61e380288aff2aa402a8ad68053028401482b30be6039c2af8547052e0f0c32f861908621d2c2bf8999130203f4aa0891d10cd26065f48bf117fa2d244c08bf68aff27cc48a902b01fa02f443390a10afe27f248acbeb17e22ff44218bf68e972adc547465f8dca15642ae855f03a624f475085990e9500a601483c30abe170448a8901265e197c56b49158abe039c1e18029122924764bc898e922b170415c85f907624904687843306ee178e78a8a4913a900a605080e70ab215742af85c1150a00a415681d3063207f40e485f906ee4cec72f836f13320b6c783899312290dbe1f98ecd048d00a605080e7150a15642ae81d3072a0db41b7881f0bc600a448e4b098a5a087a48ec1fd0392011c48e821904792a162198a6d872a4f9c0e448df91be2a920a4cc3905de0522521cac7159a2b644218ad2944f157c2a38cf319d632d42558bfa90cf219c88d49fd93fa426433390a493fb27f45bb490199e633ac2358bfa91ff240447f846908da394a48ec2ad123927f65218cec93eb27d465249c9a0c602f485a496596822c247978b1491cb2a545528a971e5e2a9a467c6d50b09232636b85fa90cf412c05e909e8f8b2f4454e822f03d91dae72a8e19045e2d1a364c0e70bf11936073914a8b9b491c926840b2495163e8788ead22ad0bb688d925108124922172c035206d09660cc81ab04322322082c2592351028605082e5020a173435a86c90d7a1b0459b84310c3217bc29c81d1052e163c17692f107620f0c320902d186a0ffc71b876a8b9b0aec17280a105db397c0e4410581420b9410c81c90ae207742af853903ee066414b855d0786207c2e685ef020a0ddc1764105839215c436083470b32041415a45cd85ca028410c88908a6b14d405842e587621734172864d0786028497881d1052e1dac15d86191f7d19361728377078602840ee85cd0abe07dc14b89c10c9a17bc176464d8b824cbc6e943fb9a16337a176c2ed1382272462683fa85cb173432682e48ed7324465d8cd71dca2b32326c0a103ba0c7c2e6855f03ee0f0c4e08e1718be17045138ea08b9b02840e4819f0192157c0fc81f7052e17343e288670c3210c446b82b10786) (q (ReplayFast.packedGroup 6 0x1a3433e83b10ab6155c029801b057202c408b80e70bc6218a0c6c6e30632151c00d833905c605d434582b901ce295c470416387860ec40b180530616506c173854717ca32046438c7f12323c220b1c05313ee52c417140538abe0efc0c6805302c6147401481cf00e6006c2ae85590ed2071c0fb81e71b3618ac37281f31c820c220f9c163031a147400d802903ce0ec402981cf00e6071c0fd81f70c52101c7a3859903e62ed20b1c0e703ce058c1df8c6f078645d44d088ff05524f548bd41e78a7206320efc47708f611f4713418d801206341e1838503be014c0fd80e70cbe253a0efc38d031b00240c641d5923a30b4676418d8abe014c0fd85470036077c2ac855d077e0ec41e1876903ce0c24a0d83b70cbe014c0fd816303be0efc1d883c3003615742ac876903ce0c24a0d8547076e063418d82bd0bde07dc07383770c22546c70b83fd079e4ea41038c351392075427f418d8c5210c40738e17079e3efc43c88930319079e0b1805303f60bf4372935b0c4a0574073951b148611441e7886683bf170402981fb03be25bc0f383bf059d079e4b780530612058c1c183b107861694a0d8571048610fc22f845d19cd077e02982fd07420b9c45b82a90aed06f656c857f15a5014e2af8052835f20c43b48868825b13ec0de4053877e077c096851d02c621d400d8053063e21ec28a81cf038e01c4039881f0b2e16542cc81e7078e07f410c8445078619b42d88c5a80a7014c0ef816310f6006c096851d039e071c03983b5035e207c99b82dc876b14740e78071038e3d1c0de412d8b8221ea029c1df02c621ec26b8547003617941da88b31d9e17047508f47079a0f2443a851d0b2a166445381fd039e04b43ae8efd04ea014c4c545e583be058c43d85470b823a847a388750a3a16642f281cf038e01cc5da82dd1dfa09d4029910e8bcb077c29cc16306a107ce2f0887683bf0efc073800914e60f1c0b1887b0b82179475085950b3220f443a8ecf0036135c339854703fa077c4ef83c30a7104b6012812d03e517960b1887b0b823a8443a85990bca4bc43cd9231233e095c91445158a2a06ac0e3453980121f2c29c41c5838e0e440e248e181fa23824c5c0fd04ea118491e4881951649222e6c5cd24a514e654389c10a71173684580bd21a514e691e853920e50416440919d020a291229cc0bd218113ce29c85cd06d613ca4bdc6db00451f2e48e897a8117022c214466d934249a412991c88b631f2c1f885b08ae346ec1f8927e87fb21b426b8f470cd906ce2b881b2825f04bc1fe4981863226b24bbc2ff1ea107ae0b381ea901f006c40741ef8a7a07ba473c19911cd05a6352816892e705e4a13483788f220da48bc6b1122d259637089768a1f00d420d44f39bb6495a230c4f312e611821a2c50f064d08ae2fc854713ee265411583452299253e5668aa90fae2b4a49ecce508be33aa496c8d11a8234f448ac0d91a190d2e1a58b8e89370b8c24d48fb978e387c4428e2291e337d47018a891c0123966998f291ab5122e3cf848a916f151c45b8a2711c726644f848e197ee24b45fc48cf99062d9464088f118f1022e0b2816b0115160e1e188e089b3466c4fb800e88030bec64342e38786039c171837f05720ddc1d888ce87130bbc63a437f81ce160a171c0e705c50dd61c78b808697357468c80d91aad0b8e1bf83c906ea0ed4171834b071217e42f182b706321b8c426886e85c70dfc219887b09b227dc79091971d7a10041c482ad0bf2092c171824888031b9c1c482b7063a508a1bfc37f0632160c15683c308020d2c371884d11bf21bc2fc440190f60dfc2c183c3055a151c20084df98da21e2200c8d10802350c6a080551a790eee5ff822d18210dfe1e18583056e0a5c43d88df077617e42f1925f06fe137a46fc8e11f62349c43985b32302454423488de91c303f443948df981e0bd4696487b877e21ea467c5f90bc7178c219487b81ce21ea45bcb75199a33bc4788cea90f700a42c1487793160a42439cc05181e304425b8aaa8177045c05d8ed48cb7196c365480b95d6354c1178d2c8f3f060c53c40db8496092406d939e8ed71f14369cd3d1a1a40546a041ef843607ba362c1a71de5179625485e5204119061168b108b4b47041f892808b0716942c190e704be43e22d2d133048b0914872459d8d661b122c5c87b196e0bbc5fe438987120e2c0e7458384ba09848a845399aa241f2284c24b025a092227fd0cf21ae42ac199903289d706bc1494465aa2a38521a8c38f071a073a1a3c0d7048d089e8b28a7880bf017c9f38226868b313c2328de684cf08bca80424395062fdc5fc84b717d906b692f886282e73b2c678416d86e60e0c7414163877e00a2072d4330611014e87581a51d72243c70840298052014c062c1c30011014e01480090abe03147c68052818b00a4004802902c6031407241638052002407280290a7206fc03986d3071e0094360801b215a039c518858e80a7058c07280530abe190475041638052002401480e500a603161c78347001a2c32029c55d01ca00a400d86bf040e14e42af8009037e1b4c06283c302da165c2e085ef0c320f1c1d88053231a47548f987cb09ce058a029c3f125624a8c863921125520d142758053006e01e40c8416d82da00a447180e482db03940148009037e1b4c2ae801b0d7e) (ReplayFast.packedGroup 6 0x311a16cc6ed05b24b2c26292c885b312f425f92cc85ab293495e42cf85b20d1a164cd1b05de3012014c029040109e626184bf097a480a115c223115e276a113c5750929079e40393d2837b3cdc6434105844e45945b8410382ee29ea05dccb3191608b4563408b88022f92039cadd15de17445488aeb2b162bba038c18714ed004600d80530022022c0df8071045601cc05d85df06f610b408183b1144102ee26b91a32976170c3468681037901ce11580bb00e20044045807300360dec08240bb80e2004404581bf0386014c00d81170bce08ac0f382790566177c30980bb122e0a1213cc1e709ae08ac008808b038606fc0388053022e179c00d91a30d0212042be41e780a6045c0388011011606fc0f382b30bbe3b54112816b0859079e008808b045601c4039805306f60f0c05881e72a1e4c144ff40dd9aa635645c580dd1a2908ae1c7808a83cf349c3e28d411a7a0ab448a41058162218c99b9305114102c6741839880e3014c008808b00e202c41c786e1020a19dc1598607050a2c32082c08b071e004405880730566014c1e1810513fe100c982950e820b349c08240b181160e3c03880531d3602c426b85c3118a063608b8b0c81630044045838f00e201cc02983c30162041469382cf1461041632b9563223102c6156810480e3022c1c7801100e601c40e18053003627dc0c682b105660ec41e18ea1140223d41ff89ff1a4e02c20c6c05313ee022c1c794b10a8e039ca878987031906f62578597231e381c0af954c835b095c885414b822e404476a410581ce06b2050c0a115dd02c62a3829701620b9c0828e8e8163039c115408b80a602c426b808b02960b242e18597095e1a2c340868d0022006c0de831d055a295c99a81e7249248ec929925104f2102468e42c98cee1a0426b801100a6006c28e82b30c0e16e41ca82851eb207da0dec14b011602c402982b709ae170c18c81bd1189090e08b91188297022c05886810d1a135c1bb86190b86164c2cb814b04850a1608b8ed5063e1b2a121c2c908660adc142842e82970ce41be843281630044045814b0a3a02c41ca86f50bbe177412181c88163022c0a580110566014c14b84310c1a0f0c05880e7086214740298547195e07240cf80c905aa0b9c46e8e8f0ac60c9c7008b4303d90b5650486490b3e0b8a058c6e105660ac408b8d271daa0b5418f86430cfa02c2171ca331a3a443a16ac1171daa0c7c46b42cf822e349c76a89ff063e035420189210d0e3172121c62d06e104160828e01163a061c478414b81ce052c120d0f103f70fc48ab41ad946224b20a5c0e7071a00440e4843306ee022c1e1814b035a0ab4426836f10c5052e1c680110392067c06484330936022c1e18053022e052c46e82ad084621e40f941e78382386a0a5c0531daa0c7c08b808b0036126c31382b681434f346ac408b80a627dc750805301160c3405041059eae0d12050c08b0142004428e81c9033e03240a58b0d0116014c1e180a1002214740e4819f0192052c15889f7052e10c40f385c7275a0fec082414b80220ac428e805307860ec44fb8d27022e07ec4ff8a01267637cc0a593b92a1d07ee2f7861f06ee10c446b80b1060e0b4416a941b03f64ee446c40b189be171c6f483fa814302c4045805307860ec44fb829709360adc050830713f232bca0d83771a7610ca058c0530116349c12080531daa004415b8bcd071a343a050c54709360b9c167408b81ce0044159849b06620ab418c805307860ec41e3919b13ee151c00d8047048602c4050851b06f23af4045830b2676010448240b180a6004415682b3078e0f0c2a3838d014307240cf80a1195e0632050c76b069602c42da80a105bb0fc487c4243a33627dc21985ed048624ea167c2cf100e501470042cf9d1e23c47ab88fb05862cba121c4d114d907ee43c933b07fe17e44cf830681632b7457780b1152107ce3698b82816340545754011801202c40088621052e140430b81f300a63d2c1e189f91c0907ce058801b00221884305861d03e61e1c28884d100a60c6429984b90b12187430583190d96045c32a86170c4217bc1e383c31f7e039c9759249105a49520f9c4d100a63a6c49d40118012014c058801103e618642b686770d1a181c30984d700360e540fb8319063e396c26a8f451e7e095c77341f790da30ea0f9c05313ee3a84008c0b100221b840f9856d13d60ad41e1884d049219d20f9c0b10022014c14b860d03e63d2c1e18fbf13dd07ce37082af2a7e039c1e1884d03e63efc1fb88d083e7045c46e88de8023014c2a383c3002207dc7a5800913f20e541af81f283ef02c40088a0100a60f0c1d889f7055e1b9431185c90bbe40b41ff89ff11a2002466b839519aa334459c91650841004602983c313ee02c42f7829708620e3c1bb80111e962cec4f78971195e16d49d6924f24ba139427940118a8e233c157861f0c1a54fc30481170022235c32d80e70bf20b5443541f399ae33245668a3909e1079e02983c70b0506366a08c091a7a01546a140b181620aea0b1c5e910d102c6029816301620ae419883190036063433e89290d9606f608b8534831b02c402983c30a8e0f1c1d880090616506c0de83cf0b99058e029849b078e0f0c18c854700360ae48d186e30672295c073817511c102c61e382bb02c60ddc371818d0786)))) (q (q (ReplayFast.packedGroup 6 0x4ac1ef8e3a8deb16cc16e412f804a52242e1812f07551bb613082dc8da70324432802517090c768709113223a40e418e83328d6b1cbc481469b85de00da06dc0db27951a5606487c88aab03242aa468982ee36ba33ed33703e1193600b864c8c4f07740ff41458fde4d8c3f687810c4e0512326c0250c9919de11b955e8cdb0ab47c84019803208fc4ef4627a84a51520e6c0c909de13ec0e640378cbe45141e090990cbe4514313865f228a19b48a790e7006e0eb48a34675a63e4c2c62a466d877e451432fc3f121cd196e1178ec28c8b43dc870857b21e9101e18b880087170f1420341fd83ba07f218ec4c90986496a18cc22d014a02e20d0c24b267600840b7c16f1e81032618e81a10192067c18c81c907163a6a18cc3190c890c7e2e888c886330c7c18c92f08caf0bbc588431d8c8a0c7c18c92f10192067c18e81c50a3a5462322c0e71d6118ee31d804a8c872fac5fa8bf310a22fda31dd14f214604f48bf462d8a5e4e1498b830e8027023c03480128c5303dc5314627877a4532312c1510fde4d8c50f462382364e7a170d23105c246844469577221d15762b4821282df476c99a824a810b05bc0424463833215720b8c46302e10dae233836a8c3f0ac4004461d85fe3e82186c34f0619020610c8080820705f40814439897a10e2305c31d14a5096618f825886370c6c4c145e9863e281a2f3c6d1106d11461518968843b554c10e41638dc2058c4189398864b0c9405e828e86d7060ca2d409f987e0ada017c02f013e4baa1b0c04f006a131c75984e70f3a2efc7bd836106d64c2c2bc817f168a3d3216ec45105ba457a228c38508a244842f383c12149179e8c285e7077e461a2f3c57b097a02f401889d3075a45a22c4c051102911461c3905086670144019845123662054199858902fe1d0436a956728f915562aa87fd00b51796028953b2a21178e8488e3c8b9b131c44c45718ade15c22e5c9f51589143e01a850e8b8f31241338ab2834306841f88e7a8477172c4ce8d5683df18ec11d8a2c816302c42014085810a07ba2d8cb2f27a22c722d2c315062234222cfc68f1479164e37282af113d101e1e18202806f3dc4264852500f200dc3a08407264a53022c4c4c30ece3b622c1c5e1147915fe548829b15b9153e263854e8a1f15ec25e850f0926153a04bc07726121c34377951d012e0bcc731457da21e223c87045778d961114a448672811302241e8457580f23baca3994628ae31914a204087810e0a9c1528b9e8adb502c9c1455d8d7e4ffa289c1d30dc2144c28c8bd28ab7379409441e7818202e40f3432d900e0cb22acc6b30fed137e0e984de8a73014c10245339bfa451228dc4c914e1129e253849f291222c227fc19f019219eca44810688771e841ab43bb91a61a4a01bc0372a563bc20f7d43b03de1b2a1bec4a1093a10ea150c1cf00b5065e99d94f1293505c609193fc81f3067c06481971429012e5a5804b17ca05c460982a10562178450780f88543303c6088aab0a3630041508c05045e2af41be80a885432f940b88c130a3a303c608818300961b9415984f91816401c3f8877b01f253640b08225033e0a6ca7340f9981e060c6088aab200e1fcc41093010fda4da43fc81710a36305436888f711e62ffc1dd856901f23b8a0b8cc0f18222aac5f281290ff21e641508c0509fe05c44ee8c0082e3303c5f28c11155604a43fc8799054230143f993010fda4da40c182710f822ffc1dd81710ad24e0c2c680a51dc601ac7a68a2f01810df61be8c088a37146c60282a510e5146e5f28aab181e19540c18c110db64ec43f687f326d24c04410851b18021f045ff83bb02e215a4a51858d1dc64e0c25e8f4d0a4e549c3a7451b981e2aac9d887f10e42145607a829b136d05c65ff83bb271d012e0258b4a81f303e4a51404b981e012c0b88c128097303c608811715564ec43f98c072602520408b81870a2a4db401880a70dae158c47b88f3236a525c3f6807926d21efc1ec80511696221460280970e124c2c37480f100960a8ca79404b97ca045c2b18c0100961f042c68bfe8a2b4c043f98129169505c660885ef1556060c36d81170ac64ec47ae87ed0fe61efc98088210b0e12f46038171292e1d54a40806b00f23ce4a28809681f312f40c18477062e02942c693830172030c02784e70a4e00c403b850b100a4c2c374807b295e03e439a44ff855a2d2c06c8c0089eb1b5c3688d5c89e713cc36d90da89e733a436a8cea89e3060c5158112848f091c12480251225137e3c388d489ab149c0ed44c594ea25ba186ca0314090396072830c897f341c5c444af8d6a269a0eac1d5131d12560df8008890316b46f28dc288bb1b2c141886e88a300cc37c4011877e004221fc985086510be36b86db1ab1104637084111a4623521e6c3cd07961a6a216c49d09421a22211c42128350b8e62282e2884313d49ae418f8dba063a072c1f501c90b2660182c888231ad435e8694880f13247f24401a3b218a21fec4db0c26284c46043fb927a2fea1fbd24b258615ec96243cf8abe28d41e843c98c9223521dbc07907450ed68bf857b22f90df61be846908ce30521ccc411230d0e263c5937280c7065c031802c86fb355c2368c0e86e30e245f2436f8d2629fc34d4345893a1caa183c653060d0c9e323902c860f377ca7842e3a7de) (ReplayFast.packedGroup 6 0x28fc0ef837b069e0d6421084270b2e2f2421d85df10b642b401f8394887711dc23e8e2d06b2169c0a786a3168910861ac85a708fa053c351847708622f245a28e2c8213077c084846f1d0504261d881df0212463c21483590b2e11e423b847d1c520e9c51f886106f600e427e84b909760d543ce931f0876108472f8633040e3d947558f2a887711f423b84791c520d640ef8109085211349a18e1f0e121242214cd491e29109e1ac85a708f2053c3518477084e534421486bb02ca114c7258b4517ad04261d783590ea655dc21d8599275a542c23780b106f204249e182370336169c23e86a308ee21441d38e2b16561244a4288311bee38bc11782f706561e4c3ba8bc9054a09a2248c47708fa1ab40a781590d4638b49528bc888df1ab423e814f02b21a8c23b84311c5a2f249528850887753c41f6c47d08f211dc714437b86f63b041bd83ed10c10fbe23e847718a10fb61f683ad1d8e521c3da87ab024a0dcc76243ed870e0e0c739437b90c20fb41f7837306f639a441b8ed91ddd103602983d087df0dcc3a09325290e3ea441b847d08ee0ec471588271f810fb61ac847d08f211dc1f68fa307060eb41de8e2903be506c74195771bba36e411c8f7287db0fb41f7840f0f621d24206882d1f81103e09283911cd110361f6883c87df0fb47de949d0f5a1edca438fa90f52201427283b129563f021f6c47d08ee0efc1d68385070e38ac1ab87ad0f6e521c7f88ff50af63d4a1abd49d024a39f2002c3ed07de1244002835687eb164406683f486b310341ac87b307063a72206c3c106b30d640738ec0874b527c7d4435986b2218c3d9840d0e150d6643184ad081e00d443286630ed60ecc1d2901d06b23faa1d2c70b09960d5c3d187e90f3a4c943b5847908ee10ec2378ff50cce0e947cf85b71e75198e43184ad081e00d43b5870b1da610ec76d44ad90c61ecc3b5870b1d323f047db87e507663ea2207c40f1cd20e3c7d9440f90c61c2c256840f29520e3c73b44ad895a218c3b58663203a3c2c01d835910cd198e3318f05071e3992331c76b0e1600ec21d8e81071e404a256c70b0996218c3d9876b1d4a3a7c20784ad0cc51036207840d103e3a7c3ef8ffe90cf0ecc7f5443b899610ea432c70b09961ecc3b58ea51d3e10ee21d866286b30d64a4f48638f660f14430c0e71d11209e2bd8f488f671dac3d9882707060e341bb838f1f823e8c7de8e6910123d22413c76b20261ecc23e847b104e20dc4308385070e3f6c73e805106ce1eb43db8f75075a3fc2430c83708fa11ec7d18fbd072239a402883670f621d2441ecf711ddd20de1b983791f79209e3d98fb306e60e1c7e98e7310123d6a3d9c83d106e1c2c26587b300721dac4308ff51fba209c20783af2039218626587b300724dec3ce87a30f521fa4a4e8fcd075e52847eb483d906e00e43b5883d071a0e3c7ed90231cfa4dec9a68124907b1c2c26587b3107a214623e84771c3d20de38584cb0f660ddc41b870b107b52a41d78fe6906f1c2c26587b300721dac74587a320263f9c3f48663075e402a416c7ad0f6e0ec4a438fa8904f3a2c9a6949c903f103c769470b8e16409c3b5c47d08ee014c69a470b9e321c2c1f88fc6824b11f423d81248e171c2c1e08ea68e171c2c1d68ff910923da2385ce850e160e44812470b8e160e1c7e3470b9d26524c38583c11f8d1c2e38583b31ff11c2e23e84790a4a0e74992879d1d21162626485888caf06148e34555a27643c4129912a8a23195c55944179922144487584168a23105c67d8af91732207c1598c1d1f22364c1928d98882f105c5cc85110aaa207c648841f19f515566488c1d1b32364c5cc881f08d63adc67d87ef04de4d8c17e87fd1add14461528d7a882f364c40f84171af62e6428884311b1e03dc4138c1d08b211ac22f8d991b22191cab78cfa8a23364c40f84171af61b945cc8af9017e155460e8d891b2a1c2c22c846b08be36646c886472ade14440118c911b1e0acc27c470b8ace2be40538d9308ee105c6bd8b9902fe207c2f789b513724fd4379884f1cfe39ac3f687f30ff2140427284bd00d601a43df9301290a142ca0494811ac6201403c94991f25155636d8d94882f105c6c945118dc214041c885110a3a1e1c379855500b61dac22c93af0e15207e40f8d7b1b2a2be441684b71b2520b640f8d7b054e365a40fcb9919f632446cb8d93103e3e446cc87791839207e15680d91ac50fe601683f9115501960d8806489c7138c13f4815854a0a645d3480785ea012a0a2c547028920060658e428ffb0bbc4f247f78992507c8d947cb89f604b425c86bf0a89096e87282dd04b6448a3e4c121058d18b6882913d2272425c31691368f43012c0bd817915c1102e8ba82dd081645aa2d0c2810b411e2e6648cd719763db4566457781ce00da064c0c90aed1046064841088bb032422e42cf81920b3a1fec0c907f90d1e06483468e9703243a541f7819207da083c0c9020d1dae064895a8ecf032459f475d819226c23a7c0c91115035e06480d68a7f032429f472b819228722dfc0c90b7d19fe064867e8e1b032446d41bb819206ea384c0c911d1001e0648006888b032422246f9819221ba03fc0c900fd033e06480ce8b3703242cd46cb81922182277c0c909dd183e064860e88c3032436543df845e248a095c4611dd2)) (q (ReplayFast.packedGroup 6 0x2ac005868f07a21a1417380c906020b3417f823f00ca1d2c084828b10fa0e3c0e58ed514f90196347800b01560f4401f80c9047e0b342dd859906d219ec0cd838f06ee3bdc29689d501da37ec4cf83f9084a0192064c68f0d0a1664126956b025d00fe347800b01560f442cc86850cf6066c01f824b032e009472e80c8807f02ac005868f06ee0e3c1c683d10b32170c055859906d21a3c342867b0336178440b86190862182cab1853f0806041c076812f2aea0c0408b81cb007e31ea055c3830d0a166405582490cf6136c06b88170b85035e1c285990156092426d868503361afc36985c3290a062a059cb61054e2d4a055c2cd09b619ec0cd80ab021219cc1d68544815716640558021004a0bfc26d819b0d7e02cc0c580d681570c0416682bd00161954055811727d2447c84a90e12202149c9c9931112a502ae2cc824b059a136c0cd8109075a24d203fc51d2915002e03f85bb0782002c1808bc525da166412582ff059a023434786850cf60b9c0558281051613fc50582850f1600fc20283b3283502ae2dd84d306022f14976859904960bfc166808d0d1e1a1417380ab021208843a585eb1daa071c9d2803f0f1502ae2698bc50d823bdc584821f007a05ac0e48bd480ff0f042cc800b06022f1412580ab05fe0da434786850cf60b9c2e185e1050a0ecc2cc819b0496170c40b86bf25da506c630803f02020a2403f4101811a0404004861f03890406221878a80170a542cc824d07822f14181824902020084347956b266655dc04686850cf60b9c1ab816303720b14779800a82c716641268bc507820ecc14a830304921a3cab593332aee023433d82e7033615c40b1842900171e2c01f93a924d6002c1f882a70c8627648ac845f197d0d5e2cc824d178a0ecc14a83030492040401083690cf601fc2b888ed0575002e279802b24d6190c41193c127b2002a0dcc4fb03710a562cc824d178a0c0c0fa824902021a3c999957706d2195414a8357034e008403f435787660f040e4838f0b1e4ea48bc83f1289e1f3c3fb42958b3209341d98bc506060924080802106d21a1433d819b09a613bc25c857100ff062c03f412f804a0eac44d849f025d089e14581c683ef34a469683e71a6104b698193b0817f081c05f86be80b3071c0e780590259077ea9080d48003000420341d38002089a0d1c001034506b6000854c831f00047c940b7800202da0adc0010e6d0566000873882ab00040ad414f80021bea0a4c0010e6904f600086ae824b000440141098d0a19ec23040fd870e0722075c60f0eb9035688781ad21c101261c28387039d0106370851d077500fe525911a8073016c28e82a0801738246ea8e0d01d62102002c6d71522060c07a82a30ba2001400587f1090e116401c8af10226148c38e85a70eee21348968fe280733adc025400b83060e02002cae103060e043f885f680071b6c8308e568003000401c80050006000400283f11de90016002837707e23c12002c37700720f047d9400387823e8a000c001000a000c1ab40058002001401c847d08f600f400590031dae035400d800306ce012499b802c80175274001c00b008200e41d980028017000401f8fbd02925272000c03f000204f43da87ab01f9000601c83b300820004001cfe70f5a1edc23e84790006123c1ce400180720ecc23e847908f604941b383650016000424683550f3a4c941cf83911cd901060028041007204241d98fe082130014020803f1f5a00e408483c72009042623e847b098e527c001932506ce1e7482c4041807e01040848e69024a05263d687b7027b00e41e383b3074a3f02084c041007e00e41e383b31f823ea4a4f87b50f5652741c98fbc8083010426081092939010602087a90f3a3a447898edf06b1042601c87a900061e7474883b31df100fe1e08038800b00e41e080051d8200147d9803f07ea1f343d58125071e39a201fcf6f01a600fa07ed49d081e3ef201fc03925da00e41e08ec0800b00e40028409007e0f14805403f800a102401f83f50f9a1eac020403f807e04943d4879d1d6600e41e2835920363df42698615297500fe1c78039078a39da002c0050f3a1ea401f400588f211ec00287cd0f5600fe092949d007e01061c7838d06ad00fe7398391201d00e623c847708fa38a401c8471008100e64308039007e11f423b8c511a6a214407e8ebb027a3b4a07ec6a908fa05540a786a308ee0c0c1f48e2e807311f423b8d35007e11f423b8109076238ac5958df702923b6c23e84771c5e08bc628803f10c20dec01c86a92af6149c5ab8ddd060203f20a4c47d08ee31441ac85a70d521a8c32d82f90f2220ac337846d1c3d04261bd834f081900fe01f804188fa11dc717847708fa387c3548155029e1a8c1f48c50807f0d640848597275a0fb401f837b069e11f423b86470bae11c40b2804107a255dc26b8a370d02155c34a81d30b3a12e414a81f7287e10846dc4109807e0fb41bd834f06b204247c7844f07a21654750410987da00fca1c83ef07da11c422c83590b4e1aa423e8155029e1a8c23b810902861cc4425866f1c5d04261f6847108ee052201fc47d08ee38ac01f837703be0db40848db908f238a41d38a3f06b22f2421d88311c5e0a6c7c581591bee0acc665415982b20bdc0c7403f88ee11f40848db908f238a41d783a70752) (q (ReplayFast.packedGroup 6 0x36467a40b1893a12a42ee8400815f280c874402f9aa61c6c6ac400f84ce01cc00782b3055a02bc1d28297069600bc0588d5315d635546898b890d9e17440bf80f5254902c627a846709061fc43f78721106a20ac23380b10a2a221c5c640b19a2a345c2bd91e2815f350469e8d0d01b22e0a039c26700e63ec402382b1015603d44058297001e239480f8d2680e701cc00788e481570fac56e40738bde1954373829700e6099c08b82b70296069c7d385eb015e0884230854105a101ce2f7880b0b5e01cc0638ae7045e351a039cae1030e07da023cffd171500be13383a5005e355c6a98aeb1016355436782ad1a2610dc5c4402f874a0a5c0178d411a4e156c468402f89ea0a5c133802f055a0d2c233848300e61fc40c3872109022e3428a8d16805f23947d88481030e02c2007c29704ce012c007802f1a4e202c02385010a3a26cc7d84047808e099c0e4838f00bf039c120402f8022003c13381c1022e06fc0d381ab0352062c15b86e1005e0dbc05585590bbe183402f81eb2ad20b4c067950e80bf017c1de8394815719fc042c4110d9100be30380f8801f006c133811706420acc15686e3001e00444bb86f9010a06ac0e08495020200bc26e88b1078a0b6410380e725d629940a680dd073100be13382b3055a021408b80110382040424a86e3001e25dc37c832101561a7405793bd01ce081c01780fc8157099c24a81c10356045c37c820701561cbc33e92eb01fb29940a6839904f2037605e857b1f96424a055c01b093e0ef445840858dc6099c1568117001e0044159829726fa08841128085278a03740e183c5070a0de41c680aa81bb039c07e8067071e262406e40fd8392099a023c0fd04cd003e3718267022e1b2c023868d09ae0ce49be81610356003a023c11704ce0acc37182ad052e011c19c937d02c2070424a869d03e639bc5e2940125c652240f841f3822e1b8c365810128ee08d40f980bd01ce0eaa11ac1010caa4cdc9758235017a0eae06e904d0af6413a11ad0a12146426c2bd843883e70c8410380e72142428c849802f0af627b2023c68f022e0bfc37186cb04ce0acc023947729121ad2023c1170dc61b2c33d868f05ce012c13381030566384c156829700361a741108167033e011c2eb87cb06b607cc1e8808d09c208d468984511aa9011e13381170442125437186cb0566384c15683b3022e04241338221035617b434e80af0d1e19ec00d80e70b8652241ad83ab008e0fe21f5cd09045e3452163c63704720bc416343e78d9a20cc33743a98c6e1ccc50b4145828a3ada1d3c12128c90e9637e8faa873f2224409439da47e081413343938b32001c2e2437f89b632821bec37d279105660ac876304210dee28e858286db0b143cd43698d221a2c1bf436781ce0a2a1b2c5c104990d6638b93b084bf097c16e4357a3722c2c1ab838720d50d5e1ab9289070a26821abd23306ae4a2c1ac83730a1e49f21acc357251614040339283072a202499f43578a8e26841df928a85cb00ec172433ba1d61bd470a426384c60b72176c4d1039d08ee11d85d31a790b6e17c84ec85a30b6c0f8428b85160e0c89d428b8516439214ac6850d950a2e1f8913485131704142d32f04fb039c16e426799023d2c78686e51906045c1338c730676557c2f988170c12058411b82e705a21a740258c7503a2488a133cf4b1e1a2d94372811704e229bc13e8c7d0bbe1184133864911f1099e1388b6514de099c63f8c830db6012c1b8845f1a8909f66418f4b16ca060c07a85d9050a1df41388a6f0b5609f463a823725c623e2142c6db28cd099e64186db1e1a2d9413385e1058231ca133cf4b1e1a1b9408b933d130231d4643905b009509362da82dc849718f469f4235800611a49138d14800711a400142278c0e04242dc85bb0d7d077e0ef857c83970a645bd409981ee02620dcc6790d0611820d0c1770552044a0cdc58d033e27a20c6c941271906265fc8bef155237ac5fb4163830e05e45ae41318c660032097d4d10b2e1962002c00515b904065778add000a2baa076c2050c75032601990408163062457040ab961a02ac854905523aa47d48ef80bd1f7102ae1f8907b257e2a2c2c492a2811316ec2dc86bf123501fe630885280cb099ca86403fa6c6056a01cc03917da0bbc654403985ea04c2005d25f1121001e01f8089000e02ac0c640078b32001ca458089007e1a1433d810900160a84141845d05fe0ada005c00902121664003948b00160a0c113400b8d1a002c2ff8599000e066c3478685094e0224a90824b2676065c15e82cd05fe00944dd82b700c9001e055803f0d1e1a1433d8007102e1d4c99d8a6b0b1d001e34686850b76066c2cc867b0d1e00fc04480ab00721afc08081170162039c176807f000e037c63d407f8b320da4347803f0d1a16ec0cd867b011202ac01c86bf016203b46cd81010c3e002ca9083eb019100e62cc807f0c2e002401c40078496008499d823527f2066c1ca80070972068442c854481571a3405540df8b861784158807f0801022634680ab06021a3cab5868d0016022410040b181be4ccc0588423080904062cc82cd1efe009423140d7a5760fc48f840c99cba0f4201fc68d001600fc05580e7071e011a032c3ab0c5900fe055800b0b321a3c1e8803f093e01941258197004a0eaa032c03f09a6) (ReplayFast.packedGroup 6 0xf9e1f3832103da0fac173816d0db60484258887f08b20fb413c8c9e87db0c840f682e7053603d411c828b016e0acc885819719a50fae6d4829b05160acc65643e7855e10c448f43e1864207b40b68b2f156a1b6c1f38b3508d6039c1f0803715ca0bf415f8b1287cf2b9420f8acc87c30bec55a4353a86e09521a4c0e7077505b60d4803f02da380c1a48e4306a639147c88e3d055a2f4406c8dc086a70d4c1a4c16d1c06316420f826f1c8a38f417e905b1bc505b61a4816d07ce390a0b6cbd102da38cc1758c5882db0f9c0b683538caa200413ec5c104f905b61f38e4307d61e3c36c8bd106220c845988c5902f2295452c8e4506ce004407382b705ea0f842bb83011bc604849e0814f011e024407880f30dd21e7440883530aa205b48ae43e787ce39141b38bd118b20ac40738dc105ea05ec01b83011bc50f9e32a83e71c790fae36c922118b10f9e72282f71ead0f8e0c384b286930a945e84329869251b20a2c145095509e628e82b3126105ee09082a502f60bd407a82390a560ca434f86a112fe09e21f0c0a71c410f4e5548ad308d62b621b2c65506c90eee17d80368757040c3cf896a874f1b84289885e874b0c049d5437b874a09f2183c6e5060d0de607a81ac835306a4674837905f62fe21bccb730352335c1b587f90f3252fc6618c83108632cc1a5c2fd0aed06a65b98cd717f206a4661866519d106a66788379069605745fc8b7315aa15dc1778c831966125c9d58c97062e02940d485f3194a4cec07a829b07a6539467141a981ce2dcc0c5900d03520a2a1bcc30319050d2e6788bf919ae33a423486e316e60cdc14b81a903160abc9138ca483530a5c6788bf919ae33a42348b7315aa05fc4ac89550dae121c2789479037e03c40358c830026157c3d3881901ce15444d981a91d6645720d8c015003e06c4396406580ca171a186c5670db6525a032c065157508a697b8d7304522c5a125c6710dc64d220bbc57b04b5044e2648db480bb16b431a85d107cd00fe5c581771a8e354c0c1803f0dae4abc69f403f82ee351c5c58d5301ee356418686e5009601746ad803f1a420bfc089845908e234fc6a681230fb2383c3f887ed0fb61f8404c41138c92012c0bb8d470d2e16e469f80e710aa0ffc3e88d4c807f012c0908313061a05dc6a38b8b1aa6060c07b82ef04961c84089829b1a2a320c3e08aed1a0234fc0528469007e050a125cd5900960bbc125869f061a1e1413c87c90cee3452125c04b0496354a15fc18327ea4d943fe405d9ab2012c1868b8b1aa63adc23587ef26c61ff469081771a8e2e2c75b87ef26c61fb49b487f10e4211ac372818301ee096c4c8898d04120bec15f94a70222051c6a694370536054c08f80310ca6345464188170f8214742b190b915da340410885a704aa149c02e430d861a354a0bbc17717150986218933482ef039c12d817705523564218911882ef012c6a98d3f0cca34bc1b381770566320a0bbc3670096354c69f86651a5e05dc6ac842f0b662d1468a82ad1905096e6a982671a7e09841a5825b061a1b9443a94d905ce2bb40ba8b8b0096147427c8d4701ee0dbe25280bd235a051a1b6d04d017a4282186cd2f1ed60c3212dc2970566096c697434b9a7e09841338d59085e0d2c14b825b1a5e0ab45c58d150b661ffa1a5cd5917160ce61548366861b096c69f826188d2012a12dc8071fa107ae12d82dd04c207aa183c7690c550a36154818a82e305c42388ac102e210d40258c8102fa24ac497826708b2321c3688eb70fda1fbc3f987bf26c620ac98082fb286e31ec21e85b502861a9c14693a102a6047c04880c318f20f5c73583a300a21bc212ac58d1b6e08420b8cac11902116464193f30ff21e641e1817118ee288c2d4417188b231fc2398c8118f6320c9f987ef26c6012c091817d02821fb43f087bf0fe21f6c1338b65013205c405a8c7904aa50841f1830708910956025808f0122320c4958c7904aa08d43aa4171894a055c427409982e21a9404c430782fa1a7c31f844127ea31d43f889770faa169c20942d38a4e548c33a881085a30db44b7427fa99240fc2434191832209fa139c0d504e615f2167ce3d1c3e54cc70041a9870645e2016c02d0352206a017c6e1005d09e617783a684130bec104425f85620dea01ac035177d091612f8244815f0c3405740c9800e14a201dc03b01910066012801883e3059c0f8425584ce251211ac3410bc904d609a830683a715e40e941f7852e13120f9c6e1077506660cc83fc83e3057416741eb84aa438a0e1d17d22b610248b7418b99d632140f58cf3038607ac0c582fd12ba257c0f5890103e2326456b80dd19dd07c60f58999031507ae0fb8cc503d632140f9830103e239c41fd8bfb05ea4f420f8c1eb190a33bc56b830117f6257c4ae8c990e2e07c49f941f795ae07ac64283010c9233bc4af895d1332326438b93f308b255ba0f9c8e324d507c62348cd883d72fec0be8cd908d232d46778ad707c24fca0e1ccb5108633620dfc7f10fde1c849b1811302a205020d7c4691cae1894242418b99de33cc6628bfb19d6518456b414b9d860be4a41806c81fb097432f40dd8e2e4fca067cb61054a312a050cac7195208bc65940739c7a08bc700402f8b7606ba007c0731da900160078267055a0acc050802f216e00141168b79018f))))) (q (q (q (ReplayFast.packedGroup 6 0x234c13389990dca19849ad86f902c2089439592fd03d5086e1a3821b0df10936126802a879325bc1e3c2bb06cd0cde02981a900f215ec0228205066e473c3af87470f4a0f0445e91ce874706a41d183c101ae0ec68fd857b23f10e8e1e083f107ee035e1c680d682930c5c052814885cb0e8c41d8b0f05ca2d1c5a086d70ba253bc2fd43a38e4e2c3c1728aa701ea268c55f42e5853a2d1a068ced928d6034207ed15921e603f41454217842e1b1a01dc2e5007643a21a1c257224d08ae80c83428037006c1154075803601d2183c01b060d00b600d802c8497006c125418d80360632113c01b044d022600d8088805f006c017439f8036115a1cec01b120d0e6e00d88948727006c3ee437980361ef21bac01b0f0d0d8e00d877e8683006c3b4433d803619c2189c01b09710c3e2d6849882ab0c4c0aa412780ca1a6c0934045867a41b402283bf20ed0116834834100f215ec25e833d20da0d8c81783bd075a41cc83785250dd62044992830f20e2011401b436386c60f048364363a0a60d0403c9069078e41dc75a87450dde0ecc864906e86830e14836833d87e2414a19bc4c3097a473a09cc13928b50cb62368146862b0c541bc42f1902a07b414d8db085c70b8c3f34095812a0efc8e74095870e414c1c280790782429c1b991c51012468203cd1cd065a48fc1d69299012a0e1c83a807924f2004495088492399025604a90c280f301e419b91b680f301e41ce809587820bc49484079866e0f1c8e683bf2522133c83a90c31de21d1c38783b1253201e404a923e866f47341c3832d87e24a42188c1dd0e9d0bc61f891cc859f2dfc69894d31a110b0e26d839282b30c5c0ac422b8c0e184c26d81b90d963b3c7a384b88227133408941e3845608040f1884481e703c407986f6816f03d405b41558242055213cc1290fde20ac3f8883505520bc42d784e90af6156a05bc2ef016d09d61848275006d09ce15884ea84cb55ec88842438f361b0481084f703ed08a621f842a83f70c041e441db93760a6c48d8d0883af262488c41938a0e2a246bc40d1897a034428d40518a4a13941a084bd0e7e01441a093250dd2064c2fa83a2836b124c0da41c3a81252549f941a585ee2dda0cdc0a5045a213a03ac473075e01d20a9c0650bfa054c70a84650b6638444d9828b002238447f7846928f245fc28787d282a7054c03287d71c21054e032815308d238420a9c38d02a6069476a855f0bde45fc8be857b073e15420a9c5b506ca195476a8e110bfa05142b5846706d6210c3e9917507b61fe4093834f071a1e640e194bf00a60f6ca78917f0af610c4705414588ce16d48d8836a827f05f40a24127845235b432082291bad033e02982668193077449940c590ea031406480e70c420abc2fc933b11060062064c06710e9031643a80110c2e137c06480c50566099c045870503ad032643a80110c2e137c06288750566099c13940c5818a039c43a86170c420abc2fc933b08160062062c87500223cc205ac011040902ce05982a9019d01f61c2838d00fa027607381fa80fb0e3407390f080e72d9c7718a8e80cf0e34033861709a652ec07389c480cf185c2e08617071a1a1403380e704861d72033c61700ce0c0c2e040678c2e134c06482b705760704033809b013a006c32e86b30d761b0407540678c2e0aec0e080c5056e134c064908701ce00449e3861709a617041c283cf14e6203c32688fd0cb9015e00c8e011a7205b400c8e010dba2cbc0398bcf054a0cb43cb878d0f1e06141888a4f14a217bc02b80f7059e387c2b382c31eda029c2de875507ae0d8c25e80790062053c79c8805264a1ba409383a280af05b400c8e010dba2cbc039832d0f2e1e342f782cf1c3e0b0c2de8755097a0e6a00cc3e1064207b41d5816d04f2006402b8c5317e24ec43f693690fe21dec36d832103da0acc03e8c2b0536419ca7380670169015e19081ed07560f8413c801901ce015a05ac19f083901f63e089e9082e067c2b4822d0b19015e0b686db064207b402b82970566008c668405780ae0a2c36d832103da17bc9d887f10fde1fcc3909363260202d4668829b01ee327c088806b027e02f403e413f81720a3c1338cdb060617ca05ac15302ae044405a813f108e0b9c177845908be32b442a8cd280af0c840f685ef00ae105c13787c10c524ec43f887ef0e424d8c088806b00fa0b9c05e905d027e04841f5899905fe350a03ed119071a0ddc1c1911d22261d6c888405785161b6c19081ed0bde0c5c2b4822d014a09943b288250b1a4e0c0cd858500fa149c25e84e7066e015c08f812103b6142c98d8756866f0a6c6de419b867a08b42b486e50b1a067c162887102be0cdc0cd8392867b1474330419b8a320dd4a42401981ce0c840f6816d07da0a2c14d8cd51b7e1f0420b85e30ad2066c0738c57064207b41f6828b19aa0a6c6df87c1082e029418b85e11c6203dc372876502aa04840918de11c6a006499e851d0cc25574a1c833d0a763d1c2b9427987ce09e466a43ed856633521f3c3e707da09bc5f843ed87ce039c1f0816d07de0fd420b83ed083e157c1fc43fb88b218721fcc03705de32b44a489470c3a116406e43f587de0f9c1fa826f18f50fd6073841f13321a6c65643ef87ce039c13783bb19b50f9e1f083e705fa0fb613c8c7a87cf039c1f3827917e1) (ReplayFast.packedGroup 6 0xd9a055c25b045a08bc13393b10fe21c840558b8719fa34ac3e085151a2102ae12d93b10fde4d8c3f687e10fe21f6c0258469045e099c0088123015651ec76a80470132287c69480bd08621b1416740ab84b61b6c02582e710fd0176029825b01c208b406b826700be00442a3810705da046c11d80ab0866468c24d82e700ba42dc67e8d05030e3c2202ec05313ee466c47382670022151c36286b9033e04bc6ab8d551a9612fc02e8d12825f061c0978135202a34447848d18826b353c7848d5c825f2e3c7848b868157014c133801105da096c1178431083a04bc26c81a702c2536440585fd11ca34a469280ab1a5616942b385d90bcd04be029825b045a00442a38ed5216e33f46828875030e0b9c784411b80a6466c4fb82670022041c17683130a6e017c1bc811b08620f0c816411b80a6468c1bd4107871e017a070c05f071e014c5758a910306096c36d80d7022e099c00882ed009611a470787ef26c6038408382e701f21adc5744107802251ec073803715c20c8c14540f98c8e004417682e70d0e1a440a181cd02360e6c22985370b360c4a070c0d700be014c12d8aeb0db62a440258e0f0fde20ac2a385611d7a2bc429b84b515be03845748933269e50e41738403094610c457740e181ae017c029825b15d61b6c70787ef10561fb43f085471dba3f3c3358ae705ce169c218849a81af014c12d82670022349c5728d3d003208b46a084170f8234344ee87c480bf0efc02f40cf873e11ca05dc639054a1c4204ac095238502de0d5824906261b1c10b816702d603841ff864f112d02861f8915a8107181407385bb0b7218642d38383071e0e3437086550b3e19e41b481b9017e028422380828143041c72f8521078a0e2c76a8a2904ca447a041c023223e447481c911106c243ea012c5df14c20d8c218816527321154097401781ce099c017802503ba162c0d4801703ea07e4011914f0af6020c03c401784ce014c0128267005e0774011801701074ccc9f5851f071a56341c2888303aa32b466d8bf1027e335200bc0250106002400b408384ce00bc0ee81d10e022b4a00bc02504ce00bc0ee81b30352162c05080e7002e0e84011818b05520a2a00bc01704ce00bc01281dd01ce06a40e8858b266608dc011818b052e0cbc198821b05020e8405b80bb0e3e033c06b80831e2a0ddca7b40d799623ed45f540838046062c13c808319b9033e5fe89fb19d902ee1ae8a72816f00845088284814301e4022857b017a4312012c2670352014c10083c1078a075406b801f87ee0fc41d8401784ce014c0178267003e19340128017047a026c319402f805e4bc4aa08023147602840d4822d0ad213cc0678011052e099c55480b715b24e040ae848b1e3653cc3f887ed02ae1dd49b480e7006e0bbc05d94eb12ee0e940e885a7046e52ec10a826b09760f9205bca3b016e5502067c0a1019e08b40d440cf804627c4067954115521de451d40cf819e099c56c8f911591033e19092f0816f008c3bc89f081433254561802f0046062c9788a3b02521fc439082a9030e2f9c0738325022a0b5c1458037017a004417781bf07f602ea044c6cd061d01f661080759086105a017c02304ce4bc418182888047099c01192f10dca00bc03a8f91066a0b5c17e954120b602ea03ac02325e228ec15785cb01ea0a5c01781a92a821b6c9538018805f008c52081a8805716543288312804700ac011805e805700ac01782671332008c00480e7007606a431086190cc20c8400882d9052e081c00c82dd0c8a16d48d982630e8a00dc3b6830304622ddc6538cb7016e2ff2017d4bd035200ac14b84312ab625ec03a402387060dcc0d4802b005e0abcaad86db297a0a5c741802300e900be1c2802e80eb32f41178ace805f00bc1c183730056004407381a904ce002423a8a5b077a07541da402f856a00ae1b3802b297a03e40f5879b054a02240b98cc115920c945f6402b805601f4372935b02c20ddc6cd948528ad00ae07c800903d601f4133802f03ee1814308844510d215bc1ce821f037606c406780e700562664aaf81d5266629cc3198075074500ae07c81eb03ee18143088869088a15bca5e802b00fa0e740b9828b06120a944218145086232f405083db07ba04d465f41bb84ce014c03e80f903d607dc302861110d211142b7802f037606a497e821f073a18cc1e2864507e207548ac421f81f207ac0fb8445005e0efc1e0863283ef01f41338053035204160738988805f00240f5807d04ce203c0178d9b044208940b3816102d617a408284db07290416183879b06ad00be133880f03d603e4308802f03ee266419a89e90032039c0ea82e707420414218828b16720a6c4938b6906de2fa20fbc26703d652f41b38c9d05a207dc30d816b0b320c4410f40f98d621af407c822502c205ac9ad82d106cd03e607c81eb0b2a01f42d3820704ce3a8407383371332093219bc1a90c5e52f40b9802b05161914184825d1df50c264f1828a849b16540d485c509b63a8400480e7007609d412681d5078a0e8a126c3210b2a00242e286450976136c8d987470e8a1e943b6823106da15ec748915c836729741338309066d03e603e86bd0d7607ac1338f9101f216ec41f80e7297a06cc64e828a83d707ac03e83470b0605cc07381eb04990d1e07381eb0f360a2a0f5c07d0f5e)) (q (ReplayFast.packedGroup 6 0x1c201ec047006a1b8434c80e7005a00d401291190046073c1138070805b0e3c016803d0722366a01ec035005a16e42dd80bf004a039c01e8071a23201960a98eb8807b0acc004402d8dc200f4016861f0e12192437c80e70cf6271201ec6e106ea03aa016c009006a011c2dc85bb080251d42f089bd271a1b84032803d00b2071c737802d0fd6039c18080b680cb039c01a80470b7216ec058838707a24efc100804703ae00fa01ac0350d1e15da02fd11f22223d3c88a4035806a038c02f8065010616e42dd80ad0756009405f84590b4e1954025841f17ee2fbc0d4807103120c3436d85750fa5020e0718065015a017c01a83ab004a158c34784590b4e17bc04c8083090a1fc43ea80a9082902b6011841f022d020e0328083007e107c0d4408380be038c01a806505de0264347822d015a02e406d80831cbe031468f841f1961036e651841f1a2502e614d8688815b029418b83ab01c6158c347871d0e464da498082110b1a03040e8819f026e0314041814f01ea36aa04cc3ab0b7216ec05f809919fe107c64a40998b7216ec05f868f08b212143f887210a2a17cc67a841f1911020e157889d0589019602f8035075600942dc85bb01c602fc2b1868f08b2169c2f7865500ca0bd41778083090a1fc43f687210fb61f543df87e10a2a105420983db015a360c6b68d611af2070c3aa839706be50e478a8d7f013235f2056c3db090a1fb43df80e7014a02a41168127160637e41ec946f06be0e5c78a94391c1502a60528317090a1fcc98087ed26d2163410880b9018607440468091026e3f0c0a78c6b021a00fc0968366810716ec2dc80e30caa169c01284590ac602fc01a805f00ca0bd41d5868f0cd238444e88d810106079c389871526d24d8c108814103a2188a041c6550b4e009422c80e30ac616ec2dc80bf006a017c03282f513a2039c09b847100fe02a42e7808304c23822041c4711c1a00941ee808322d502a605f8d81062e19a41d58367062a06b430c8db301ee037c99a8cbc80cb0eac03280a9188e30843348c6505d20a9436e8e671dca37c432b806b261d02a603284850fe21fb43f987d50f7e4c0420a80a9188231240c98a0d0aea520202fc0350b7216ec07180bf0ac6116401285a701b6017c5598ab900ca02a615280a880bf0eac17a8b23164a144457b8b1b0db6121416080ad0fe21fb45828e6b0faa1efc1af841307ae0f6c1cb94391e2a017c59040db81b62b8c20f8aca81b700d4347845901b6040c17780fe82072b7c20f8ac681b700d41d585b90b76038c05f86790d161a3c22c80c50a7a036c4b240ff87562ae424287f10e4214542f98aae81b7036c20f82b306ce4e9c2bf815f020d036e0e8802301b62cf41948afc81b7008c0e880db28da2b0a06dc7650fea3f6456940c58cf21a3c2dc80db05be4e7c11f82af02ba266a01ac5b90b76038c05f856308b200942d38655006a2a345498a9b15460bd417780ad15322a4420f80231542040c24286db1eba1fb43e993690f7e51b42e683d6806b16e42dd80e3017e158c22c85ef006a2d745af8b4d16aa061c36d819b0f723b8c052822d01fd00d62dc85bb01c602fc34782ef006a2f2446588cd172e2ecc1ac8bca806b05e4177802505ea16e42dd80e301ce02fc2b1868b0d1e11642d38655014e042c5e18b9d17b200fc0628485083e1fc43f687f300461f549b487bf26021054a3693f707ae030c2e680352305042e0bc82ef05ea16e42dd80e3017e1a3c22c80e902162de420f8b668217116434785b90b76038c05f82f502f20bbc07485630bde042c5c4841f16e1042e11680a702f21b6ca8b819b0f7203fe7ae8e6b097a024a074cbc115322e5446188c717621b6c0ab40e38d1e19e438480e30dc20cd2071c5bb0cf21b842228709102e1a3c071880705d20bd40b28c2905320d5a071c6790e12111437088170b761a3c07184610bba16e428480e706ce094489540e38b7619e437084610682177c40b868f004a16e416480db03a2150c0f494cd1daa012c67c85a515c21e846848d291a56029407f812302b605643f18f9a804b04fc37080250032205c178813f004a11143848356804b16ec2dc8047027e1b8408584590d32006405f90eb00ae038c2dc85bb02da015c0858459003202fc20b80470caa2c744cb8df501d250243aa839706be0094193410b803216e42dd80bf21d605b420b85630bde195408585fd00ae4f442d880e92a2e39fc6fa94090eaa12f42928f392896154a085c5b90b7605b405f841700320b9c0858ab5121624346218185026a1b7462b81578e2e4fd2085c2e7003216e42dd80bf02da105c17a8a190216286c58e815700ad059640b8461063607941a041578e2e215a09fc649003204fc09a810a827f19ec2bb413585d20bd461b412f8dae09fa096c0110405046e023824a80bb01744bb41078bba09ca07cc02324d50036006802e80e300bc038401380d6004a070c2f30751035e0be81ae817b00443b940ab825a02e202fc3dd163d017600883691099011e02980110a8e017c0238351119d011e02f80530022099c08b825b01ae0384117822d00ba012c08180bd276211a405587ef26c6041c07c8046820f096c9d887ef26c602ac323804b08d208bc08b826701f2045c00881db06cd03e6008947b071e03e205ecd2d19fe2e243e08d130536) (q (ReplayFast.packedGroup 6 0x1ac36f8129055612dc3fc87992442308a063c05f0292042c6c380bd1b49017e085805f018e2e8206cd129082d031e0a4810b00be061c02e81290fe20ce415683811ad5017e02f805d01b20aa41b382ad018d03665bc805f80be01ae0a08b4c80bf017433689370dae05240c3810b008e03640a9841701ce359c001c5b308d251e400187d300d6446c1d7834f00bd036606c8c1682a71b5c02380f5168a13c42d384591dfd05260858aff1602105c0a48af722822ab20a4c5b315fa1b5402e8adb029219b45798b4500b505260be8aac828301c420b410b8216105a09fc5f9267603f2089c119082d03ce01a82e713ae105a04bd353082d017664a802f00ba005c079818b110a2d9a02ec41716ce2b0c0d481870db62f9c23493f50fde4d8c3f88835008e31c4073824f19160bf41dd8c9b006a187402e818b051a11c42d3807f09e24abc04b80ef1926172411440f38226005c5f38417005e0b6c2348c9b01e64f42089cc7101d6326c0178be705b6005c638905b19160bf41a440f98a3a008c0738a25004a0e3428b95470aa9032e5be82f3171d032608991b28163008c1e440a38c66072202ac0cb02d900e601a82e7004a1b841068d2b060237fc05893d6802f330400b8039002e0b9c0238c7700aa07fa00bcc77002e011c0ff8055195206a45648bed02423f54a07808d0a7101560e88c77159206a40ee812d1919005e0d48ac9030e03e449f8943027e0c045f68cc70b5e0154235877929f2152c09c8cbf0c6232e40e180a3005e005c064413f995203e45f6812127b232ea07cc18b027e03e466386e1004a011c10640f983522b2466086cf027e10d407c8bed1d6e11ac3f687f30f7e4c044108cb90386535c379875529020edc2a587b526363ce209fcb6d0352330465f86db00c21fbc9b18bed16da062c10486b701e6331a07dc1350b0a12f407d84e30a1504d63558565032104b62b693b0824f1c945bf410d85fe00d2085c0e706c90426078823481fb299c1318036817717041bd405b81762a8454e8aa315321b7402d8a9f151a20a43f79363041d02ee5488aa100b62a7c54e80bb154e18d455186cf151a048c3cf83e8817703ac07e405b95222a8402d8aa7017604245468a991d720b6a084c05b154e2a3407382fb20b600dc17e8a9680b72a84023864700b62a740598aa481772a7405d8aa70c8e011c02d80fd954a02cc55040bb95422a3405d82db01fa2a6205dc0fd01762a6207eca8d1332416c54b40bb951a0c8484094bd164e17c405d40e991060ef420540b38b6617bc059827c817b0a9c25b40b380e217bc05e845908b62a345af8b5b0c8e03a45a980b3096d03a6ab7804a817b17bc2d980710dae120c3f887d5082620d408483db01ce2d3c214843316b245d41ee847116b501c6234817d0c961fbc9b18faf0b661fc441a81090dae1f4c19f85ef01ce0b742e0827b017a01c408540bd82fa2a545d18bab116a2e9417f8b7b02ae26645c840718bde16cc07382dd0b8211a413d8071178600fc33681a880e316cc23486d702fa1f4c1a7833f0bde039c16e85c104f6011c0388b7f05fe187454888a902e2055c3e08b7880e30af4180810d01d201c405e83c501f904361808f8482172df45d88ba30cda2daa084c29d063d041e11685690eca20942c68587033e14040e340ff862e4ec477187f10fda074c41a930c8147152407f86db0e7a1cec38387bb020e52d41f180a31ec5041e9f987f326021fb43df818701221fec3aa956126d901060128040820703ac02540ff8a06159484440038db6464c00140f7804a0832079c2e7006903ae181803481c7019487540df8ad208b4235951681b70e3c87886ed0109033e0678dad185e373482d8dc4819f0a6c5af8be117b2416c5dc40c58af60266062854e812f0aa49864083a6d21e0403bc0970ab9013636d88290fe6208498087ed0f024da43fc812308be061c18b8569014a05242ae93830632066ca519517009a139c03b8091097a026404140cb85ba0d940658e54818b124c20d40bf800e3a32016c205005a00140738244800b001400740b982620a5205bc0e7223d02c6090894a815b0ee406740a9814e02946c68669110a2e5a042c38f06ad01ee2b480a5062e061c803801d0a0e3b8c05587ed0ff201a40359369270616342938077013201ec042820a8133063c0a78f4d01e61d42042c0a50109025e0278082810b048408e82548107149c03b803100de4eec37f8703263e1cfc04b81ef09a901c618081fc80b700943708f88807b0094370869306ea07ca01ac025007a004401a82b1010900f601a8025008e0e9a01ac023004a00b6073857c804b1b8401a8025008e00b41ba8698805b009403386030b7216ec0038109017e00b401e80e700e100f628e8024805b0094033838d005a3e4428e805a804b00b401a8025007a020c0128035007a011c30e948501ce0acc01181df004a0acc011802d007a521407386e10bde19ec11381b72072438488e90fb006611fa041d38d2ade0a8201ec025007a1d9c30c8874807b009401a8047095e039c30c80ad000e0a2c870825322150096023802d004a18640e780e7006a16e42dd86e1007a1a642228007017e01c6121828a807b00b40128619039e008c33d864900720b82012c0e7004a008c88c40258b7600f419e802d01ce00d401281c90356) (ReplayFast.packedGroup 6 0x31d2027c30312c101360d486db009a0c0c025863d18f5013615e81a90db6011c00e803503160a34073803705de0dc45548bf103fe46d4a7985b303a21fc43f6815105ba20d43c085d511921a9416582570c8900765b8801d03162d240388b6e803b013400e8b65133203ac1d0404d802e0134173804f006a0692027c18b002e2dc402d80bd03510136a5e801712462dc201cd3b10fea041a00ec04f003a009c01f805b045a1b8c0238b89115222b401c8b8d020603dc0268b868073016c01f8b89115a22a401c804b08d22e0a01cc569045a1b0c01c87b8809f009c00e806b05ce00fc02d8b89171e012c36d822d08d61224027406b803a00fc013805b045a012c5c48b8f115222b436d846b01ba013c0658488809f15a405286c303361ee49f9854900621fb49b4855d0422013c9c98f0f00dd017e0ea8156807b07549f94039814a15a49f9951703361fb425e850326d21e0403b9382803b009c02d80a5007200bc0d48b71114622942b4879f007a03ac0c5807327620074055812d1eba12f428180830fd900f601c803d05fa0e8201ec039004e06a402d8b71114a228c468897901ba0e8201cc0270072017c01e8539004e00e402f804700b608b405b832105ce0bf4035807500fa2d8c5aa8b510a9618dc043846703d9021e1168569014a1ee4a8b819b29ea04e4049407d8db601f45de812127ae07b203ec05b045a15a405285491d6e11ac82d87ed0fde1ee40cd88bb117e4da49b1808f01220d4a03ac06b00b608b42b480a5062e2f745ae8bb70d9e18dc09080750aba067c03e87890f06055409280ef0b9209dc5d482ad052501f616394ed175208dc156858080eb048431b87650ec21d8c0aa8783027a03bc16394ed0b922ea411b82ad052101ae0b1805a807b016c03582fd02c6023402d822d014a0c840608713078a0f049b48c350aba067c0e282ad056625b401e8e3880d7023402d822d008e09bc0ff81d127061d9438c831917ba2f6c5ae85af05f61704921405f80722f645f086d10f3e0c8402f826f05fa2d7c5dc811903d9017e190805e80730c84075803900bf2f645ef803d816607b201cc047060607fc0e8802700b64e0c3b28719045a25f40ba80a5018202347814027804e01f403582e7007a33e401c8d85010e0c0460d80d901ad00e6013803d0072361c03e806b00ea306c75b87ef10561fc43ea87750e420b9c5ca828f08d60af420b805d8b6a051448785150c0210543188096807301f4013803d1b061b6c03582e7008e306c43f8038807b01ac01e82ff05fa341402e806b007a0bf45bc405d807a01ac17e82bd00be017415982e700fa0eac20b80a98da2119c1b585b5028a243c073828b0fe21fbc9bf87d305361dd49b18631012e051c02540979e2e0fc43ce826d0ee22442035c05d00d6042c137807d00d6025c0138b95004e02341478c1a812f01ac0858047004e04541028cf880d701f401380971b0e00d4035409780ba09bc02fc05f00fb011c013805d1b3a360401e807d01e6043c08989770daa2e6c2d38c2113ce04446b2407d99fe025c20b80271b022bec02e807d04de2e6c156811302fe10646b24097804e360401e82fd19fd01f60138d81007a0bf4a3d8c2106923682013c07d064203d4708802700fa03d4610402780fa025c07d80f502260bac4e18afb054a031c1a687970f1a1c640c086dd064202a46c58a69004e079c7bc81090ea9025e03e80fb012e044a084c08f01220422089c0f51b3d043e0438da081f701f45cd80f580d6021a03ec0f5006a043c07d807c821f03d401a8da105ee15da07dc0c707be12dc17b82a5174101f607a803515f62c0403e805a81eb03d40898afa81eb044c02e80f51aca0ac45cd82a506cd03d608981410252105c17385ef1842270c4e380c70dba08bc195879510421e5c39887930ef61c840c28b9b065a052c14f80f5021e023c048811d00d2004c09a86f7101a307c3a880fa8283011c02e802519fe097c0fd8d65173630840bd80d682533684089c2e7018e0f7c20b8aad0cca016a063c417173a36743328c2280fb538c20b4075807a035c03a8d8705d201d401e8d871b4a0f7c580407580ea035a01ec0d7007a01f2043c0c7010d01f603e8ba11736416c5a6407d97362de4075805e807b01f401e8da100fa00f407980d700ba011c6cf8cff0cda0c0c6b281ff047230840e88fe305de537c7dd40f380ba368420f8cfe807b01f402f803d00ba369420f803e807b00f402fc05f00d6021a01ec6db008e035c02e82b301e600f422c82bf020503ce03e80d701e61fbc9b18417184e11a43fe40f3a7622c0203ec0d7075603cc03e4111855a0ce2079c0d701e61b3c08940f39b3a1b44611863d082d035e6b980d71aea2bd46b8805f017a35b206bc0f301ae35da079cc1900ba03cc20f8cf681e735b46b98af501e635c206bcc191ae2035c57a8d73030e011c4d489a508d6215c3f887ef0e424d8c5c994a7286e0a3c0a880e702220c9400980b722361e9c1de8f1722210456137805c81af0bec60c40878216369a035c05d00d6021c49b805f0cda340a035c06b0292061c0a086d700be360c4d589af172a04a43f887211836068408a80f1082e16cc4d9846901ae14143e980130f4e20ba0a0cda30db601ac6c28b9f00ba340c33682c11ad101ae0358c25173e199420b406b8292)))) (q (q (ReplayFast.packedGroup 6 0x3b540349038802f0f0402b805d003a14040e480110402005c5e681ab0432066415b4017803a4bac3e3874326361d1437787410ee2015c02e803d0a0207242618011005a01a4022903900a215ec3758591019a4114aa282bd032a09c4a9b9555002d01a600e92eb0f8e1d0c98d805700ba169c034837309860a5c199801100be458a034c5010022018614b801d06e60c72016c02d003a4bac3e387432636001c9168007225e017e2bd81b503390176003950e80af0e0c0738057003a039c01d87c70e8e1e9402e804f87e2013a02ec5a709860a5c199882f01ce0ddc8a94057800e04ea028c01d208d011600e904e806b0074826402d803a4122014c007003a011412b903a802f007482140078002001c0168029000e0e1400e81cf002e02d400287050af9005e00b8007070a00740e7885d124a0724198832f043a0bfc17e80ba805b136c1618034802f000400b80298782001a00bc017000e00a40038385003a073c0088017040a00fc01680790e0a15f42bd914e802f001c02882c30782005a028c705000d005e0038385003a073c0e4828100224bac0648741263e015c1828017057a00140284057800e0e1400e81cf03920a0400881e30402088c0f083f30942497c12c89cc80a302dc880951d212900a626d80348043487c0129476802f0b3412340078002001c0108017002200a4033801d179a548431380e7000a357c00e803b23661d1c3d2911d20723acc8884029800e00a4073838d026500a60148000806315ec0d440298042001c00e8bcd01ce04fc01440218002005c0038021002a039c00e81c900ce04fc2be8443006100562d18281085a00d407e80d32ac600541154035a97600d4aa34031855a0cea010c0e7002e001c010806700533ab42994021803a00ec00b80110392357c45c91b30e863ab498d911122a64574a16915a802f0004003801d039e0e34073801706ad001e0738001005200c40338051000e00740e485a10b82019c00e81c90a6200842d1859902de1c22018c0290b32001c00e80010062073a028c029017e0e3400e804d839e0002014c241009a00a400291fe805301341c6805100520a04197833105fa0872014c04d00520fc48888011052e0b9c02885a10b460f141d98879089e2cb40b68f5705c6007a014c3f1009a00441c4804f222200a402b805d21fe0704011837c80bb007444083e480af0e34014c04d0022444402885a30052220c16a816c80530a042d08029065e0cc410e82fd000900a61408011000a00a411180810e19014600e81c90001013e00e9040809b1bb4145401d81ce0e1c00e403d86fe0094459401d87e20072018c0f927e100761c79156802f097401b4003868600da000c03d003a00040018027005e0132001c003002e0004018803d17e226644218bea807b00045fb40318002012a009c999004d000e0018bfd0003000c0008013196e0bbc0018001002632dc09081a919da1b6c0ea84b08027000c0008ad9190e06a467686db12c6259c00e9165002e266417e805f004d000617d81a9003a00045608017159a000c1e9916515a61b3c70787ef26c6285c1a58ac68003005c001801d000232040de905b03524fcc3f7882b0fe21f543ba87210ef2062c045828f00ba0062000c01d002e000c000802303161de401789990046062c658895702420bcc0448cd4800306a4367801d22ca011c00b8003006200f401381d50026013c67089bf035245944a88635000202944a68973011e02441ea80510e52050a028c0a50ad20c5c9b487e1029e4e0c22580f10a5e0952000c0a50001013e052895122ca06a40278cb112ae000617983d505e602942b486cf00d201443b287891096000410992e902d101463988a16809f06a417e934f009e1d943988cd5137e01b2009c0a5129a254400e9165002e06a4091811d023e04846708cb105fa4d3c027876526d21c6440e80c10186528c048813700d2004c37487a70e823c5c7b88094807b007400b804722ca00c40018ccb014e07544cc8cb105e604848b2803d0316068c3e18677194500f64cc8cb122ca0382018c1a91d6e11ac82d87ed0fe61efc3f09301007a009c4cc80b71272152c65594b50de6070c3aa936d0062023c02884e5100a1de4285403d9d6e1fcc41093010fda4da423586cf0ad2037c0cd8319014a4e0ca518213097a139ca8e87570e9a4c6c7a6850b0546174407f4017803a005c00180b1007a33b45fb805703164d4c66a40578162000c00e803d19da005c5fb8ec30f2e1cc417c8c8113c20824670805701ce09d202bc78f26d21e4c3ba8ad30352013c499823704d216d402b403d802e0a9400b818103522c643cb87f5007a2b641b58acc809f07440ee9383004d000e00e8003002e0a941e38017054a06a436e91650046013c58c87970fea0182027c6e1008e03dc00b8bf719c2076402b4003800600748b28bf7190203ac18184f303163e449c0815f009e11c466a80e70b664abc01b82dd19ba0bbca0b8cb100fe08a2027cc810606011c30e8cb101ce1a6a026c1a9155223bc475807a800706a436d801d22ca011c32a804d009e00d40c5828d00d62fac56380e7000632b2035c04d009e011c03581ff03a2007401a818b2702057ca3d82b9051a45940d489990c3a25dc971802708b211c42d38283025a04bc6308229159d01ae02381710c3a) (q (ReplayFast.packedGroup 5 0x36005801300a6000415682b3001a005ca90801b071e271200dc00b0002005c029802b0566003429c83450b82006c0228d5f064200ec1aa87a70ede000c119401b8796136c19e8758802f002c029802b00020acc006853903fe0ab400985f900d207c412484a90942046c0568055032e04ac1e0801e801b0c0c2e0800300a9002e073800b00660e3c01d8053008a00d400d80030131002e073800b001a00ac0248022801b014c01b8383070e002c00081c9001a009426d85c50a6a005c02184750136039403140178016184c01284db0b8a1b2c0008053004e01741de8064801b0f0400081c90a6a014c00685a301d2019a006ca6507320534030880906e63032005c00d001601ac14b896f148e073a006c00b052e00344b78007175900360e380008017002c02980288017039c15d82b7005a005c019838f001601b40e485f900e2003414381b90b81005e00b802d00a600c40fa803500360074022850f05a6008424a803c8063005c016805300660e3c005806d0062421c0384067820a05b200bc053002e00de1e08204802f0aec15b802d006e00cc1c7806d0392005c037403783ea010c1e5835b00e2001c0334031815e29946e580c5073100b6073802a80530214014802d006e073c0184015840e0052013c0a3004d01c610380e2805f081c0174065840e0192037c20706750166103805880db027c013400380061912035c20708c901a6647802680cf25d401340618006424a02fc2071da90036103800c80bb081c8754057840e552a028c7c1004d013e0f48026808b000c874403d8006437201bc003237900d600190f68067000c878402d800646fa015c00321c100a6001919e8043000c81b401d8006437a00dc00321e9004634e8026800f069c01340038002007400181cf071a0e1404e400381ce0044003801b0006028200dc0670275004607383c10022000c1c29183223a42841c2803510920eb48b340178022186474680b90041000e001801101ce00ca001c0e70056039c1c18003066201741e0800309b6140400e89250392004488c800502623c0c2df40038022005c00d80e7000e007406a8839000600a401d80371d6a00f43a1857b263600b200dc3c1003500ce01b8033007900de12b8036807b001c897403380523b643a1931b000e035401988390af600b62868f5f01a1006e0738017003a140405a8011000e035441c8ed502ee045c076801b1f91005e073801700570044027801d00761f1c3a1931b0e8e1e94759911100be457200bc0e70782005c182805700ba136c00e85010392004401681ab005600f405187091f9100f628080110b4e0182016c017003a) (ReplayFast.packedGroup 4 0x44006805100620d5a006c0350086004400686cf00710036005800d05520d5a008c007006a010c3678655008e1b9443a94d90066000c0b0818d007e3adc3fa8107008a00bc0088461009e176c1c98104808b010c29a403f800e011402880e7007d011601a8043045a14d2021c351005b0014016403f8016003c14d828a807b0ce40064009804200240074007800e0002001c003061500ee00180a8800b000c00240378006040201ac003007d00ce001804a8063000c558402f8006045a015c003158100a60018ae4804f000c578402380062baa010c0031aad007e0018d18803b000c688401b80062bba00bc00316f900560018ade8027000c5c7400f8006344a006c0031aa9002e0018b88800f000c016800f0006002c003851d13760d5a005c38d000f000c016800f000600b402f81c7000e002c02380288017000c09382a50395002601285828007039c001838d0065000e073800d001600541c780030012004c3729485271a0162009c00d002a002c7c885c101b5000e0068015010a002c02980131f2200240288003019d0056026800d8016014c006802b002e07fc01782b3055a14e4001816d003600cca4485c1071e0f0402b81c9002a4b8a00dc16d00aa0f3409f4017805e0acc15682fd0606005c2e0822d00a9005e484836505c9))) (q (ReplayFast.packedGroup 2 0x1400486db007201440188366801300f40054005806a001c00486db056600cc0028039276201443f79363001a004c0868019049e005a006c0070dca0cd41738035000e1b6c372804705821adc00f80f70039002600382b3000a002c010802506ce0a6c0078009071a164a002c00d000a0112006c0070086) (q (ReplayFast.packedGroup 1 0x1c01982b3000a016c01186db008e01040868459057e0052001c007000a016c159887505ce008c3cf802700060af401d8028800b00040168035000e) (ReplayFast.packedGroup 0 0xa00ac003800500b6000400d8111006d00060008003006a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34426 : (runProg 6 (evenMask 217) (s34426,get4 s34426 0) p34426).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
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
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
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
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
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
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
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
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h10 h20 h22 h26 h44 h76 h78 h82 h88 h90 h100 h102 h104 h106
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34426 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3773,Z6660,(R u1 Z3 1)⟩,⟨(R (R Z1125 u82 82) u88 88),Z4496,(R Z7291 u82 82),(R (R Z1125 u82 82) u88 88)⟩,⟨(R Z2131 u106 106),(R (R Z5075 u22 22) u78 78),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3097 u44 44),(R (R Z5734 u106 106) u112 112),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4006 u72 72),Z6846,(R u65 Z225 65)⟩,⟨Z1369,(R Z4720 u112 112),Z7651,Z1369⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z5204 u20 20) u22 22) u112 112),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3214,Z6023,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z550 79),(R Z4142 u78 78),(R (R Z7068 u10 10) u88 88),(R u79 Z550 79)⟩,⟨Z1535,(R Z4812 u72 72),Z1535,Z1535⟩,⟨Z2647,(R (R Z5324 u22 22) u120 120),Z2647,Z2647⟩,⟨Z3352,(R (R Z6213 u44 44) u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z764 15),(R Z4292 u22 22),(R Z7169 u10 10),(R u15 Z764 15)⟩,⟨(R u100 Z1854 100),(R (R (R Z4944 u22 22) u76 76) u103 103),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2880 u40 40),(R Z5460 u112 112),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3589,Z6442,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3829,Z6702,(R u65 Z25 65)⟩,⟨(R Z1177 u88 88),Z4534,Z7450,(R Z1177 u88 88)⟩,⟨(R Z2214 u44 44),(R (R Z5098 u78 78) u112 112),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3117,(R (R (R Z5820 u103 103) u106 106) u120 120),Z3117,Z3117⟩⟩,⟨⟨Z300,(R (R Z4052 u76 76) u78 78),(R Z6898 u10 10),Z300⟩,⟨Z1401,(R (R (R Z4747 u72 72) u76 76) u112 112),Z7730,Z1401⟩,⟨(R u113 Z2527 113),(R Z5241 u20 20),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3233 63),Z6090,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4182 u78 78),(R (R Z7094 u10 10) u88 88),(R u15 Z621 15)⟩,⟨Z1606,(R Z4854 u72 72),Z1606,Z1606⟩,⟨Z2700,(R (R Z5360 u22 22) u120 120),Z2700,Z2700⟩,⟨Z3434,Z6264,Z3434,Z3434⟩⟩,⟨⟨(R Z938 u20 20),Z4318,(R (R Z7204 u82 82) u88 88),(R Z938 u20 20)⟩,⟨(R Z1894 u38 38),(R Z4965 u76 76),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2956 113),(R Z5505 u112 112),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3635,Z6534,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3869,(R Z6738 u10 10),(R u65 Z66 65)⟩,⟨Z1274,(R (R Z4636 u103 103) u112 112),(R Z7520 u88 88),Z1274⟩,⟨Z2312,(R (R Z5140 u78 78) u103 103),Z2312,Z2312⟩,⟨Z3149,(R (R Z5849 u106 106) u112 112),Z3149,Z3149⟩⟩,⟨⟨(R Z377 u40 40),(R Z4076 u76 76),Z6988,(R Z377 u40 40)⟩,⟨Z1466,(R (R (R Z4768 u20 20) u22 22) u72 72),(R Z7762 u44 44),Z1466⟩,⟨(R u49 Z2544 49),(R (R Z5264 u20 20) u112 112),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3257 127),(R Z6131 u10 10),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z693 u10 10),(R Z4210 u20 20),(R Z7116 u10 10),(R Z693 u10 10)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4900 u72 72) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2744 113),(R (R Z5401 u22 22) u106 106),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3488,(R Z6352 u88 88),Z3488,Z3488⟩⟩,⟨⟨Z1005,Z4350,(R Z7237 u82 82),Z1005⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R Z5008 u76 76) u112 112),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R (R Z3014 u90 90) u106 106),(R (R Z5635 u106 106) u120 120),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,⟨Z3682,Z6563,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3946 u106 106),Z6783,(R u65 Z128 65)⟩,⟨(R u26 Z1303 26),Z4676,(R Z7573 u44 44),(R u26 Z1303 26)⟩,⟨Z2354,(R (R Z5184 u78 78) u120 120),Z2354,Z2354⟩,⟨Z3190,Z5954,Z3190,Z3190⟩⟩,⟨⟨Z455,(R (R Z4112 u76 76) u120 120),(R (R (R Z7039 u10 10) u82 82) u88 88),Z455⟩,⟨Z1496,(R (R Z4788 u22 22) u72 72),Z7841,Z1496⟩,⟨(R u49 Z2595 49),(R (R Z5303 u20 20) u112 112),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3291 127),(R Z6168 u10 10),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4248 u20 20),(R (R Z7140 u10 10) u44 44),(R u79 Z744 79)⟩,⟨Z1782,(R (R Z4919 u76 76) u78 78),Z1782,Z1782⟩,⟨(R Z2801 u120 120),Z5432,(R Z2801 u120 120),(R Z2801 u120 120)⟩,⟨Z3538,(R Z6388 u88 88),Z3538,Z3538⟩⟩,⟨⟨Z1053,(R Z4444 u106 106),(R Z7261 u82 82),Z1053⟩,⟨Z2089,(R (R Z5055 u76 76) u120 120),Z2089,Z2089⟩,⟨(R u127 Z3051 127),(R (R Z5689 u106 106) u112 112),(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z3733,Z6607,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3795,Z6672,(R u1 Z7 1)⟩,⟨Z1130,(R Z4504 u120 120),Z7321,Z1130⟩,⟨Z2141,(R (R (R Z5081 u22 22) u78 78) u106 106),Z2141,Z2141⟩,⟨Z3105,(R Z5739 u112 112),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4024 u72 72) u106 106),Z6873,(R u65 Z239 65)⟩,⟨Z1381,(R Z4728 u120 120),(R Z7679 u44 44),Z1381⟩,⟨(R Z2478 u40 40),(R Z5209 u20 20),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3219,(R Z6031 u10 10),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4158 u78 78) u103 103),(R Z7081 u10 10),(R u79 Z557 79)⟩,⟨(R (R Z1549 u78 78) u90 90),(R (R Z4834 u72 72) u112 112),(R (R Z1549 u78 78) u90 90),(R (R Z1549 u78 78) u90 90)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z5341 u22 22),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3372,(R Z6218 u82 82),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4299 u22 22) u112 112),(R (R Z7174 u82 82) u88 88),(R u15 Z768 15)⟩,⟨(R u100 Z1858 100),(R (R (R Z4948 u22 22) u76 76) u112 112),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2912,(R (R Z5481 u103 103) u106 106),Z2912,Z2912⟩,⟨Z3595,Z6464,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3843,Z6712,(R u65 Z31 65)⟩,⟨Z1190,(R Z4542 u120 120),(R Z7489 u88 88),Z1190⟩,⟨Z2237,(R Z5115 u78 78),Z2237,Z2237⟩,⟨Z3121,(R (R Z5828 u103 103) u112 112),Z3121,Z3121⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4057 u22 22) u76 76),(R (R Z6912 u44 44) u82 82),(R u15 Z315 15)⟩,⟨(R u26 Z1410 26),(R (R (R Z4751 u20 20) u72 72) u78 78),(R Z7743 u44 44),(R u26 Z1410 26)⟩,⟨(R u113 Z2531 113),(R Z5247 u20 20),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3239 63),(R (R Z6102 u10 10) u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4188 u78 78),(R Z7098 u10 10),(R u15 Z632 15)⟩,⟨Z1629,(R Z4858 u72 72),Z1629,Z1629⟩,⟨(R u49 Z2712 49),(R Z5367 u22 22),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3451,Z6288,Z3451,Z3451⟩⟩,⟨⟨Z949,Z4323,(R (R Z7214 u82 82) u88 88),Z949⟩,⟨(R u102 Z1906 102),(R (R Z4987 u76 76) u112 112),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u26 Z2969 26),(R Z5591 u106 106),(R u26 Z2969 26),(R u26 Z2969 26)⟩,⟨Z3642,Z6539,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z88,Z3876,(R (R Z6743 u10 10) u44 44),Z88⟩,⟨(R Z1283 u90 90),(R Z4648 u103 103),(R (R Z7526 u44 44) u88 88),(R Z1283 u90 90)⟩,⟨Z2318,(R (R Z5145 u78 78) u120 120),Z2318,Z2318⟩,⟨(R u127 Z3154 127),(R (R Z5863 u112 112) u120 120),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4080 u76 76),Z6998,(R u1 Z423 1)⟩,⟨Z1471,(R (R Z4773 u20 20) u72 72),Z7766,Z1471⟩,⟨(R u49 Z2548 49),(R (R (R Z5285 u20 20) u103 103) u106 106),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3261 127),(R Z6140 u10 10),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z697 u10 10),(R (R Z4227 u20 20) u106 106),(R Z7122 u10 10),(R Z697 u10 10)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z4904 u20 20) u76 76) u78 78),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2755,(R Z5406 u22 22),Z2755,Z2755⟩,⟨Z3496,(R Z6363 u88 88),Z3496,Z3496⟩⟩,⟨⟨(R (R Z1019 u82 82) u88 88),(R Z4356 u112 112),(R (R Z7243 u44 44) u82 82),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u102 Z1967 102),(R (R (R Z5032 u76 76) u103 103) u112 112),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z3018,(R Z5649 u112 112),Z3018,Z3018⟩,⟨Z3688,Z6568,Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z146,(R (R Z3976 u72 72) u76 76),(R Z6795 u88 88),Z146⟩,⟨(R u26 (R Z1311 u10 10) 26),Z4686,(R Z7583 u44 44),(R u26 (R Z1311 u10 10) 26)⟩,⟨Z2361,(R (R Z5189 u78 78) u112 112),Z2361,Z2361⟩,⟨Z3197,Z5991,Z3197,Z3197⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R Z4120 u76 76),(R (R Z7043 u10 10) u82 82),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R u26 Z1501 26),(R (R Z4794 u22 22) u72 72),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2609 49),(R (R (R Z5307 u20 20) u112 112) u120 120),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3317,(R (R Z6180 u82 82) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z750 79),(R Z4252 u20 20),(R Z7151 u10 10),(R u79 Z750 79)⟩,⟨(R Z1788 u36 36),(R (R Z4924 u20 20) u76 76),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z2815 63),Z5441,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3545,(R Z6399 u88 88),Z3545,Z3545⟩⟩,⟨⟨Z1064,(R Z4454 u112 112),(R Z7270 u82 82),Z1064⟩,⟨Z2099,(R (R Z5060 u20 20) u78 78),Z2099,Z2099⟩,⟨(R u127 Z3062 127),Z5700,(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z3746,(R Z6612 u44 44),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3810,(R Z6682 u44 44),(R u1 Z15 1)⟩,⟨Z1153,Z4508,(R Z7357 u44 44),Z1153⟩,⟨(R (R Z2158 u10 10) u44 44),(R (R (R Z5085 u22 22) u78 78) u120 120),(R (R Z2158 u10 10) u44 44),(R (R Z2158 u10 10) u44 44)⟩,⟨Z3109,(R (R Z5747 u112 112) u120 120),Z3109,Z3109⟩⟩,⟨⟨Z258,(R (R Z4034 u72 72) u112 112),Z6881,Z258⟩,⟨Z1390,(R (R (R Z4735 u22 22) u72 72) u76 76),Z7694,Z1390⟩,⟨(R u49 Z2511 49),(R (R Z5215 u20 20) u106 106),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3223,(R Z6046 u88 88),Z3223,Z3223⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),(R Z4168 u78 78),(R (R Z7085 u10 10) u88 88),(R (R Z587 u10 10) u44 44)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z4838 u72 72),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u100 Z2681 100),(R Z5347 u22 22),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3380,(R Z6222 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4303 u22 22) u120 120),(R Z7186 u82 82),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z4953 u76 76),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u49 Z2932 49),(R Z5489 u106 106),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3615,Z6490,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3858,Z6721,(R u1 Z36 1)⟩,⟨(R (R Z1203 u20 20) u22 22),Z4547,(R Z7501 u88 88),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u100 Z2276 100),(R Z5125 u78 78),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u63 Z3125 63),(R (R Z5839 u106 106) u112 112),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4062 u76 76),(R Z6916 u82 82),(R u79 Z343 79)⟩,⟨Z1429,(R (R Z4756 u72 72) u78 78),(R Z7754 u44 44),Z1429⟩,⟨(R u113 Z2535 113),(R (R Z5254 u20 20) u112 112),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3248 127),(R (R Z6114 u10 10) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4192 u20 20) u22 22),(R Z7106 u10 10),(R u79 Z658 79)⟩,⟨Z1645,(R (R (R Z4886 u72 72) u106 106) u120 120),Z1645,Z1645⟩,⟨Z2724,(R Z5371 u22 22),Z2724,Z2724⟩,⟨Z3456,Z6312,Z3456,Z3456⟩⟩,⟨⟨Z960,Z4328,(R Z7225 u82 82),Z960⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z4991 u76 76),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u26 Z2980 26),(R Z5601 u106 106),(R u26 Z2980 26),(R u26 Z2980 26)⟩,⟨Z3651,(R Z6550 u44 44),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3881,(R Z6747 u10 10),(R u1 Z92 1)⟩,⟨(R u26 Z1289 26),(R (R Z4659 u106 106) u112 112),(R (R Z7552 u44 44) u88 88),(R u26 Z1289 26)⟩,⟨Z2343,(R (R (R Z5168 u78 78) u103 103) u112 112),Z2343,Z2343⟩,⟨(R u127 Z3165 127),(R (R Z5870 u112 112) u120 120),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4093 u76 76) u106 106),Z7006,(R u65 Z437 65)⟩,⟨Z1480,(R (R Z4779 u20 20) u72 72),Z7793,Z1480⟩,⟨(R u113 Z2568 113),(R (R Z5292 u20 20) u106 106),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3267 63),(R (R Z6152 u10 10) u44 44),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4239 u20 20) u112 112),(R Z7127 u10 10),(R u15 Z731 15)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z4909 u76 76) u78 78),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z5411 u22 22),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3505,(R Z6370 u88 88),Z3505,Z3505⟩⟩,⟨⟨Z1023,Z4362,(R Z7247 u82 82),Z1023⟩,⟨(R u102 Z1975 102),(R (R (R Z5039 u76 76) u106 106) u120 120),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u63 Z3025 63),(R Z5656 u106 106),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3706,Z6580,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),(R (R Z3984 u20 20) u72 72),Z6833,(R u100 Z177 100)⟩,⟨Z1341,(R Z4700 u120 120),Z7593,Z1341⟩,⟨(R u102 Z2382 102),(R (R Z5193 u20 20) u22 22),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3201,Z6008,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4124 u20 20) u78 78),(R (R (R Z7048 u10 10) u44 44) u82 82),(R u15 Z513 15)⟩,⟨(R u26 Z1507 26),(R (R Z4798 u22 22) u72 72),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2623 113),(R (R Z5311 u20 20) u120 120),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3321,(R Z6196 u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z755 79),(R Z4264 u22 22),(R Z7161 u10 10),(R u79 Z755 79)⟩,⟨(R Z1817 u103 103),(R (R (R Z4933 u20 20) u76 76) u112 112),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u127 Z2850 127),(R Z5450 u112 112),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3553,Z6412,Z3553,Z3553⟩⟩,⟨⟨Z1074,Z4462,(R (R Z7283 u44 44) u82 82),Z1074⟩,⟨Z2107,(R (R (R Z5066 u20 20) u78 78) u106 106),Z2107,Z2107⟩,⟨Z3073,(R Z5705 u120 120),Z3073,Z3073⟩,⟨Z3760,Z6619,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3817,Z6690,(R u65 Z21 65)⟩,⟨Z1168,(R Z4525 u106 106),Z7423,Z1168⟩,⟨Z2203,(R Z5090 u78 78),Z2203,Z2203⟩,⟨Z3113,Z5752,Z3113,Z3113⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4042 u72 72),(R Z6890 u10 10),(R (R Z273 u22 22) u38 38)⟩,⟨(R u26 Z1395 26),(R (R Z4740 u72 72) u76 76),Z7709,(R u26 Z1395 26)⟩,⟨(R u49 Z2522 49),(R Z5220 u20 20),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3227,Z6063,Z3227,Z3227⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),(R (R Z4176 u78 78) u112 112),(R (R (R Z7090 u10 10) u44 44) u88 88),(R (R Z591 u10 10) u44 44)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z4847 u72 72),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2688,(R Z5351 u22 22),Z2688,Z2688⟩,⟨Z3397,(R Z6231 u82 82),Z3397,Z3397⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4307 u22 22),(R Z7199 u82 82),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1885,(R (R Z4959 u76 76) u106 106),Z1885,Z1885⟩,⟨(R u113 Z2947 113),(R Z5493 u106 106),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3619,Z6512,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3863,(R (R Z6734 u10 10) u88 88),(R u1 Z42 1)⟩,⟨(R u26 Z1236 26),(R (R Z4624 u103 103) u106 106),(R Z7514 u88 88),(R u26 Z1236 26)⟩,⟨Z2301,(R (R Z5134 u78 78) u112 112),Z2301,Z2301⟩,⟨(R u63 Z3136 63),(R Z5845 u106 106),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z359,(R Z4072 u76 76),Z6944,Z359⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R (R Z4764 u72 72) u78 78) u112 112),Z7758,(R (R Z1444 u76 76) u90 90)⟩,⟨(R u113 Z2540 113),(R (R Z5260 u20 20) u103 103),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3252 127),(R Z6122 u10 10),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z680,(R Z4205 u20 20),(R Z7112 u10 10),Z680⟩,⟨(R Z1656 u88 88),(R (R Z4895 u72 72) u120 120),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2733 113),(R (R Z5395 u22 22) u103 103),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3463,Z6338,Z3463,Z3463⟩⟩,⟨⟨Z966,(R Z4343 u106 106),(R (R Z7233 u44 44) u82 82),Z966⟩,⟨(R u102 Z1959 102),(R (R Z4999 u76 76) u120 120),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2992,(R (R Z5628 u103 103) u112 112),Z2992,Z2992⟩,⟨Z3666,Z6556,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3885,(R Z6761 u82 82),(R u65 Z117 65)⟩,⟨(R u26 Z1295 26),(R (R Z4663 u106 106) u120 120),(R Z7563 u88 88),(R u26 Z1295 26)⟩,⟨Z2348,(R (R (R Z5175 u78 78) u106 106) u120 120),Z2348,Z2348⟩,⟨Z3183,Z5914,Z3183,Z3183⟩⟩,⟨⟨(R u65 Z447 65),(R Z4100 u76 76),Z7033,(R u65 Z447 65)⟩,⟨Z1490,(R (R Z4783 u20 20) u72 72),Z7814,Z1490⟩,⟨(R u113 Z2573 113),(R (R Z5296 u20 20) u106 106),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3271 63),(R Z6160 u10 10),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4243 u20 20) u120 120),(R Z7133 u10 10),(R u15 Z737 15)⟩,⟨(R Z1737 u38 38),(R (R Z4915 u76 76) u78 78),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u102 Z2789 102),(R (R Z5415 u22 22) u120 120),(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3521,(R (R Z6382 u44 44) u88 88),Z3521,Z3521⟩⟩,⟨⟨(R Z1046 u22 22),Z4424,(R Z7254 u82 82),(R Z1046 u22 22)⟩,⟨(R Z2002 u40 40),(R (R (R Z5051 u76 76) u112 112) u120 120),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z3037 63),Z5661,(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3718,Z6588,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z3998 u72 72),Z6842,(R u1 Z201 1)⟩,⟨Z1362,(R (R Z4712 u112 112) u120 120),Z7640,Z1362⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z5200 u20 20) u22 22) u103 103),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3209,Z6016,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4128 u22 22) u78 78),(R (R Z7052 u10 10) u82 82),(R u15 Z524 15)⟩,⟨Z1516,(R (R Z4806 u72 72) u106 106),Z1516,Z1516⟩,⟨(R u113 Z2634 113),(R Z5316 u22 22),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3326,(R Z6203 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z760 15),(R Z4272 u22 22),(R (R Z7165 u10 10) u44 44),(R u15 Z760 15)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R (R Z4937 u22 22) u76 76),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨Z2870,(R Z5456 u103 103),Z2870,Z2870⟩,⟨Z3574,(R Z6430 u44 44),Z3574,Z3574⟩⟩,⟨⟨Z1112,Z4472,(R Z7287 u82 82),Z1112⟩,⟨Z2122,(R (R (R Z5070 u20 20) u78 78) u120 120),Z2122,Z2122⟩,⟨Z3093,(R (R Z5729 u103 103) u120 120),Z3093,Z3093⟩,⟨Z3764,Z6627,Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3774,Z6663,(R u1 Z4 1)⟩,⟨(R Z1126 u88 88),(R Z4498 u112 112),(R Z7292 u82 82),(R Z1126 u88 88)⟩,⟨(R Z2133 u106 106),(R (R Z5076 u22 22) u78 78),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3099,(R (R Z5735 u106 106) u120 120),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z226 65),(R Z4008 u72 72),Z6847,(R u65 Z226 65)⟩,⟨Z1371,(R Z4722 u120 120),(R Z7655 u44 44),Z1371⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R (R Z5205 u20 20) u22 22) u120 120),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3215,Z6024,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z551 79),(R Z4144 u78 78),(R Z7069 u10 10),(R u79 Z551 79)⟩,⟨Z1541,(R Z4826 u72 72),Z1541,Z1541⟩,⟨Z2652,(R Z5325 u22 22),Z2652,Z2652⟩,⟨Z3353,(R (R Z6214 u44 44) u82 82),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z765 15),(R Z4296 u22 22),(R Z7170 u10 10),(R u15 Z765 15)⟩,⟨(R u104 (R u100 Z1855 100) 104),(R (R (R Z4945 u22 22) u76 76) u106 106),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨Z2881,(R Z5461 u120 120),Z2881,Z2881⟩,⟨Z3591,Z6444,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3830,Z6703,(R u65 Z27 65)⟩,⟨(R Z1179 u88 88),Z4536,Z7451,(R Z1179 u88 88)⟩,⟨Z2218,(R (R Z5099 u78 78) u120 120),Z2218,Z2218⟩,⟨Z3118,(R (R Z5821 u103 103) u106 106),Z3118,Z3118⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4053 u20 20) u76 76),(R Z6899 u10 10),(R u15 Z302 15)⟩,⟨Z1404,(R (R (R Z4748 u72 72) u76 76) u120 120),(R Z7736 u44 44),Z1404⟩,⟨(R u113 Z2528 113),(R (R Z5243 u20 20) u112 112),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3235 63),Z6094,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4183 u78 78),(R Z7095 u10 10),(R u15 Z622 15)⟩,⟨Z1617,(R (R Z4855 u72 72) u112 112),Z1617,Z1617⟩,⟨(R u49 Z2705 49),(R Z5361 u22 22),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3436,Z6272,Z3436,Z3436⟩⟩,⟨⟨(R Z940 u20 20),Z4320,(R (R Z7205 u82 82) u88 88),(R Z940 u20 20)⟩,⟨(R Z1896 u38 38),(R Z4979 u76 76),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2958 113),(R Z5506 u120 120),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3637,Z6535,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3873,(R Z6739 u10 10),(R u65 Z68 65)⟩,⟨Z1277,(R (R Z4640 u103 103) u120 120),(R Z7521 u88 88),Z1277⟩,⟨Z2313,(R (R Z5141 u78 78) u106 106),Z2313,Z2313⟩,⟨(R u127 Z3151 127),(R (R Z5850 u106 106) u120 120),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z378 u40 40),(R Z4077 u76 76),Z6989,(R Z378 u40 40)⟩,⟨Z1468,(R (R Z4769 u20 20) u72 72),Z7763,Z1468⟩,⟨(R u49 Z2545 49),(R (R Z5265 u20 20) u120 120),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3258 127),(R Z6132 u10 10),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z694 u10 10),(R Z4211 u20 20),(R Z7117 u10 10),(R Z694 u10 10)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4901 u72 72) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2745 113),(R (R Z5402 u22 22) u106 106),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3489,(R Z6355 u88 88),Z3489,Z3489⟩⟩,⟨⟨Z1016,(R Z4353 u112 112),(R Z7238 u82 82),Z1016⟩,⟨(R u104 (R u102 Z1964 102) 104),(R (R Z5009 u76 76) u120 120),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z5640 u120 120),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,⟨Z3683,Z6564,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3950,Z6789,(R u65 Z130 65)⟩,⟨(R u26 Z1306 26),(R Z4680 u112 112),Z7574,(R u26 Z1306 26)⟩,⟨Z2355,(R Z5186 u78 78),Z2355,Z2355⟩,⟨Z3194,(R Z5962 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R Z4114 u76 76),(R (R Z7040 u10 10) u82 82),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1497,(R (R (R Z4791 u22 22) u72 72) u103 103),(R Z7845 u44 44),Z1497⟩,⟨(R u49 Z2596 49),(R (R Z5304 u20 20) u120 120),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3294 127),(R Z6174 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4249 u20 20),(R Z7143 u10 10),(R u79 Z745 79)⟩,⟨Z1783,(R (R Z4920 u76 76) u78 78),Z1783,Z1783⟩,⟨Z2806,(R Z5436 u106 106),Z2806,Z2806⟩,⟨Z3540,(R Z6394 u88 88),Z3540,Z3540⟩⟩,⟨⟨Z1057,Z4446,(R Z7262 u82 82),Z1057⟩,⟨Z2090,(R Z5056 u76 76),Z2090,Z2090⟩,⟨(R u127 Z3056 127),(R (R Z5690 u106 106) u120 120),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3735,Z6608,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3799,(R Z6675 u44 44),(R u1 Z8 1)⟩,⟨Z1135,Z4505,Z7332,Z1135⟩,⟨Z2142,(R (R Z5082 u22 22) u78 78),Z2142,Z2142⟩,⟨Z3106,(R Z5740 u120 120),Z3106,Z3106⟩⟩,⟨⟨Z244,(R Z4028 u72 72),(R Z6874 u44 44),Z244⟩,⟨Z1382,Z4732,(R Z7680 u44 44),Z1382⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z5210 u20 20),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3220,(R Z6032 u10 10),Z3220,Z3220⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4161 u78 78) u106 106),(R (R Z7082 u10 10) u88 88),(R Z562 u76 76)⟩,⟨(R (R Z1551 u78 78) u90 90),(R (R Z4835 u72 72) u120 120),(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨(R (R Z2671 u20 20) u36 36),(R (R Z5344 u22 22) u103 103),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3373,(R Z6219 u82 82),Z3373,Z3373⟩⟩,⟨⟨(R (R (R (R Z810 u72 72) u76 76) u78 78) u112 112),(R (R Z4300 u22 22) u112 112),(R Z7177 u82 82),(R (R (R (R Z810 u72 72) u76 76) u78 78) u112 112)⟩,⟨(R u100 Z1859 100),(R (R (R Z4949 u22 22) u76 76) u120 120),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u49 Z2920 49),(R (R Z5484 u103 103) u112 112),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3596,(R Z6475 u44 44),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3847,(R Z6713 u10 10),(R u65 Z32 65)⟩,⟨Z1191,(R Z4544 u120 120),(R Z7490 u88 88),Z1191⟩,⟨Z2238,(R (R Z5120 u78 78) u106 106),Z2238,Z2238⟩,⟨Z3122,(R (R (R Z5832 u103 103) u112 112) u120 120),Z3122,Z3122⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4058 u22 22) u76 76),(R Z6913 u82 82),(R u15 Z318 15)⟩,⟨Z1413,(R (R (R Z4752 u22 22) u72 72) u78 78),Z7744,Z1413⟩,⟨(R u113 Z2532 113),(R (R Z5250 u20 20) u103 103),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3241 63),(R (R Z6104 u10 10) u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4189 u20 20) u22 22),(R (R Z7102 u10 10) u44 44),(R u15 Z634 15)⟩,⟨Z1630,(R (R (R Z4879 u72 72) u103 103) u112 112),Z1630,Z1630⟩,⟨(R u49 Z2717 49),(R Z5368 u22 22),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3452,(R Z6295 u88 88),Z3452,Z3452⟩⟩,⟨⟨Z950,Z4325,(R Z7215 u82 82),Z950⟩,⟨(R Z1923 u103 103),(R (R Z4988 u76 76) u120 120),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u26 Z2972 26),(R Z5594 u112 112),(R u26 Z2972 26),(R u26 Z2972 26)⟩,⟨Z3644,Z6540,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3878,(R Z6744 u10 10),(R u1 Z89 1)⟩,⟨(R Z1285 u90 90),(R Z4652 u106 106),(R Z7527 u88 88),(R Z1285 u90 90)⟩,⟨Z2319,(R Z5146 u78 78),Z2319,Z2319⟩,⟨(R u127 Z3162 127),(R Z5864 u112 112),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4089 u76 76) u103 103),Z6999,(R u1 Z424 1)⟩,⟨Z1473,(R (R (R Z4776 u20 20) u72 72) u103 103),Z7767,Z1473⟩,⟨(R u49 Z2549 49),(R (R (R Z5288 u20 20) u103 103) u112 112),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3263 127),(R Z6146 u10 10),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4232 u20 20),(R (R Z7123 u10 10) u44 44),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z4905 u22 22) u76 76) u78 78),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2764,(R (R Z5408 u22 22) u112 112),Z2764,Z2764⟩,⟨Z3498,(R Z6364 u88 88),Z3498,Z3498⟩⟩,⟨⟨(R Z1020 u82 82),(R Z4358 u120 120),(R Z7244 u82 82),(R Z1020 u82 82)⟩,⟨(R u102 Z1968 102),(R (R (R Z5033 u76 76) u103 103) u120 120),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z3019 63),(R Z5650 u120 120),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3697,Z6570,Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z152,(R (R Z3978 u72 72) u78 78),(R Z6824 u44 44),Z152⟩,⟨(R u26 (R Z1312 u10 10) 26),Z4692,Z7587,(R u26 (R Z1312 u10 10) 26)⟩,⟨Z2364,(R (R Z5190 u78 78) u120 120),Z2364,Z2364⟩,⟨Z3198,Z5992,Z3198,Z3198⟩⟩,⟨⟨(R (R (R Z510 u78 78) u90 90) u106 106),(R (R Z4121 u20 20) u78 78),(R (R Z7044 u10 10) u82 82),(R (R (R Z510 u78 78) u90 90) u106 106)⟩,⟨Z1503,(R (R (R Z4795 u22 22) u72 72) u112 112),Z1503,Z1503⟩,⟨(R u49 Z2610 49),(R (R Z5308 u20 20) u112 112),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3318,(R Z6184 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z751 79),(R Z4254 u22 22),(R (R Z7158 u10 10) u44 44),(R u79 Z751 79)⟩,⟨(R Z1789 u36 36),(R (R Z4925 u20 20) u76 76),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2820 63),Z5442,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3546,(R Z6400 u88 88),Z3546,Z3546⟩⟩,⟨⟨Z1070,(R Z4456 u112 112),(R (R Z7278 u44 44) u82 82),Z1070⟩,⟨Z2102,(R (R Z5061 u20 20) u78 78),Z2102,Z2102⟩,⟨(R u127 Z3063 127),(R (R Z5702 u112 112) u120 120),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z3756,Z6615,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3811,(R Z6683 u44 44),(R u1 Z18 1)⟩,⟨Z1154,Z4512,Z7359,Z1154⟩,⟨(R (R Z2159 u10 10) u44 44),(R (R Z5086 u22 22) u78 78),(R (R Z2159 u10 10) u44 44),(R (R Z2159 u10 10) u44 44)⟩,⟨Z3110,(R Z5748 u112 112),Z3110,Z3110⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4036 u72 72) u112 112),(R (R Z6884 u10 10) u82 82),(R Z269 u38 38)⟩,⟨Z1392,(R (R Z4736 u72 72) u76 76),Z7695,Z1392⟩,⟨(R u49 Z2514 49),(R Z5216 u20 20),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3224,Z6050,Z3224,Z3224⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),(R Z4170 u78 78),(R (R Z7086 u10 10) u88 88),(R (R Z588 u10 10) u44 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z4842 u72 72) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2682,(R (R Z5348 u22 22) u112 112),Z2682,Z2682⟩,⟨Z3392,(R Z6223 u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4304 u22 22) u120 120),(R Z7189 u82 82),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 Z1864 100),(R Z4954 u76 76),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u113 Z2940 113),(R (R Z5490 u106 106) u112 112),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3616,Z6494,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3859,Z6727,(R u1 Z38 1)⟩,⟨(R (R Z1204 u20 20) u22 22),Z4548,(R (R Z7507 u44 44) u88 88),(R (R Z1204 u20 20) u22 22)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z5126 u78 78),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u63 Z3126 63),(R (R Z5840 u106 106) u120 120),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4064 u76 76),Z6929,(R (R Z349 u72 72) u103 103)⟩,⟨Z1438,(R (R Z4757 u72 72) u78 78),Z7755,Z1438⟩,⟨(R u113 Z2536 113),(R (R Z5255 u20 20) u120 120),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3249 127),(R (R Z6116 u10 10) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4194 u20 20),(R Z7107 u10 10),(R u79 Z659 79)⟩,⟨(R Z1653 u88 88),(R (R Z4887 u72 72) u106 106),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2727 113),(R Z5372 u22 22),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3458,Z6314,Z3458,Z3458⟩⟩,⟨⟨Z961,(R Z4340 u103 103),(R Z7226 u82 82),Z961⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z4994 u76 76) u103 103),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u26 Z2981 26),(R Z5604 u112 112),(R u26 Z2981 26),(R u26 Z2981 26)⟩,⟨Z3661,(R Z6551 u44 44),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3882,(R Z6753 u82 82),(R u1 Z104 1)⟩,⟨(R u26 Z1290 26),(R (R Z4660 u106 106) u112 112),(R (R Z7557 u44 44) u88 88),(R u26 Z1290 26)⟩,⟨Z2344,(R (R Z5172 u78 78) u106 106),Z2344,Z2344⟩,⟨(R u127 Z3166 127),(R Z5871 u112 112),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4095 u76 76) u106 106),(R Z7027 u44 44),(R u65 Z440 65)⟩,⟨Z1481,(R (R (R Z4780 u20 20) u72 72) u112 112),Z7796,Z1481⟩,⟨(R u113 Z2569 113),(R (R Z5293 u20 20) u106 106),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3268 63),(R Z6155 u10 10),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4240 u20 20) u112 112),(R Z7128 u10 10),(R u15 Z732 15)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z4910 u76 76) u78 78),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R (R Z5412 u22 22) u112 112) u120 120),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3506,(R Z6371 u88 88),Z3506,Z3506⟩⟩,⟨⟨Z1038,Z4364,(R Z7251 u82 82),Z1038⟩,⟨Z1989,(R (R Z5040 u76 76) u106 106),Z1989,Z1989⟩,⟨(R u63 Z3030 63),Z5658,(R u63 Z3030 63),(R u63 Z3030 63)⟩,⟨Z3708,(R Z6583 u44 44),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),(R (R Z3986 u22 22) u72 72),Z6835,(R u100 Z183 100)⟩,⟨Z1355,Z4704,Z7596,Z1355⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R Z5195 u20 20) u22 22),(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,⟨Z3202,(R Z6011 u44 44),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4125 u22 22) u78 78),(R (R Z7049 u10 10) u82 82),(R u15 Z517 15)⟩,⟨Z1510,(R Z4800 u72 72),Z1510,Z1510⟩,⟨(R u113 Z2624 113),(R Z5312 u20 20),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3322,(R Z6198 u82 82),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z757 79),(R Z4266 u22 22),(R Z7162 u10 10),(R u79 Z757 79)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R (R (R Z4934 u20 20) u76 76) u120 120),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R (R Z2855 u103 103) u120 120),(R Z5451 u120 120),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,⟨Z3564,Z6415,Z3564,Z3564⟩⟩,⟨⟨Z1075,Z4464,(R (R Z7284 u44 44) u82 82),Z1075⟩,⟨Z2108,(R (R Z5067 u20 20) u78 78),Z2108,Z2108⟩,⟨Z3082,(R Z5706 u120 120),Z3082,Z3082⟩,⟨Z3761,Z6622,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,Z6691,(R u65 Z22 65)⟩,⟨Z1171,(R Z4527 u106 106),(R Z7429 u44 44),Z1171⟩,⟨Z2204,(R Z5091 u78 78),Z2204,Z2204⟩,⟨Z3114,(R (R Z5817 u103 103) u106 106),Z3114,Z3114⟩⟩,⟨⟨(R u102 Z283 102),(R Z4044 u72 72),(R Z6891 u10 10),(R u102 Z283 102)⟩,⟨(R u26 Z1397 26),(R (R (R Z4743 u72 72) u76 76) u103 103),(R Z7723 u44 44),(R u26 Z1397 26)⟩,⟨(R u49 Z2524 49),(R Z5221 u20 20),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3228,(R Z6082 u44 44),Z3228,Z3228⟩⟩,⟨⟨Z618,(R (R Z4178 u78 78) u120 120),(R (R Z7091 u10 10) u88 88),Z618⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z4851 u72 72) u103 103),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u100 Z2689 100),(R Z5352 u22 22),(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3399,(R Z6232 u82 82),Z3399,Z3399⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4308 u22 22),(R Z7200 u82 82),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1886,(R (R Z4962 u76 76) u112 112),Z1886,Z1886⟩,⟨(R u113 Z2952 113),(R Z5499 u112 112),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3620,(R Z6514 u44 44),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3864,(R Z6735 u10 10),(R u1 Z45 1)⟩,⟨Z1254,(R Z4628 u103 103),(R (R Z7517 u44 44) u88 88),Z1254⟩,⟨Z2302,(R (R Z5135 u78 78) u120 120),Z2302,Z2302⟩,⟨(R u63 Z3137 63),(R Z5846 u106 106),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z364,(R Z4073 u76 76),(R Z6948 u88 88),Z364⟩,⟨(R (R Z1446 u76 76) u90 90),(R (R (R Z4765 u72 72) u78 78) u120 120),(R Z7759 u44 44),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2541,(R (R Z5261 u20 20) u106 106),Z2541,Z2541⟩,⟨(R u127 Z3253 127),(R Z6127 u10 10),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z686,(R Z4206 u20 20),(R (R Z7113 u10 10) u44 44),Z686⟩,⟨(R Z1657 u88 88),(R Z4897 u72 72),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2738 113),(R (R Z5398 u22 22) u106 106),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3464,Z6343,Z3464,Z3464⟩⟩,⟨⟨Z967,(R Z4344 u106 106),(R Z7234 u82 82),Z967⟩,⟨(R u102 Z1960 102),(R Z5000 u76 76),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z3002,(R Z5631 u103 103),Z3002,Z3002⟩,⟨Z3668,Z6558,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3886,(R Z6762 u82 82),(R u65 Z118 65)⟩,⟨(R u26 Z1297 26),(R (R Z4664 u106 106) u120 120),(R Z7564 u88 88),(R u26 Z1297 26)⟩,⟨Z2349,(R (R Z5176 u78 78) u106 106),Z2349,Z2349⟩,⟨Z3185,Z5915,Z3185,Z3185⟩⟩,⟨⟨(R u65 Z449 65),(R Z4104 u76 76),Z7034,(R u65 Z449 65)⟩,⟨Z1491,(R (R Z4784 u22 22) u72 72),Z7817,Z1491⟩,⟨(R u113 Z2575 113),(R (R Z5297 u20 20) u106 106),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3272 63),(R Z6163 u10 10),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4244 u20 20) u120 120),(R Z7134 u10 10),(R u15 Z741 15)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R (R Z4916 u76 76) u78 78),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u102 Z2796 102),(R (R Z5416 u22 22) u120 120),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3524,(R (R Z6383 u44 44) u88 88),Z3524,Z3524⟩⟩,⟨⟨(R Z1048 u22 22),Z4426,(R Z7255 u82 82),(R Z1048 u22 22)⟩,⟨Z2083,(R (R Z5052 u76 76) u112 112),Z2083,Z2083⟩,⟨(R u127 Z3045 127),Z5662,(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3719,Z6591,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4000 u72 72),(R Z6843 u44 44),(R u1 Z211 1)⟩,⟨Z1363,(R Z4714 u112 112),Z7642,Z1363⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z5201 u20 20) u22 22) u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3210,Z6018,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z525 15),(R Z4130 u78 78),(R (R Z7054 u10 10) u88 88),(R u15 Z525 15)⟩,⟨(R u26 Z1519 26),(R (R Z4809 u72 72) u112 112),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2635 113),(R (R Z5320 u22 22) u106 106),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3327,(R Z6204 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4282 u22 22) u103 103),(R (R Z7166 u10 10) u44 44),(R u15 Z761 15)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R (R Z4939 u22 22) u76 76),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2872,(R Z5457 u106 106),Z2872,Z2872⟩,⟨Z3575,(R Z6432 u44 44),Z3575,Z3575⟩⟩,⟨⟨Z1122,(R Z4484 u103 103),(R Z7288 u82 82),Z1122⟩,⟨Z2125,(R (R Z5071 u20 20) u78 78),Z2125,Z2125⟩,⟨(R Z3094 u44 44),(R Z5730 u103 103),(R Z3094 u44 44),(R Z3094 u44 44)⟩,⟨Z3765,Z6628,Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3793,Z6667,(R u1 Z5 1)⟩,⟨(R (R Z1128 u82 82) u88 88),(R Z4500 u112 112),(R Z7308 u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R Z2134 u106 106),(R (R Z5077 u22 22) u78 78),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3100,(R Z5736 u106 106),Z3100,Z3100⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4018 u72 72) u103 103),Z6860,(R u65 Z232 65)⟩,⟨Z1375,(R Z4724 u120 120),(R Z7662 u44 44),Z1375⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R Z5206 u20 20) u22 22),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3216,Z6027,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z555 79),(R Z4146 u78 78),(R Z7070 u10 10),(R u79 Z555 79)⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z4827 u72 72),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2658,(R Z5326 u22 22),Z2658,Z2658⟩,⟨Z3357,(R (R Z6215 u44 44) u82 82),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4297 u22 22) u112 112),(R Z7171 u10 10),(R u15 Z766 15)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R (R Z4946 u22 22) u76 76),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R Z2883 u40 40),Z5462,(R Z2883 u40 40),(R Z2883 u40 40)⟩,⟨Z3593,Z6454,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3831,Z6707,(R u65 Z28 65)⟩,⟨(R Z1180 u88 88),(R Z4538 u112 112),(R Z7482 u44 44),(R Z1180 u88 88)⟩,⟨Z2219,(R Z5100 u78 78),Z2219,Z2219⟩,⟨Z3119,(R (R Z5822 u103 103) u106 106),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4055 u20 20) u76 76),(R Z6900 u10 10),(R u15 Z308 15)⟩,⟨(R u26 Z1406 26),(R (R Z4749 u72 72) u76 76),Z7738,(R u26 Z1406 26)⟩,⟨(R u113 Z2529 113),(R (R Z5244 u20 20) u120 120),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3237 63),Z6095,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4184 u78 78),(R Z7096 u10 10),(R u15 Z630 15)⟩,⟨Z1627,(R (R Z4856 u72 72) u120 120),Z1627,Z1627⟩,⟨(R u49 Z2706 49),(R (R Z5365 u22 22) u103 103),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3437,(R Z6276 u44 44),Z3437,Z3437⟩⟩,⟨⟨(R Z941 u20 20),Z4321,(R (R (R Z7210 u44 44) u82 82) u88 88),(R Z941 u20 20)⟩,⟨Z1897,(R Z4980 u76 76),Z1897,Z1897⟩,⟨Z2961,(R Z5507 u120 120),Z2961,Z2961⟩,⟨Z3639,Z6536,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,(R Z6740 u10 10),(R u65 Z70 65)⟩,⟨Z1280,(R Z4644 u103 103),(R Z7522 u88 88),Z1280⟩,⟨Z2315,(R Z5143 u78 78),Z2315,Z2315⟩,⟨(R u127 Z3152 127),(R (R Z5851 u106 106) u120 120),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z406,(R Z4078 u76 76),Z6990,Z406⟩,⟨Z1469,(R (R Z4771 u20 20) u72 72),Z7764,Z1469⟩,⟨(R u49 Z2546 49),(R Z5266 u20 20),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3259 127),(R Z6135 u10 10),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z695,(R (R Z4224 u20 20) u103 103),(R Z7118 u10 10),Z695⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4902 u72 72) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2750,(R (R Z5404 u22 22) u112 112),Z2750,Z2750⟩,⟨Z3491,(R Z6358 u88 88),Z3491,Z3491⟩⟩,⟨⟨(R (R Z1017 u82 82) u88 88),(R Z4354 u112 112),(R Z7239 u82 82),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5010 u76 76),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R (R Z3016 u90 90) u106 106),(R (R Z5647 u112 112) u120 120),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,⟨Z3684,Z6566,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z139,Z3966,Z6790,Z139⟩,⟨(R u26 (R Z1309 u10 10) 26),(R Z4681 u120 120),Z7577,(R u26 (R Z1309 u10 10) 26)⟩,⟨Z2358,(R (R (R Z5187 u78 78) u112 112) u120 120),Z2358,Z2358⟩,⟨Z3195,(R Z5963 u82 82),Z3195,Z3195⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R Z4116 u76 76),(R (R Z7041 u10 10) u82 82),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨Z1499,(R (R (R Z4792 u22 22) u72 72) u106 106),(R Z7846 u44 44),Z1499⟩,⟨(R u49 Z2597 49),(R Z5305 u20 20),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3297 127),(R Z6176 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4250 u20 20),(R Z7144 u10 10),(R u79 Z747 79)⟩,⟨(R Z1786 u36 36),(R (R (R Z4921 u20 20) u22 22) u76 76),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u63 Z2811 63),(R Z5439 u112 112),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3542,(R Z6395 u88 88),Z3542,Z3542⟩⟩,⟨⟨Z1058,Z4448,(R Z7263 u82 82),Z1058⟩,⟨Z2095,(R (R (R Z5057 u20 20) u22 22) u78 78),Z2095,Z2095⟩,⟨(R u127 Z3057 127),(R Z5691 u106 106),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z3742,(R Z6610 u44 44),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3800,(R Z6676 u44 44),(R u1 Z9 1)⟩,⟨Z1141,Z4506,(R Z7338 u44 44),Z1141⟩,⟨Z2144,(R (R Z5083 u22 22) u78 78),Z2144,Z2144⟩,⟨Z3107,(R Z5743 u112 112),Z3107,Z3107⟩⟩,⟨⟨Z247,(R Z4030 u72 72),Z6878,Z247⟩,⟨Z1388,(R (R (R Z4733 u72 72) u76 76) u78 78),(R Z7681 u44 44),Z1388⟩,⟨(R u49 Z2509 49),(R Z5211 u20 20),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3221,(R Z6034 u82 82),Z3221,Z3221⟩⟩,⟨⟨Z573,(R (R Z4163 u78 78) u106 106),(R (R Z7083 u10 10) u88 88),Z573⟩,⟨(R (R Z1552 u78 78) u90 90),(R Z4836 u72 72),(R (R Z1552 u78 78) u90 90),(R (R Z1552 u78 78) u90 90)⟩,⟨(R (R Z2672 u20 20) u36 36),(R (R Z5345 u22 22) u106 106),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3375,(R Z6220 u82 82),Z3375,Z3375⟩⟩,⟨⟨Z811,(R (R Z4301 u22 22) u120 120),(R (R Z7183 u44 44) u82 82),Z811⟩,⟨(R u104 (R u100 Z1861 100) 104),(R (R Z4950 u22 22) u76 76),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u49 Z2927 49),(R Z5486 u103 103),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3613,(R Z6476 u44 44),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3848,Z6716,(R u65 Z34 65)⟩,⟨Z1192,Z4545,(R (R Z7496 u44 44) u88 88),Z1192⟩,⟨Z2240,(R (R Z5123 u78 78) u112 112),Z2240,Z2240⟩,⟨Z3123,(R (R Z5833 u103 103) u112 112),Z3123,Z3123⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4059 u22 22) u76 76),(R Z6914 u82 82),(R u15 Z320 15)⟩,⟨Z1425,(R (R Z4753 u72 72) u78 78),Z7745,Z1425⟩,⟨(R u113 Z2533 113),(R (R Z5251 u20 20) u106 106),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3242 63),(R Z6106 u10 10),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4190 u20 20) u22 22),(R Z7104 u10 10),(R u79 Z656 79)⟩,⟨Z1631,(R (R Z4884 u72 72) u106 106),Z1631,Z1631⟩,⟨(R u49 Z2718 49),(R (R Z5369 u22 22) u112 112),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3454,(R Z6296 u88 88),Z3454,Z3454⟩⟩,⟨⟨Z951,Z4326,(R Z7216 u82 82),Z951⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z4989 u76 76),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2977,(R Z5595 u120 120),Z2977,Z2977⟩,⟨Z3645,Z6547,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3879,(R Z6745 u10 10),(R u1 Z90 1)⟩,⟨(R Z1286 u90 90),(R Z4656 u106 106),(R Z7530 u88 88),(R Z1286 u90 90)⟩,⟨Z2338,(R Z5147 u78 78),Z2338,Z2338⟩,⟨(R u127 Z3163 127),(R Z5865 u112 112),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4091 u76 76) u103 103),Z7000,(R u1 Z426 1)⟩,⟨Z1478,(R (R (R Z4777 u20 20) u72 72) u106 106),Z7768,Z1478⟩,⟨(R u49 Z2550 49),(R (R Z5290 u20 20) u103 103),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3265 63),(R Z6148 u10 10),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4237 u20 20) u112 112),(R Z7124 u10 10),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4906 u76 76) u78 78),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2775 u22 22),(R (R Z5409 u22 22) u120 120),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3500,(R Z6366 u88 88),Z3500,Z3500⟩⟩,⟨⟨(R Z1021 u88 88),(R Z4360 u120 120),(R Z7245 u82 82),(R Z1021 u88 88)⟩,⟨(R u102 Z1969 102),(R (R Z5037 u76 76) u106 106),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z3023 63),(R Z5651 u120 120),(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨Z3699,Z6571,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z3980 u72 72) u78 78),Z6829,(R (R Z164 u20 20) u36 36)⟩,⟨(R u26 (R Z1313 u10 10) 26),(R Z4694 u112 112),Z7588,(R u26 (R Z1313 u10 10) 26)⟩,⟨Z2367,(R (R Z5191 u78 78) u120 120),Z2367,Z2367⟩,⟨Z3199,Z5999,Z3199,Z3199⟩⟩,⟨⟨(R (R (R (R Z511 u76 76) u78 78) u90 90) u106 106),(R (R Z4122 u20 20) u78 78),(R (R Z7045 u10 10) u82 82),(R (R (R (R Z511 u76 76) u78 78) u90 90) u106 106)⟩,⟨Z1504,(R (R (R Z4796 u22 22) u72 72) u120 120),Z1504,Z1504⟩,⟨(R u113 Z2621 113),(R (R Z5309 u20 20) u112 112),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3319,(R Z6194 u82 82),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z752 79),(R Z4256 u22 22),(R Z7159 u10 10),(R u79 Z752 79)⟩,⟨(R u100 Z1799 100),(R (R Z4926 u20 20) u76 76),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u63 Z2826 63),Z5443,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3547,Z6410,Z3547,Z3547⟩⟩,⟨⟨Z1071,(R Z4458 u120 120),(R Z7279 u82 82),Z1071⟩,⟨Z2104,(R (R Z5062 u20 20) u78 78),Z2104,Z2104⟩,⟨Z3068,(R Z5703 u112 112),Z3068,Z3068⟩,⟨Z3758,Z6616,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3813,(R Z6684 u44 44),(R u65 Z19 65)⟩,⟨Z1155,(R Z4522 u103 103),(R Z7400 u88 88),Z1155⟩,⟨(R (R Z2162 u10 10) u44 44),(R (R Z5087 u22 22) u78 78),(R (R Z2162 u10 10) u44 44),(R (R Z2162 u10 10) u44 44)⟩,⟨Z3111,(R Z5750 u120 120),Z3111,Z3111⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4038 u72 72) u120 120),(R (R Z6887 u10 10) u88 88),(R (R Z270 u22 22) u38 38)⟩,⟨Z1393,(R (R Z4738 u72 72) u76 76),Z7696,Z1393⟩,⟨(R u49 Z2518 49),(R (R Z5218 u20 20) u112 112),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3225,Z6054,Z3225,Z3225⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R Z4172 u78 78),(R (R Z7087 u10 10) u88 88),(R (R Z589 u10 10) u44 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z4845 u72 72) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u100 Z2683 100),(R (R Z5349 u22 22) u120 120),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3393,(R Z6226 u82 82),Z3393,Z3393⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4305 u22 22),(R Z7191 u82 82),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1868 100),(R Z4955 u76 76),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u113 Z2943 113),(R (R Z5491 u106 106) u120 120),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3617,Z6496,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3860,Z6729,(R u1 Z39 1)⟩,⟨(R (R Z1208 u20 20) u22 22),Z4550,(R Z7511 u88 88),(R (R Z1208 u20 20) u22 22)⟩,⟨Z2295,(R Z5127 u78 78),Z2295,Z2295⟩,⟨(R u63 Z3127 63),(R (R Z5843 u106 106) u112 112),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z354,(R Z4069 u76 76),Z6942,Z354⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R (R Z4761 u72 72) u78 78) u106 106),Z7756,(R (R Z1441 u76 76) u90 90)⟩,⟨(R u113 Z2537 113),(R Z5256 u20 20),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3250 127),(R Z6118 u10 10),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4196 u20 20),(R Z7108 u10 10),(R u79 Z660 79)⟩,⟨(R Z1654 u88 88),(R (R Z4888 u72 72) u106 106),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2731 113),(R (R (R Z5393 u22 22) u103 103) u112 112),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3460,(R Z6330 u44 44),Z3460,Z3460⟩⟩,⟨⟨Z964,(R Z4341 u106 106),(R Z7227 u82 82),Z964⟩,⟨(R u102 Z1956 102),(R (R Z4995 u76 76) u106 106),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u26 Z2984 26),(R Z5605 u120 120),(R u26 Z2984 26),(R u26 Z2984 26)⟩,⟨Z3663,(R Z6552 u44 44),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3883,(R (R Z6759 u44 44) u82 82),(R u65 Z115 65)⟩,⟨(R u26 Z1292 26),(R (R Z4661 u106 106) u120 120),(R (R Z7560 u44 44) u88 88),(R u26 Z1292 26)⟩,⟨Z2345,(R (R Z5173 u78 78) u106 106),Z2345,Z2345⟩,⟨Z3177,(R Z5872 u120 120),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4096 u76 76) u106 106),(R Z7029 u44 44),(R u65 Z441 65)⟩,⟨Z1482,(R (R (R Z4781 u20 20) u72 72) u120 120),Z7804,Z1482⟩,⟨(R u113 Z2570 113),(R (R (R Z5294 u20 20) u106 106) u112 112),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3269 63),(R Z6156 u10 10),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4241 u20 20) u120 120),(R Z7131 u10 10),(R u15 Z734 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R Z4913 u76 76) u78 78) u103 103),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z5413 u22 22) u112 112),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3517,(R Z6372 u88 88),Z3517,Z3517⟩⟩,⟨⟨(R Z1044 u22 22),Z4366,(R (R Z7252 u44 44) u82 82),(R Z1044 u22 22)⟩,⟨Z1990,(R (R Z5041 u76 76) u106 106),Z1990,Z1990⟩,⟨(R u63 Z3031 63),(R Z5659 u112 112),(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨Z3710,(R Z6584 u44 44),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R (R Z3988 u22 22) u72 72),Z6836,(R (R Z188 u72 72) u76 76)⟩,⟨Z1356,Z4708,(R Z7626 u44 44),Z1356⟩,⟨Z2401,(R (R Z5196 u20 20) u22 22),Z2401,Z2401⟩,⟨Z3203,(R Z6012 u44 44),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4126 u22 22) u78 78),(R (R Z7050 u10 10) u82 82),(R u15 Z518 15)⟩,⟨(R u26 Z1512 26),(R Z4801 u72 72),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2632 113),(R Z5314 u22 22),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3324,(R Z6199 u82 82),Z3324,Z3324⟩⟩,⟨⟨Z758,(R Z4268 u22 22),(R (R Z7163 u10 10) u44 44),Z758⟩,⟨(R u100 Z1846 100),(R (R Z4935 u20 20) u76 76),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2860,Z5452,Z2860,Z2860⟩,⟨Z3566,Z6418,Z3566,Z3566⟩⟩,⟨⟨Z1110,Z4468,(R (R Z7285 u44 44) u82 82),Z1110⟩,⟨Z2109,(R (R Z5068 u20 20) u78 78),Z2109,Z2109⟩,⟨Z3086,(R (R Z5725 u103 103) u106 106),Z3086,Z3086⟩,⟨Z3762,Z6623,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3826,Z6695,(R u65 Z23 65)⟩,⟨Z1174,(R Z4528 u106 106),Z7443,Z1174⟩,⟨(R Z2210 u44 44),(R (R Z5095 u78 78) u106 106),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3115,(R (R Z5818 u103 103) u106 106),Z3115,Z3115⟩⟩,⟨⟨(R u102 Z292 102),(R Z4046 u72 72),(R (R Z6896 u10 10) u44 44),(R u102 Z292 102)⟩,⟨(R u26 Z1398 26),(R (R (R Z4744 u72 72) u76 76) u106 106),(R Z7726 u44 44),(R u26 Z1398 26)⟩,⟨(R u113 Z2525 113),(R Z5236 u20 20),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3229,(R Z6083 u44 44),Z3229,Z3229⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4180 u78 78) u120 120),(R (R Z7092 u10 10) u88 88),(R u15 Z619 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z4852 u72 72) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u100 Z2693 100),(R (R Z5356 u22 22) u106 106),(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3432,(R Z6240 u88 88),Z3432,Z3432⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R Z4310 u22 22),(R (R Z7202 u82 82) u88 88),(R (R Z887 u20 20) u22 22)⟩,⟨(R Z1892 u38 38),(R (R Z4963 u76 76) u120 120),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2953 113),(R (R Z5503 u112 112) u120 120),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3632,Z6520,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,(R Z6736 u10 10),(R u65 Z62 65)⟩,⟨Z1261,(R Z4632 u103 103),(R Z7518 u88 88),Z1261⟩,⟨Z2303,(R Z5136 u78 78),Z2303,Z2303⟩,⟨(R u63 Z3138 63),(R (R (R Z5847 u106 106) u112 112) u120 120),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z365,(R Z4074 u76 76),Z6967,Z365⟩,⟨Z1447,(R (R Z4766 u72 72) u78 78),(R Z7760 u44 44),Z1447⟩,⟨(R u49 Z2542 49),(R Z5262 u20 20),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3254 127),(R Z6128 u10 10),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z691,(R Z4208 u20 20),(R Z7114 u10 10),Z691⟩,⟨Z1659,(R (R (R Z4898 u72 72) u112 112) u120 120),Z1659,Z1659⟩,⟨(R u113 Z2739 113),(R (R (R Z5399 u22 22) u106 106) u112 112),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3465,Z6344,Z3465,Z3465⟩⟩,⟨⟨Z969,Z4346,(R Z7235 u82 82),Z969⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5001 u76 76),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R Z3012 u106 106),(R Z5632 u106 106),(R Z3012 u106 106),(R Z3012 u106 106)⟩,⟨Z3670,Z6559,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3907 u20 20),(R Z6763 u82 82),(R u65 Z126 65)⟩,⟨(R u26 Z1299 26),(R Z4668 u106 106),(R Z7565 u88 88),(R u26 Z1299 26)⟩,⟨Z2351,(R (R Z5177 u78 78) u106 106),Z2351,Z2351⟩,⟨Z3186,Z5922,Z3186,Z3186⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4108 u76 76) u112 112),(R (R Z7037 u10 10) u82 82),(R u65 Z450 65)⟩,⟨Z1494,(R (R Z4786 u22 22) u72 72),(R Z7833 u44 44),Z1494⟩,⟨(R Z2593 u82 82),(R (R Z5299 u20 20) u112 112),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u63 Z3273 63),(R Z6164 u10 10),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4245 u20 20),(R Z7135 u10 10),(R u79 Z742 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R (R (R Z4917 u76 76) u78 78) u112 112),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u102 Z2798 102),(R Z5417 u22 22),(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3525,(R (R Z6384 u44 44) u88 88),Z3525,Z3525⟩⟩,⟨⟨Z1051,Z4428,(R Z7256 u82 82),Z1051⟩,⟨Z2084,(R (R Z5053 u76 76) u112 112),Z2084,Z2084⟩,⟨(R u127 Z3049 127),(R (R Z5683 u103 103) u112 112),(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3722,Z6595,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4002 u72 72),Z6844,(R u1 Z213 1)⟩,⟨Z1364,(R Z4716 u112 112),(R Z7647 u44 44),Z1364⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5202 u20 20) u22 22),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3212,Z6019,Z3212,Z3212⟩⟩,⟨⟨(R u15 Z529 15),(R Z4138 u78 78),(R Z7057 u10 10),(R u15 Z529 15)⟩,⟨Z1528,(R (R Z4810 u72 72) u120 120),Z1528,Z1528⟩,⟨(R u113 Z2636 113),(R Z5322 u22 22),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3328,(R Z6210 u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4284 u22 22) u103 103),(R Z7167 u10 10),(R u15 Z762 15)⟩,⟨(R u100 Z1852 100),(R (R Z4940 u22 22) u76 76),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2874,Z5458,Z2874,Z2874⟩,⟨Z3578,Z6435,Z3578,Z3578⟩⟩,⟨⟨(R (R Z1123 u82 82) u88 88),(R Z4488 u106 106),(R Z7289 u82 82),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2128,(R (R Z5072 u20 20) u78 78),Z2128,Z2128⟩,⟨(R Z3095 u44 44),(R Z5732 u106 106),(R Z3095 u44 44),(R Z3095 u44 44)⟩,⟨Z3767,(R Z6656 u44 44),Z3767,Z3767⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3794,Z6668,(R u1 Z6 1)⟩,⟨Z1129,(R Z4502 u120 120),(R Z7309 u88 88),Z1129⟩,⟨Z2135,(R (R (R Z5080 u22 22) u78 78) u103 103),Z2135,Z2135⟩,⟨Z3101,(R Z5737 u106 106),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4020 u72 72) u103 103),Z6870,(R u65 Z237 65)⟩,⟨Z1376,(R Z4726 u120 120),(R Z7678 u44 44),Z1376⟩,⟨(R Z2477 u44 44),(R (R Z5207 u20 20) u22 22),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3218,Z6028,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z556 79),(R Z4148 u78 78),(R Z7071 u10 10),(R u79 Z556 79)⟩,⟨(R Z1548 u90 90),(R (R Z4831 u72 72) u106 106),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R Z2669 u20 20),(R Z5340 u22 22),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3359,(R (R Z6216 u44 44) u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4298 u22 22) u112 112),(R Z7172 u10 10),(R u15 Z767 15)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R (R Z4947 u22 22) u76 76),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R Z2884 u40 40),Z5463,(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3594,Z6456,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3832,Z6711,(R u65 Z30 65)⟩,⟨Z1181,(R Z4540 u112 112),Z7486,Z1181⟩,⟨Z2236,(R Z5101 u78 78),Z2236,Z2236⟩,⟨Z3120,(R (R Z5824 u103 103) u112 112),Z3120,Z3120⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4056 u20 20) u76 76),(R Z6906 u82 82),(R u15 Z309 15)⟩,⟨(R u26 Z1407 26),(R (R Z4750 u72 72) u76 76),Z7740,(R u26 Z1407 26)⟩,⟨(R u113 Z2530 113),(R Z5246 u20 20),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3238 63),Z6099,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4186 u78 78),(R Z7097 u10 10),(R u15 Z631 15)⟩,⟨Z1628,(R Z4857 u72 72),Z1628,Z1628⟩,⟨(R u49 Z2707 49),(R (R Z5366 u22 22) u106 106),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3439,Z6280,Z3439,Z3439⟩⟩,⟨⟨Z948,Z4322,(R (R Z7211 u82 82) u88 88),Z948⟩,⟨(R u102 Z1905 102),(R (R Z4984 u76 76) u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2965,Z5508,Z2965,Z2965⟩,⟨Z3641,Z6538,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3875,(R Z6742 u10 10),(R Z87 u82 82)⟩,⟨(R Z1282 u90 90),(R Z4646 u103 103),(R Z7525 u88 88),(R Z1282 u90 90)⟩,⟨Z2317,(R (R Z5144 u78 78) u112 112),Z2317,Z2317⟩,⟨(R u127 Z3153 127),(R Z5852 u106 106),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4079 u76 76),(R Z6996 u44 44),(R u1 Z421 1)⟩,⟨Z1470,(R (R Z4772 u20 20) u72 72),Z7765,Z1470⟩,⟨(R u49 Z2547 49),(R Z5267 u20 20),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3260 127),(R Z6139 u10 10),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z696 u10 10),(R (R Z4225 u20 20) u106 106),(R Z7120 u10 10),(R Z696 u10 10)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4903 u72 72),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2753,(R (R Z5405 u22 22) u120 120),Z2753,Z2753⟩,⟨Z3495,(R Z6362 u88 88),Z3495,Z3495⟩⟩,⟨⟨(R (R Z1018 u82 82) u88 88),(R Z4355 u112 112),(R Z7240 u82 82),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R (R Z5029 u76 76) u103 103) u106 106),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z5648 u112 112),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,⟨Z3686,Z6567,Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z141,(R (R Z3974 u72 72) u76 76),Z6791,Z141⟩,⟨(R u26 Z1310 26),(R Z4684 u120 120),Z7578,(R u26 Z1310 26)⟩,⟨Z2360,(R (R Z5188 u78 78) u112 112),Z2360,Z2360⟩,⟨Z3196,Z5990,Z3196,Z3196⟩⟩,⟨⟨(R (R (R (R Z508 u76 76) u78 78) u90 90) u106 106),(R Z4118 u76 76),(R (R Z7042 u10 10) u82 82),(R (R (R (R Z508 u76 76) u78 78) u90 90) u106 106)⟩,⟨Z1500,(R (R Z4793 u22 22) u72 72),Z7852,Z1500⟩,⟨(R u49 Z2598 49),(R Z5306 u20 20),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R (R Z3316 u112 112) u120 120),(R (R Z6178 u82 82) u88 88),(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4251 u20 20),(R Z7149 u10 10),(R u79 Z748 79)⟩,⟨(R Z1787 u36 36),(R (R Z4922 u20 20) u76 76),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u63 Z2814 63),(R Z5440 u120 120),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3543,(R Z6396 u88 88),Z3543,Z3543⟩⟩,⟨⟨Z1063,Z4452,(R Z7268 u82 82),Z1063⟩,⟨Z2096,(R (R Z5058 u20 20) u78 78),Z2096,Z2096⟩,⟨(R u127 Z3061 127),(R Z5692 u106 106),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z3745,(R Z6611 u44 44),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3808,(R Z6679 u44 44),(R u1 Z12 1)⟩,⟨Z1142,Z4507,Z7352,Z1142⟩,⟨Z2153,(R (R (R Z5084 u22 22) u78 78) u112 112),Z2153,Z2153⟩,⟨Z3108,(R Z5744 u120 120),Z3108,Z3108⟩⟩,⟨⟨Z249,(R Z4032 u72 72),Z6880,Z249⟩,⟨Z1389,(R (R (R Z4734 u20 20) u72 72) u76 76),(R Z7692 u44 44),Z1389⟩,⟨(R u49 Z2510 49),(R (R Z5214 u20 20) u103 103),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3222,(R Z6035 u82 82),Z3222,Z3222⟩⟩,⟨⟨(R Z586 u10 10),(R (R Z4164 u78 78) u106 106),(R (R Z7084 u10 10) u88 88),(R Z586 u10 10)⟩,⟨Z1553,(R Z4837 u72 72),Z1553,Z1553⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z5346 u22 22),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3378,(R Z6221 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4302 u22 22) u120 120),(R Z7184 u82 82),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 (R u100 Z1862 100) 104),(R (R Z4951 u22 22) u76 76),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u49 Z2930 49),(R Z5488 u106 106),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3614,Z6482,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z35,Z3854,Z6720,Z35⟩,⟨Z1202,Z4546,(R Z7497 u88 88),Z1202⟩,⟨Z2241,(R (R Z5124 u78 78) u120 120),Z2241,Z2241⟩,⟨Z3124,(R (R Z5834 u103 103) u112 112),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4060 u22 22) u76 76),(R Z6915 u82 82),(R u79 Z340 79)⟩,⟨Z1427,(R (R Z4755 u72 72) u78 78),Z7746,Z1427⟩,⟨(R u113 Z2534 113),(R Z5253 u20 20),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3247 63),(R Z6112 u10 10),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4191 u20 20) u22 22),(R Z7105 u10 10),(R u79 Z657 79)⟩,⟨Z1644,(R (R (R Z4885 u72 72) u106 106) u112 112),Z1644,Z1644⟩,⟨(R u49 Z2719 49),(R (R Z5370 u22 22) u120 120),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3455,Z6310,Z3455,Z3455⟩⟩,⟨⟨Z952,Z4327,(R (R Z7222 u44 44) u82 82),Z952⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z4990 u76 76),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u26 Z2978 26),Z5596,(R u26 Z2978 26),(R u26 Z2978 26)⟩,⟨Z3649,Z6548,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3880,(R Z6746 u10 10),(R u1 Z91 1)⟩,⟨Z1287,(R (R Z4657 u106 106) u112 112),(R Z7538 u88 88),Z1287⟩,⟨Z2342,(R (R (R Z5165 u78 78) u103 103) u106 106),Z2342,Z2342⟩,⟨(R u127 Z3164 127),(R (R Z5869 u112 112) u120 120),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4092 u76 76) u103 103),Z7005,(R u65 Z434 65)⟩,⟨Z1479,(R (R Z4778 u20 20) u72 72),(R Z7789 u44 44),Z1479⟩,⟨(R u49 Z2551 49),(R (R Z5291 u20 20) u103 103),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3266 63),(R (R Z6150 u10 10) u44 44),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4238 u20 20) u112 112),(R Z7126 u10 10),(R u15 Z730 15)⟩,⟨Z1712,(R (R Z4908 u76 76) u78 78),Z1712,Z1712⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z5410 u22 22),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3501,(R Z6368 u88 88),Z3501,Z3501⟩⟩,⟨⟨(R (R Z1022 u82 82) u88 88),Z4361,(R Z7246 u82 82),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u102 Z1970 102),(R (R (R Z5038 u76 76) u106 106) u112 112),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u63 Z3024 63),Z5652,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3703,Z6572,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z3982 u20 20) u72 72),Z6831,(R (R Z165 u20 20) u36 36)⟩,⟨(R u26 (R Z1314 u10 10) 26),(R Z4696 u112 112),(R Z7592 u44 44),(R u26 (R Z1314 u10 10) 26)⟩,⟨(R Z2369 u38 38),(R Z5192 u78 78),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3200,Z6000,Z3200,Z3200⟩⟩,⟨⟨Z512,(R (R Z4123 u20 20) u78 78),(R (R Z7047 u10 10) u82 82),Z512⟩,⟨(R u26 Z1506 26),(R (R Z4797 u22 22) u72 72),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2622 113),(R (R Z5310 u20 20) u120 120),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3320,(R Z6195 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z754 79),(R Z4262 u22 22),(R Z7160 u10 10),(R u79 Z754 79)⟩,⟨(R u100 Z1800 100),(R (R (R Z4930 u20 20) u76 76) u106 106),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u127 Z2847 127),(R Z5447 u106 106),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3551,Z6411,Z3551,Z3551⟩⟩,⟨⟨Z1072,(R Z4460 u120 120),(R Z7282 u82 82),Z1072⟩,⟨Z2105,(R (R (R Z5065 u20 20) u78 78) u103 103),Z2105,Z2105⟩,⟨Z3071,(R Z5704 u112 112),Z3071,Z3071⟩,⟨Z3759,Z6618,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3816,(R Z6688 u44 44),(R u65 Z20 65)⟩,⟨Z1167,(R Z4524 u103 103),Z7412,Z1167⟩,⟨Z2189,(R Z5089 u78 78),Z2189,Z2189⟩,⟨Z3112,(R Z5751 u120 120),Z3112,Z3112⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4040 u72 72) u120 120),(R Z6889 u10 10),(R (R Z272 u22 22) u38 38)⟩,⟨Z1394,(R (R Z4739 u72 72) u76 76),Z7701,Z1394⟩,⟨(R u49 Z2520 49),(R (R Z5219 u20 20) u120 120),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3226,Z6062,Z3226,Z3226⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4174 u78 78) u112 112),(R (R Z7089 u10 10) u88 88),(R Z590 u44 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z4846 u72 72) u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u100 Z2687 100),(R Z5350 u22 22),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3395,(R Z6228 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4306 u22 22),(R Z7198 u82 82),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1871,(R (R Z4958 u76 76) u103 103),Z1871,Z1871⟩,⟨(R u113 Z2946 113),(R Z5492 u106 106),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3618,Z6504,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,(R (R Z6731 u10 10) u82 82),(R u1 Z41 1)⟩,⟨Z1235,Z4552,(R Z7512 u88 88),Z1235⟩,⟨Z2300,(R (R Z5131 u78 78) u106 106),Z2300,Z2300⟩,⟨(R u63 Z3128 63),(R (R Z5844 u106 106) u120 120),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z356,(R Z4070 u76 76),Z6943,Z356⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z4763 u72 72) u78 78),Z7757,(R (R Z1443 u76 76) u90 90)⟩,⟨(R u113 Z2538 113),(R Z5257 u20 20),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3251 127),(R Z6120 u10 10),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z679,(R Z4204 u20 20),(R Z7110 u10 10),Z679⟩,⟨Z1655,(R (R Z4894 u72 72) u112 112),Z1655,Z1655⟩,⟨(R u113 Z2732 113),(R (R (R Z5394 u22 22) u103 103) u120 120),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3462,Z6336,Z3462,Z3462⟩⟩,⟨⟨Z965,(R Z4342 u106 106),(R Z7228 u82 82),Z965⟩,⟨(R u102 Z1958 102),(R (R Z4998 u76 76) u112 112),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2986,Z5606,Z2986,Z2986⟩,⟨Z3665,Z6555,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3884,(R Z6760 u82 82),(R u65 Z116 65)⟩,⟨(R u26 Z1293 26),(R (R Z4662 u106 106) u120 120),(R Z7561 u88 88),(R u26 Z1293 26)⟩,⟨Z2347,(R (R (R Z5174 u78 78) u106 106) u112 112),Z2347,Z2347⟩,⟨Z3182,Z5874,Z3182,Z3182⟩⟩,⟨⟨(R u65 Z446 65),(R Z4098 u76 76),Z7031,(R u65 Z446 65)⟩,⟨Z1483,(R (R Z4782 u20 20) u72 72),(R Z7811 u44 44),Z1483⟩,⟨(R u113 Z2572 113),(R (R (R Z5295 u20 20) u106 106) u120 120),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3270 63),(R Z6159 u10 10),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4242 u20 20) u120 120),(R (R Z7132 u10 10) u44 44),(R u15 Z735 15)⟩,⟨(R Z1736 u36 36),(R (R (R Z4914 u76 76) u78 78) u106 106),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u102 Z2787 102),(R (R Z5414 u22 22) u112 112),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3519,(R Z6380 u88 88),Z3519,Z3519⟩⟩,⟨⟨(R Z1045 u22 22),Z4368,(R Z7253 u82 82),(R Z1045 u22 22)⟩,⟨(R Z2001 u40 40),(R (R Z5047 u76 76) u112 112),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z3036 63),(R Z5660 u120 120),(R u63 Z3036 63),(R u63 Z3036 63)⟩,⟨Z3716,Z6587,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z3992 u72 72),Z6837,(R u1 Z200 1)⟩,⟨Z1361,(R (R Z4710 u112 112) u120 120),(R Z7638 u44 44),Z1361⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5197 u20 20) u22 22),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3208,Z6015,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4127 u22 22) u78 78),(R (R Z7051 u10 10) u82 82),(R u15 Z519 15)⟩,⟨(R u26 Z1513 26),(R Z4802 u72 72),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2633 113),(R Z5315 u22 22),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3325,(R Z6202 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z759 15),(R Z4270 u22 22),(R (R Z7164 u10 10) u44 44),(R u15 Z759 15)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R (R Z4936 u20 20) u76 76),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨Z2863,Z5453,Z2863,Z2863⟩,⟨Z3572,Z6420,Z3572,Z3572⟩⟩,⟨⟨Z1111,Z4470,(R (R Z7286 u44 44) u82 82),Z1111⟩,⟨Z2121,(R (R (R Z5069 u20 20) u78 78) u112 112),Z2121,Z2121⟩,⟨(R Z3092 u44 44),(R (R Z5728 u103 103) u112 112),(R Z3092 u44 44),(R Z3092 u44 44)⟩,⟨Z3763,Z6624,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3828,Z6700,(R u65 Z24 65)⟩,⟨(R Z1176 u88 88),Z4532,Z7445,(R Z1176 u88 88)⟩,⟨(R Z2212 u44 44),(R Z5097 u78 78),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3116,(R (R (R Z5819 u103 103) u106 106) u112 112),Z3116,Z3116⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4048 u72 72),(R Z6897 u10 10),(R (R Z294 u72 72) u78 78)⟩,⟨Z1400,(R (R Z4746 u72 72) u76 76),Z7727,Z1400⟩,⟨(R u113 Z2526 113),(R (R Z5240 u20 20) u106 106),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3232 63),Z6087,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4181 u78 78),(R (R Z7093 u10 10) u88 88),(R u15 Z620 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z4853 u72 72),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2695 u120 120),(R (R Z5359 u22 22) u112 112),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3433,Z6256,Z3433,Z3433⟩⟩,⟨⟨Z917,(R Z4312 u22 22),(R (R Z7203 u82 82) u88 88),Z917⟩,⟨(R Z1893 u38 38),(R Z4964 u76 76),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2955 113),(R Z5504 u112 112),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3633,Z6527,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,(R Z6737 u10 10),(R u65 Z63 65)⟩,⟨Z1273,(R (R Z4634 u103 103) u112 112),(R Z7519 u88 88),Z1273⟩,⟨Z2304,(R Z5137 u78 78),Z2304,Z2304⟩,⟨(R u63 Z3140 63),(R (R Z5848 u106 106) u112 112),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4075 u76 76),(R Z6977 u44 44),(R Z375 u40 40)⟩,⟨Z1465,(R (R Z4767 u72 72) u78 78),(R Z7761 u44 44),Z1465⟩,⟨(R u49 Z2543 49),(R Z5263 u20 20),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3255 127),(R Z6130 u10 10),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z692 u10 10),(R Z4209 u20 20),(R Z7115 u10 10),(R Z692 u10 10)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4899 u72 72) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2743 113),(R (R (R Z5400 u22 22) u106 106) u120 120),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3467,(R Z6350 u88 88),Z3467,Z3467⟩⟩,⟨⟨Z1004,Z4348,(R Z7236 u82 82),Z1004⟩,⟨(R u104 (R u102 Z1962 102) 104),(R (R Z5005 u76 76) u106 106),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R Z3013 u90 90),(R (R Z5634 u106 106) u112 112),(R Z3013 u90 90),(R Z3013 u90 90)⟩,⟨Z3680,Z6562,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3930,Z6777,(R u65 Z127 65)⟩,⟨(R u26 Z1301 26),(R Z4672 u106 106),Z7567,(R u26 Z1301 26)⟩,⟨Z2352,(R (R Z5183 u78 78) u112 112),Z2352,Z2352⟩,⟨Z3189,Z5930,Z3189,Z3189⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4110 u76 76) u120 120),(R (R Z7038 u10 10) u82 82),(R u65 Z452 65)⟩,⟨Z1495,(R (R Z4787 u22 22) u72 72),(R Z7836 u44 44),Z1495⟩,⟨Z2594,(R Z5302 u20 20),Z2594,Z2594⟩,⟨(R u63 Z3274 63),(R Z6166 u10 10),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4247 u20 20),(R Z7136 u10 10),(R u79 Z743 79)⟩,⟨Z1765,(R (R (R Z4918 u76 76) u78 78) u120 120),Z1765,Z1765⟩,⟨(R u102 Z2799 102),Z5431,(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3536,(R Z6386 u88 88),Z3536,Z3536⟩⟩,⟨⟨Z1052,(R Z4440 u103 103),(R (R Z7260 u44 44) u82 82),Z1052⟩,⟨Z2086,(R (R Z5054 u76 76) u120 120),Z2086,Z2086⟩,⟨(R u127 Z3050 127),(R Z5685 u103 103),(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3724,Z6596,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4004 u72 72),Z6845,(R u65 Z221 65)⟩,⟨Z1366,(R Z4718 u112 112),Z7648,Z1366⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5203 u20 20) u22 22),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3213,Z6022,Z3213,Z3213⟩⟩,⟨⟨(R u15 Z531 15),(R Z4140 u78 78),(R Z7058 u10 10),(R u15 Z531 15)⟩,⟨Z1530,(R Z4811 u72 72),Z1530,Z1530⟩,⟨Z2645,(R (R Z5323 u22 22) u112 112),Z2645,Z2645⟩,⟨Z3351,(R Z6212 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4288 u22 22) u106 106),(R Z7168 u10 10),(R u15 Z763 15)⟩,⟨(R u100 Z1853 100),(R (R Z4941 u22 22) u76 76),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2877,Z5459,Z2877,Z2877⟩,⟨Z3579,Z6438,Z3579,Z3579⟩⟩,⟨⟨(R (R Z1124 u82 82) u88 88),Z4492,(R Z7290 u82 82),(R (R Z1124 u82 82) u88 88)⟩,⟨(R Z2130 u106 106),(R (R Z5073 u22 22) u78 78),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3096 u44 44),(R Z5733 u106 106),(R Z3096 u44 44),(R Z3096 u44 44)⟩,⟨Z3769,Z6659,Z3769,Z3769⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34426 ok34426)
