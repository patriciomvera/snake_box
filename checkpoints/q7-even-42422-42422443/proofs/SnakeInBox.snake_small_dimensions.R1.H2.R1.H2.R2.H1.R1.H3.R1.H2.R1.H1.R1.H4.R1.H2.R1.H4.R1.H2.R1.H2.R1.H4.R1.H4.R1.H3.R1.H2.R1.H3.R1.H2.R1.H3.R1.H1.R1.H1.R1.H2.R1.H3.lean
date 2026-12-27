import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s11746 : Store4 := (node (node (node (node (node (lf 155655) (lf 14631485651) (lf 3514795) (lf 7248535560)) (node (lf 1826971) (lf 794719) (lf 117657408552976) (lf 101162854842380)) (node (lf 1523891) (lf 66528440295513) (lf 13825065000) (lf 97864320352306)) (node (lf 1581217) (lf 3219847) (lf 12482936890) (lf 1581217))) (node (node (lf 1171471) (lf 64327672045637) (lf 3506545) (lf 14966030404)) (node (lf 319523) (lf 942187) (lf 85767544438812) (lf 91267250044948)) (node (lf 1515577) (lf 8389615707) (lf 1116998268757737516) (lf 111056849027140)) (node (lf 1753287) (lf 3490079) (lf 13690896460) (lf 1753287))) (node (node (lf 5838921751) (lf 66526963769429) (lf 3383707) (lf 101158827950088)) (node (lf 1333122668064743462) (lf 68726792233005) (lf 8265006121918684200988) (lf 6979878932)) (node (lf 11584834533905444192282) (lf 1007735) (lf 1135009369000722484) (lf 115456506396754)) (node (lf 42336231399437) (lf 3350935) (lf 16107044948) (lf 42336231399437))) (node (node (lf 14698127515) (lf 53332555816989) (lf 918813493921382416) (lf 115454224400392)) (node (lf 12953444497) (lf 7852679251) (lf 1008892084881096732) (lf 7453313359374526644262)) (node (lf 16912957596) (lf 8658067521) (lf 1135020364117164084) (lf 16912957596)) (node (lf 13893214353) (lf 3260747) (lf 138554572243056) (lf 13893214353)))) (node (node (node (lf 22541129293831) (lf 48933972369477) (lf 3309923) (lf 14966030348)) (node (lf 4362346525) (lf 1843423) (lf 138548129792016) (lf 7248314380)) (node (lf 64325255864341) (lf 66527500640313) (lf 16107044904) (lf 101161244327992)) (node (lf 614467) (lf 3211529) (lf 112163071557696) (lf 614467))) (node (node (lf 11745239183) (lf 65426915254343) (lf 3277175) (lf 108858899685446)) (node (lf 30239724216359) (lf 7047274535) (lf 10469408796) (lf 945853783786012692)) (node (lf 35737953558569) (lf 16980598971) (lf 14362001452) (lf 115454895603780)) (node (lf 58829979623499) (lf 3391789) (lf 136353133035596) (lf 58829979623499))) (node (node (lf 14564139159) (lf 16711950553) (lf 138546787024931) (lf 4563566600)) (node (lf 90068884532266470469812234) (lf 7584211023) (lf 119857237147676) (lf 972892974139195412)) (node (lf 12550824091) (lf 2105595) (lf 688180) (lf 12550824091)) (node (lf 59929625468997) (lf 3473729) (lf 123159664394326) (lf 59929625468997))) (node (node (lf 10478164982626875817996) (lf 68725718605853) (lf 783705503489703952) (lf 101158828015628)) (node (lf 12886327440) (lf 68727597867061) (lf 9298167905236374257692) (lf 91267250290726)) (node (lf 516151) (lf 8657969249) (lf 1135030259721961524) (lf 516151)) (node (lf 16175079629) (lf 3211609) (lf 1117004865827668044) (lf 16175079629)))) (node (node (node (lf 145138219352073) (lf 64327672045651) (lf 3244397) (lf 14965833748)) (node (lf 6510092321) (lf 1843297) (lf 1116971880478834704) (lf 115455700910092)) (node (lf 31339772796967) (lf 140754200477912) (lf 123151745450024) (lf 909828286778523704)) (node (lf 178126521409602) (lf 3457297) (lf 119859653066816) (lf 178126521409602))) (node (node (lf 1224996691971768328) (lf 118211661586583) (lf 3187075) (lf 111058459811914)) (node (lf 12215238823) (lf 1621361843598311464) (lf 981870486713958428) (lf 945857082320945172)) (node (lf 66524816023605) (lf 114852675792889672658419804) (lf 16912449580) (lf 6980075588)) (node (lf 119860593524939) (lf 3277107) (lf 119860592590926) (lf 119860593524939))) (node (node (lf 14497022102) (lf 104576584825608357357895706) (lf 15033172003) (lf 91266713174024)) (node (lf 164933992292394) (lf 16040714415) (lf 138548935098396) (lf 6980075540)) (node (lf 138001260109979) (lf 2056439) (lf 16643981364) (lf 138001260109979)) (node (lf 1679562) (lf 3178821) (lf 123159932829786) (lf 1679562))) (node (node (lf 270363) (lf 68725987057741) (lf 79170474770448) (lf 91266444738572)) (node (lf 1466419) (lf 8121147479) (lf 426024) (lf 828755796904312874)) (node (lf 1564855) (lf 17249050865) (lf 112162400469046) (lf 1564855)) (node (lf 131956429406412) (lf 3244381) (lf 1008919572671791182) (lf 131956429406412)))) (node (node (node (lf 24740957921293) (lf 64327135158293) (lf 3408241) (lf 14966030356)) (node (lf 1319057) (lf 12987084341976450695200) (lf 9150593946049359642640) (lf 7785480204)) (node (lf 7010591510958326464662) (lf 140754200232120) (lf 864791188308672556) (lf 101162855137336)) (node (lf 12027736546106338197510) (lf 3391773) (lf 138551351017536) (lf 12027736546106338197510))) (node (node (lf 46732801122323) (lf 1777753) (lf 3441021) (lf 7248535644)) (node (lf 31338833174537) (lf 62129722712109) (lf 100066027552796) (lf 101162854842388)) (node (lf 136902151184567) (lf 14020088513050675347548) (lf 138546787287084) (lf 111057654480970)) (node (lf 14631420107) (lf 3359035) (lf 138552290541646) (lf 14631420107))) (node (node (lf 3959660571) (lf 1126021967331803290) (lf 85771570872336) (lf 101159633616904)) (node (lf 11745452199) (lf 1657395039200723052) (lf 9298077833243826683932) (lf 6789167522324991524902)) (node (lf 16980074653) (lf 9445859000902036996286) (lf 1080976068271767604) (lf 16980074653)) (node (lf 13893198023) (lf 3293509) (lf 131956428636256) (lf 13893198023))) (node (node (lf 1319063) (lf 51132995575837) (lf 105562780467216) (lf 909828284765110284)) (node (lf 92487031301390908245950482) (lf 16712130775) (lf 12482723880) (lf 97864320057394)) (node (lf 1441222253865320504) (lf 17249018081) (lf 138550679928886) (lf 1441222253865320504)) (node (lf 131956429389968) (lf 3408225) (lf 1135026961187029076) (lf 131956429389968))))) (node (node (node (node (lf 9518817198302440800262) (lf 1753299) (lf 3539297) (lf 7785406472)) (node (lf 1237135) (lf 778331) (lf 123154966773776) (lf 111055641018380)) (node (lf 31339638579221) (lf 66528306077785) (lf 688168) (lf 97864320385074)) (node (lf 2105537) (lf 3285391) (lf 123157785346106) (lf 2105537))) (node (node (lf 1140973579) (lf 51132995510293) (lf 3539313) (lf 7248535620)) (node (lf 352291) (lf 13060808272824844697634) (lf 1008892084880736284) (lf 828755793682972692)) (node (lf 35737953558581) (lf 8389615675) (lf 13690830892) (lf 111057654333508)) (node (lf 14362984647) (lf 3162407) (lf 117661435084876) (lf 14362984647))) (node (node (lf 1499287) (lf 1549291054346977364) (lf 3506559) (lf 6979420168)) (node (lf 1400875) (lf 13429788193594314408012) (lf 112160655638556) (lf 7785185300)) (node (lf 11585104751532957909018) (lf 1007727) (lf 12885426228) (lf 7785480284)) (node (lf 59929625469003) (lf 3375425) (lf 16643981396) (lf 59929625469003))) (node (node (lf 14698373275) (lf 51133398294605) (lf 79170474672144) (lf 7785185288)) (node (lf 16174817455) (lf 7852679219) (lf 1134992876326518812) (lf 828753598149492774)) (node (lf 16913006748) (lf 8658034801) (lf 119852807913524) (lf 16913006748)) (node (lf 16175079631) (lf 3359055) (lf 138555109113976) (lf 16175079631)))) (node (node (node (lf 145136608681990) (lf 64327403610195) (lf 3178857) (lf 7248535564)) (node (lf 6509830173) (lf 1827035) (lf 918813494458548240) (lf 111056849027084)) (node (lf 1387172460663054386) (lf 113643749955258445950943288) (lf 16643981352) (lf 101162049634360)) (node (lf 680003) (lf 3326217) (lf 113262583201856) (lf 680003))) (node (node (lf 13892968591) (lf 103367511432038939215052822) (lf 3424633) (lf 108859436556358)) (node (lf 88859811084653856798556166) (lf 66527500754985) (lf 918820090991247388) (lf 97863514603540)) (node (lf 66524816023607) (lf 16846119099) (lf 15033172012) (lf 115455700910148)) (node (lf 99739700883462732043010058) (lf 3522861) (lf 138552156323916) (lf 99739700883462732043010058))) (node (node (lf 14564139169) (lf 136354476007638) (lf 138546787147828) (lf 115454224007176)) (node (lf 1425579) (lf 7449731119) (lf 123155772080156) (lf 115454895603732)) (node (lf 16845856947) (lf 2105591) (lf 14630469684) (lf 16845856947)) (node (lf 51132458639373) (lf 3506497) (lf 131955757547606) (lf 51132458639373))) (node (node (lf 10478164980977407000588) (lf 53332555767885) (lf 837748699420852240) (lf 6979485708)) (node (lf 16107700398) (lf 66528305913909) (lf 360488) (lf 945847188998209574)) (node (lf 516143) (lf 8657969217) (lf 1135039055815114804) (lf 516143)) (node (lf 15101173905) (lf 3359067) (lf 1135019264605585484) (lf 15101173905)))) (node (node (node (lf 2885787659) (lf 51132995624981) (lf 3309933) (lf 122609103093780)) (node (lf 1319069) (lf 12987084341976450695256) (lf 1134986279256752144) (lf 6980075532)) (node (lf 65424633258007) (lf 140754200477880) (lf 136347495596072) (lf 909828287046959160)) (node (lf 1459212463857246274) (lf 3490065) (lf 123158187999296) (lf 1459212463857246274))) (node (node (lf 1187983) (lf 135804116164759) (lf 3219847) (lf 122609640112210)) (node (lf 1425575) (lf 7315742795) (lf 1008892084880834588) (lf 101161244229652)) (node (lf 66524279119913) (lf 14020102025499227619436) (lf 112155823800364) (lf 7248511044)) (node (lf 119860593524939) (lf 3424565) (lf 123159127523406) (lf 119860593524939))) (node (node (lf 118759605141654) (lf 138003407855771) (lf 15033172035) (lf 828755793682972680)) (node (lf 1351139264859291660) (lf 1974385) (lf 918820091528314908) (lf 7785381908)) (node (lf 9224227823600260169882) (lf 2056431) (lf 16912449588) (lf 9224227823600260169882)) (node (lf 1695823) (lf 3195205) (lf 131956025983066) (lf 1695823))) (node (node (lf 221199) (lf 53332555702301) (lf 981863889644191760) (lf 91266713174028)) (node (lf 32439284441139) (lf 7986896983) (lf 5637570600) (lf 828760194950823986)) (node (lf 1564847) (lf 17249050849) (lf 12214501430) (lf 1564847)) (node (lf 123159128408208) (lf 3277149) (lf 1135020364117213262) (lf 123159128408208)))) (node (node (node (lf 42333143965709) (lf 64327403610181) (lf 3441009) (lf 14966226964)) (node (lf 1581217) (lf 12987084341976450662432) (lf 85765396955164) (lf 828753594659684372)) (node (lf 9076653869361651925142) (lf 2056315) (lf 100061195714604) (lf 101162318364728)) (node (lf 12027736550504384708614) (lf 3490077) (lf 918839882737614912) (lf 12027736550504384708614))) (node (node (lf 46732801187861) (lf 53332287348821) (lf 3473789) (lf 14966227036)) (node (lf 57728185999399) (lf 68727060930637) (lf 819740899725983772) (lf 115454224400404)) (node (lf 16711622839) (lf 14020102025498824900700) (lf 112161863598126) (lf 111057922916426)) (node (lf 1679437) (lf 3391803) (lf 14362001492) (lf 1679437))) (node (node (lf 6107144219) (lf 53332555817045) (lf 702640712344371216) (lf 909828284765110280)) (node (lf 11745419407) (lf 1657395039200723048) (lf 927827290783072284) (lf 765703203097755686)) (node (lf 16980123805) (lf 8658067577) (lf 1135019264605519924) (lf 16980123805)) (node (lf 8781650092016033906830) (lf 3342661) (lf 136354475212896) (lf 8781650092016033906830))) (node (node (lf 1319055) (lf 68725718556701) (lf 8265006115321614434320) (lf 101161244229644)) (node (lf 92487031319406406267060242) (lf 16712130743) (lf 12885426216) (lf 891810590539431986)) (node (lf 11806492703664705568800) (lf 17249018049) (lf 1116992771199762486) (lf 11806492703664705568800)) (node (lf 1728595) (lf 3440993) (lf 1135030259721961556) (lf 1728595))))) (node (node (node (node (lf 2617319431) (lf 1786067) (lf 3162467) (lf 6375899148)) (node (lf 8191210140627507527822) (lf 778327) (lf 131951059927056) (lf 6174572556)) (node (lf 64325255864371) (lf 66528306077753) (lf 14630469672) (lf 909828284765208632)) (node (lf 565315) (lf 3293443) (lf 131953878499386) (lf 565315))) (node (node (lf 5301739535) (lf 64327672045589) (lf 3277173) (lf 7785406532)) (node (lf 417827) (lf 7986815079) (lf 10469343260) (lf 93466273333268)) (node (lf 31339772813353) (lf 8255135803) (lf 13825065004) (lf 111057922768964)) (node (lf 1663051) (lf 3424553) (lf 123158993305676) (lf 1663051))) (node (node (lf 1761431) (lf 15101272279) (lf 3539327) (lf 7247855624)) (node (lf 32438747504683) (lf 13429734148749316948012) (lf 10469670940) (lf 108859436351508)) (node (lf 11585104751532957843482) (lf 974959) (lf 13690830900) (lf 7785513064)) (node (lf 51132458688525) (lf 3408193) (lf 16912449620) (lf 51132458688525))) (node (node (lf 1286173) (lf 68725718605909) (lf 9664036880) (lf 115456506216456)) (node (lf 16174669969) (lf 7986896947) (lf 8265123215508996046876) (lf 828753598686363686)) (node (lf 532543) (lf 8658034785) (lf 1080983764853276724) (lf 532543)) (node (lf 15101190289) (lf 3277139) (lf 981896874993287244) (lf 15101190289)))) (node (node (node (lf 1188972292932182022) (lf 48933972369429) (lf 3211625) (lf 7785406476)) (node (lf 4362346513) (lf 1827031) (lf 963849490866536464) (lf 111057654333452)) (node (lf 1387172460663054356) (lf 113643749955258445950812216) (lf 16912449576) (lf 101162318069816)) (node (lf 1459212463857246274) (lf 3375377) (lf 12885590080) (lf 1459212463857246274))) (node (node (lf 1187857) (lf 119311441748167) (lf 3449251) (lf 122609103241290)) (node (lf 88859811120682653817520134) (lf 66528037642281) (lf 927827290380206108) (lf 97864319909908)) (node (lf 66524279136297) (lf 2072701) (lf 16107044908) (lf 115456506216516)) (node (lf 99740291179273090748661770) (lf 3522863) (lf 13825114190) (lf 99740291179273090748661770))) (node (node (lf 12349341846) (lf 51133398278219) (lf 12885426211) (lf 7784792072)) (node (lf 1523883) (lf 16175194319) (lf 131951865233436) (lf 115456506216468)) (node (lf 16845856939) (lf 2105583) (lf 15033172020) (lf 16845856939)) (node (lf 59928551661581) (lf 3522881) (lf 136353804124246) (lf 59928551661581))) (node (node (lf 10478164982626875768844) (lf 68725987057749) (lf 9664102416) (lf 7784792076)) (node (lf 16107552912) (lf 68727329169461) (lf 112155286667304) (lf 91266713714726)) (node (lf 1581247) (lf 8657838145) (lf 105565330604086) (lf 1581247)) (node (lf 16174915729) (lf 3391835) (lf 8265123241897275113548) (lf 16174915729)))) (node (node (node (lf 5033271307) (lf 64327135158341) (lf 3285391) (lf 122609640030228)) (node (lf 10805813393) (lf 12986944728738600517664) (lf 8265105194513416765456) (lf 7248510988)) (node (lf 93696104730989123407855638) (lf 136905708208312) (lf 426028) (lf 945857084602859576)) (node (lf 1630279) (lf 3522833) (lf 131954281152576) (lf 1630279))) (node (node (lf 1319057) (lf 9076798002144061472918) (lf 3391869) (lf 115455969452114)) (node (lf 1491111) (lf 7315742763) (lf 1080949679992504348) (lf 101162049536020)) (node (lf 66524816023593) (lf 14020102025499227619420) (lf 113255335444524) (lf 7785381956)) (node (lf 13826097355) (lf 3424567) (lf 131955220676686) (lf 13826097355))) (node (node (lf 14497022112) (lf 999919527894007962) (lf 702640709391581200) (lf 93465468026888)) (node (lf 1433647) (lf 70926084186217) (lf 8043699236229295472668) (lf 7785480212)) (node (lf 12953542813) (lf 2056415) (lf 112155823800372) (lf 12953542813)) (node (lf 12322920488879339945998) (lf 3227973) (lf 136354072559706) (lf 12322920488879339945998))) (node (node (lf 86441664369572614215221262) (lf 68725987057693) (lf 1080943082922737680) (lf 97864319909900)) (node (lf 32439150206995) (lf 7986667575) (lf 12214255656) (lf 828760195756130354)) (node (lf 1581121) (lf 17249050817) (lf 131953610063926) (lf 1581121)) (node (lf 131955221430416) (lf 3318163) (lf 1135024762163740756) (lf 131955221430416)))) (node (node (node (lf 42334217707533) (lf 48933972254741) (lf 3457393) (lf 111057050353732)) (node (lf 1843361) (lf 17248821465) (lf 10469310492) (lf 91264028819476)) (node (lf 9076653869361651826838) (lf 8389615731) (lf 1116992771199516716) (lf 101162855235640)) (node (lf 14362984647) (lf 3522845) (lf 1116998268757901376) (lf 14362984647))) (node (node (lf 1243039680132456466) (lf 66526426882133) (lf 3506557) (lf 7785513055)) (node (lf 57727112241161) (lf 68727060930605) (lf 837755298235498524) (lf 118753161936916)) (node (lf 16711688377) (lf 17181942010) (lf 11677630510) (lf 972892976018292818)) (node (lf 51132458688581) (lf 3506491) (lf 14630469716) (lf 51132458688581))) (node (node (lf 6107389979) (lf 53332555817037) (lf 79168327188496) (lf 101162317971464)) (node (lf 131403384938639) (lf 1974511) (lf 963856087936303132) (lf 801732000922091558)) (node (lf 12886425756) (lf 8658067569) (lf 981897974504865844) (lf 12886425756)) (node (lf 15101190349) (lf 3162439) (lf 138553498501216) (lf 15101190349))) (node (node (lf 1826977) (lf 68725718491165) (lf 112159850332176) (lf 101162049536012)) (node (lf 12483739827) (lf 16577650871) (lf 105558753935400) (lf 945853786067976242)) (node (lf 1441222253865320480) (lf 3162371) (lf 1135007169977679926) (lf 1441222253865320480)) (node (lf 102158438020456222141603906) (lf 3473761) (lf 9298167939321234718810) (lf 102158438020456222141603906))))) (node (node (node (node (lf 4764803079) (lf 14631485651) (lf 3260771) (lf 6376095756)) (node (lf 2214830097) (lf 778319) (lf 136349106503696) (lf 6979878924)) (node (lf 64324987412501) (lf 66528305946681) (lf 15033172008) (lf 945857082321043512)) (node (lf 581699) (lf 3178761) (lf 138550948364346) (lf 581699))) (node (node (lf 5301985295) (lf 64327135043605) (lf 3252619) (lf 122608834805830)) (node (lf 1368103) (lf 7047274567) (lf 837755296490618908) (lf 97861098684436)) (node (lf 66524279136309) (lf 16980599003) (lf 688172) (lf 972892974139195460)) (node (lf 50033081294923) (lf 3162411) (lf 131955086458956) (lf 50033081294923))) (node (node (lf 14429905047) (lf 16711885015) (lf 918820090991108124) (lf 101158828015624)) (node (lf 90068884478223274941366282) (lf 13429788191944845393964) (lf 117658213859356) (lf 111058459639828)) (node (lf 12550824107) (lf 115457138689183988937637950) (lf 13825065012) (lf 12550824107)) (node (lf 59928551710733) (lf 3440961) (lf 119861129461846) (lf 59928551710733))) (node (node (lf 10478164982626875818004) (lf 51133398294557) (lf 79170474704912) (lf 7248609288)) (node (lf 16174817425) (lf 68727597867093) (lf 9298140883638609985564) (lf 945847186716393510)) (node (lf 516155) (lf 8658034753) (lf 1135026961187029044) (lf 516155)) (node (lf 16174932113) (lf 3424599) (lf 1008918473160163404) (lf 16174932113)))) (node (node (node (lf 145138219294726) (lf 51132995625029) (lf 3342697) (lf 6375899156)) (node (lf 6509830161) (lf 1827023) (lf 1008885487811330064) (lf 111057922768908)) (node (lf 1499191) (lf 113643749955258445145505848) (lf 119852807913512) (lf 101162854940728)) (node (lf 178125984538690) (lf 3408145) (lf 117660629778496) (lf 178125984538690))) (node (node (lf 1224996691971784716) (lf 135804250415315) (lf 3539321) (lf 111057922941002)) (node (lf 12215238823) (lf 1621357445551800360) (lf 85767544537116) (lf 101159633616916)) (node (lf 35737953542185) (lf 68727329366109) (lf 16643981356) (lf 118755041148996)) (node (lf 120410416455883) (lf 3162419) (lf 117661569302606) (lf 120410416455883))) (node (node (lf 14496825494) (lf 104576584825608357357961242) (lf 12885450816) (lf 765703198936973320)) (node (lf 59926403964941) (lf 16175194287) (lf 136349911810076) (lf 118755041148948)) (node (lf 16845856923) (lf 2105567) (lf 16107044916) (lf 16845856923)) (node (lf 59929625468941) (lf 3547567) (lf 138552827412566) (lf 59929625468941))) (node (node (lf 10738704538) (lf 53332555767837) (lf 927820693310439440) (lf 828753594659684364)) (node (lf 16107700368) (lf 13724936103172250681428) (lf 5637505064) (lf 801734199945347114)) (node (lf 1564859) (lf 17249050873) (lf 864791189650931766) (lf 1564859)) (node (lf 16175079569) (lf 3490139) (lf 9298276018015710412876) (lf 16175079569)))) (node (node (node (lf 5033517067) (lf 46734814781461) (lf 3375473) (lf 6376095764)) (node (lf 15100813469) (lf 106390194929471084095537184) (lf 9150548910053085855760) (lf 7248609292)) (node (lf 135802102669463) (lf 1153058410315055288) (lf 5637570604) (lf 101162318266424)) (node (lf 12027664488512300269574) (lf 3326229) (lf 136352327729216) (lf 12027664488512300269574))) (node (node (lf 5570207763) (lf 9076798001593970114710) (lf 3416479) (lf 118754504335448)) (node (lf 12215238823) (lf 7181262891) (lf 1134992876326256668) (lf 101162317971476)) (node (lf 12953526455) (lf 14020102025499227553884) (lf 119852807913516) (lf 7785480260)) (node (lf 14631403723) (lf 3506487) (lf 136353267253326) (lf 14631403723))) (node (node (lf 1269787) (lf 1126021967331868826) (lf 702640710196887568) (lf 97864319909896)) (node (lf 11142328850567594819598) (lf 13577380161132323242088) (lf 8265060165114212745244) (lf 7785512980)) (node (lf 16980123835) (lf 2023663) (lf 1008918473160097844) (lf 16980123835)) (node (lf 12322920488879339913230) (lf 3260741) (lf 138553095848026) (lf 12322920488879339913230))) (node (node (lf 1319067) (lf 68725718556749) (lf 1134986279256490000) (lf 101159633616908)) (node (lf 63225878454323) (lf 113038991888536552793096246) (lf 100061195714600) (lf 97862709444658)) (node (lf 1441187619047669792) (lf 17249018097) (lf 136351656640566) (lf 1441187619047669792)) (node (lf 131956429406352) (lf 3375457) (lf 1008926169741606996) (lf 131956429406352)))) (node (node (node (lf 42334217805837) (lf 64327403610133) (lf 3482023) (lf 6376095812)) (node (lf 15101075617) (lf 1153045214564909216) (lf 918820090991149084) (lf 945847186716147732)) (node (lf 9076653868811560468630) (lf 8389615723) (lf 12885426220) (lf 101162855268408)) (node (lf 1687751) (lf 3473695) (lf 113263388508236) (lf 1687751))) (node (node (lf 1237015) (lf 66526963769431) (lf 3539325) (lf 91262015340552)) (node (lf 57728185999369) (lf 62129722466349) (lf 105563585773596) (lf 6174572564)) (node (lf 136352328261814) (lf 1056891) (lf 1080966172666970164) (lf 115456506298450)) (node (lf 59928551710789) (lf 3522875) (lf 15033172052) (lf 59928551710789))) (node (node (lf 12550643867) (lf 68725987057755) (lf 9664004112) (lf 101162854842376)) (node (lf 8781505959233624260750) (lf 2105585) (lf 981870486714220572) (lf 828753595465138214)) (node (lf 16913006778) (lf 8658067553) (lf 1080977167783411764) (lf 16913006778)) (node (lf 16174932173) (lf 3162443) (lf 136355548954736) (lf 16174932173))) (node (node (lf 1269911) (lf 105181121531399715726983244) (lf 9664364560) (lf 101162317971468)) (node (lf 1491123) (lf 2039929) (lf 13690830888) (lf 97864320254002)) (node (lf 1581241) (lf 3187075) (lf 105565599039546) (lf 1581241)) (node (lf 14631485651) (lf 3490145) (lf 14966030344) (lf 14631485651))))))
set_option maxRecDepth 524288 in
private def p11746 : Prog := (q (q (ReplayFast.packedGroup 6 0xdc418c42af87020aba3b6c17f02bd012e0258049010903ee00a82b301f50666153800703311d96154876481f7071c07d475585fa1db2217c0690eaa06221e6c3cd085d1dfe1b3830d085e0f340bd477d86ce05ea3bdc18d0e960b123a6c2b50e991b2605f86c88af704a42bd400f800e003a1ecc3d9031d1de60c786c987b60e2c00743a1856a0e8215bc2b701f50eb60e6818e868f0eb41a340ad854e001c056432b811a1b2212bc0630656095a3adc35f0eb510c6218817a8eef0c8c0a1477586be097c0c34773812e0a7a3b8c36d0e3d1dbe04784168e3f023c14d430985920b62183c34305ad0c0e181871b060e1d12181c30306121c7a201c2ad08051db602382368ed70c841f7473b85e20c32390c1c303361c840e6873a885b09c4139826b09c50eee0b7805f010904560208114828b0244062832500ba10b40a283bb07891da6048842c8ecf0ee40a2439b80b6099c0334395810e0e4c1cd83948e7f0094043873f092312440174385870a00ba3b2c00501411d8602382348eb70a5c3acc3cf06690fbe1af83ee822b0bd408a439d873a01a2219c2bd08650e061c083d287cf0f9c1fd43ed87da0fe23aac39b0795105e012802e870b0e441c243e387c6105c16c474787960ffc14d473f84ea1cd61af818687cb0a341f2473388120f12397c0c502891c9e122875c877f02441df441d883a0b62041c08300991b9e04e829e85330a6401746bd811209d41df44298116006435e842907fa01cc1c8802e8237010c08d41d585920752364c17d086200ba21fc0ff02a50e761ce843e888b01741928144823b010c08e43b787360eda12ac1af04a9110e1af827105820fbe1f7818684b3018412c444186420942214c08b085110ce1ae84330d7910de0d7843580c60cac12c443387f20ff42048415066f0cdc1a182d888630e4c1e5442d86da05f2214c6bd0ebe01a21dfc36d077d109e021813e83ab00940ea4425882a0b6a211c05900d1107e034875f030d10761fa829a88070b2416d4401830e0fd61ff8420871b0f8c1c643af875e0cda1f7c337079f10241fc43bf82fa0e7e1e583ff030d00c6047801d0062061a001c003073d0eae1d5843e872b1d6c0344389805e0b6414cc395084508361df840281bb05cc06e400b830a002a0fec20b041906b61b2876082cb05943ac419b838e1cca0c9c1cd032506260b28388818f028c063418785020a62056c1870335028605080ac8157028405540d782d6035a07dc1890359029605280fa82f705940bd417982ca05e20bbc16502ed063e0c2818e832f061c0cb4199830e06620c5c18b03f90946141825083ab0a1c0ea43cd879e0f321dfc3cf077d0eb61e783ac87570f3c1d54395879e0e5203ac40100e90e6e200839a878310041f7439388020e4a1c5c3c10715000e1fa8002882b107c20e43b3885a0eca1f3c42d07cd102621b843487db10dc1f643bb886e0eea1d4c43707510fae22083ea87c711041f143b988820ee217bc41505ed101e20a842487e710541f943f1884e0fc21f4c43307d10e8621883a086fb10c41be4347888a0d1a202c443068d0bde21482f68547101c15143a1880a0a8a1cfc409054501d61d08074870b0e7c03a4003870a000a1bec37d000505060b381408287059c0a1414582ce0512127c283049d08ae142822a83af0a1c0eb41ab831206aa14bc281052d0a4e1408292852b0a0414a46bd811e05a234fc36d0e8d1a3e0b3875481bf05cc06f411d82e2047208fc171023d054e0b78152846f0a3411b4235851a08d208dc17102350a7e144829e84af0a2c12b42558516095212cc28b04b110360b8840c874b10b41d243b5885a0ed210fc69f0d1d03761ac80dd010906460c2819084171af4105821f04361aea35ec6c90432085435e46c98d92089c393469f8e5e1a7c11386e68e5f086410a869c8e530864394472b844e0864395439d879e0e72345c0910d150a6e140829a823305c402181188dd70fec215c42d08551ba6140808b04de0a5a106c6c30e5e083439643978da61cd410b873e86970d2c1a8833c807b061401e839703211a3e35086eb042e1ba2345c28106da0a5c3ab817c80ef01dc03f804c81f3029407c468581260132341c35b05d20cd20c6c1850319032605180130191130e23e84c30032148a0e1c68303861a140df869483871a0c0e181bd0d11070e0e186838d1e1a2c0e486828e6707140e087328ec701dc03f804e87b30fd41ec439787b60f041cb40678076019a3b0c241052d0ebe21a843708310e261b0817a82d30a041b4829880ab10c41d7405180a201e402a411582d20452005c18f00160e241e9474782ca1d1a0d9c06103651d7e1fc8399886e0e623aec04500a51d6e039802e8eb30a04048874705321d5e1e583ff88020ffa3aac32500ba050a3a9c28b02de0cac1ac438988660e2218cc32906b10c5618c834b06291d461b8833c8e9f0c9c19e474d865e073c163474b87aa10462138410881b0bf4023811a87bf0f7c21883d083b70a3c16881da87bb10c41ef437f86fe0f721d3c431074d0f96022808487070e0c1f24381870210321d8c38307610e8e21883a28e930aa41584031806212461fe8391883e0e42247c32700c2095a0bec16502f91236248848f047e1232389c061036d1c163a48713039a1c123a4c1c703821c323a3c09102f5) (q (ReplayFast.packedGroup 6 0x9b419a40678116019a105c13504150be60e082f886b70db4346428f826e0a3a186c35b06190dae044839a86c309143b94235808a08d219dc66302b90ce613983be84170ab4105421786760cfc19c420b81220b241b542098bba132c13485d083fb082c0fe8209042d05e61b0873302f1107605e821e8827099c13d826f0bf9102e0458089010e11ea1b5c36b08490f26135816482ef0e441e4817680cf09bc033429786be0a5a1e6c2eb02620f320e2c7310d0e071439143e98d521be20b5c35f02d50cc619883f887a70fa42e642c5819e0f4c16242178d9e085c39e420984720822017c08f005d0fd60478491030d0fb6164841c87d30ff41c8876e86f302741bc416b8ee21d5c0b541db8056076a14ac09305290df612e827304d6137a171c27501160fba163c08b04c2061a000c2e3020a0002158c2fd0e090a3e04d84f6851b07340e786f684a3199c232424d83b2067a08ec2fb023908661378164834f040420641a384420fa20a8c18707da094208fc36907ea173207cc2190c9502a605484fe814315542f485ee80ab010c0b88359023e05440804037856a0b1a00ac4d30bd609d42f340018552044405d82b108160e8c02a80a1000203e2005c0370c42002c2098014806f1884146863a801717fc00580158f0618b2005c00b034a0a2c14781d1034d002e3c1862d0346188412680370c1206940c783d1030a01f4040801503a201bc1be84470032002a146c2270c31068e146828f000e068a209c1c10c1100de01b84130c651aa637e86ad042a1aa237ec227042e1bf2183c30706651c1e049804e873b0e7419a45f785060a042fb45f1850e0a042f846ed81b202ca17cc78903550b861bb82f9062106ae1438283035509fe141828104fd062e141828505c2062a13fc32f04fd06ae00a81aa8d93001c0cb43e7800a1b2211ac247046908ae03883e704551ac617c83128ccf00743af46658f0a17a42a482e90b8517a6173876a8aab17ac2aa82e90bd10f360468367079a05ea331c32902a50a4e1af826d05da0c8c3ac82928cab0e641e28176823b04ec08e45cd86d21c7a2ddc36f067908c611881a0846b0be411a457785d60b9c2a944018ec601ba1bcc37904920a7a1a3c4010e561b0204bc1eb012e05f40bf807980f20132165c0cd01bd05f60f480ee82d702340be40d7850e05ac165834701ad10c6218802e89ef010c026440188021cda1ecc36907b109661938258843b087427b85db047617322b6c6550aee04b409a856c8aef15dc094859689ef0874120875a843b16fc2e1823f0b7508260fe820b043a082436643f187e20f52200c741042e1b52095c12b09ed0b661b4840105b1195627d850b025613d2327c51f02ca14aa321c6550176193a31fc643017618fa328c6610cce02ec3284661817e02e4376400d8cba1b8c006871a856f024404584be802f005c15b464b8d5e1ae410a86b08a3304d40968518807b00dc10b803c801b02f400642198432089c10b871484331c3c10c87068c931984324864b042a1932330c661044e085c33246618cc608643304069811601a23adc23d0b911cee1258045046d14ee27d87470a0d02a62b885a1015214ea2f2c2610bc91b2e0268051008a092a35fc6cb042a1afa392c581018a14f220ec36908391c86048836d05361d5c3b4461b85da1d6a1d0c365047e0e8430d441f811e107a0e1c2e7048209b43ad419b83861c840cd81cf03961c921e7c3cf0d05107e00d8273083d0f361e6873a8d1b024414d433188120cc20dfc36d037d06f60de81cb0d1914de38d867d039a1c2a29ac5530a9a097c2a5420d84c209bc2de411581e604520a0c08b00b201c41068140834f14d429981a70a6d019e02c8066849f0c9402e824e852b018403741bf812206fa054c0a9043d01a603482948f0b178c2e282eb0aa517be2f782eb0ab51dae176855089e70ba417384f2861b0ba4186475f80361292382c047023d19e61378294827304e418940698ebe01a2186c33306820c32211c15702010e7e0458422837f09cc1cf869e80e30da414d406d8e0a19fc33b81bf0cf1018e031820480d700ec035807100d90afe15e82bf0b551d960a481008d831b0436886d48e8f02441b687470d3d0e86375829a85af105416b400d800a02ac1d0800c855f0abc0c741ad86b606b218cc25f0ed505be0b783188027033c0094727817a1d92247c09d0e4d031e145848e8027004c15a80c68ec30bf43b041ad848206b203cc07f00f201ba368c221044e1b4230dc23f0c3505961b681648e9b0af41ae82d883af009416481d68e970d341a9833c80d3022c034461b86ca1cea30ac17f027d0e861d183868147028c1d0424d8f060932309c26904ea17da0c9c18504421d343a5819281570aa400280bd015518461df8588849b184c30c824d0c3618643c28610849b0a34145824d040e1852313c4cf04c2176a0d1c1a30c4d1e261ee83d1031d1e1e0e0818c8f0b088414585bc8e9b033c3a645f985120a2c27185f904c217ea3c1c28b051e06e2209c28d0516081a0a3c14702b90fa60e5818c87b3022c1fa818687a70f64209424384860fa41e94425884a05ea1fac3f505b51e060bf80ee884b10941e4418981220db4190825f03121cce39983348ee70dcc3b9438184be137a0d6c28104da0b9c0d686eb06190c5e1bb83168633) (ReplayFast.packedGroup 6 0x13fc160807c845f115415740cd83d203340ef803501bd07461f283bf0799037e23e8400819b01ec036c06d08aa0286157828f059501ee050803505a601ec066849508490336028823903d208da03dc035040e05cc26180a101d20b3c02881e903a20b7c0ef80cd00f6037a066c0cd0372095c3a9822f04950aa601a82d303760aa423ec4a309d5028601a82d3092a11f4050842589da109415440a1892a028426a43bb85a6115424c83ba81bf03a416e80de88fb026c0f486ca813b027427b43e78b12168423e85a90b460bb42a242d188f60b42128c251098501f634a86730c8a1a5c344827700f909461f3825088f703e405cc6490172087a157c65102e6033c1574461840603e21f2c3e508f11096212849f0032118214bc08f052d104e23d86af08261ae20b5c47f0b7e05ac2c642a9855219f21ddc207092e03641dd82b50ef513663a781b8855f190c05f80b90db50aa633782a90cfa0abc33b4495892a13640e581cd0e2d136633f81c90cf505c616081710d29135e38886e1017a196a26ac71d0dca02f432f4499892e0eec0678172892f197437180bd0e3512563868709039e19da246c48d092e125411e849889a701b427d84f10262142a24bc2410476125a165c2cb0a2913260f580ee8917122c00f801d08b5122e26980190915128e22f80190939115607180ca888f142415e850c846708cc101442d8b76058a093c50b09ea049c278406d80da165c099854285a3146c0928516859704cc092851c84cf0b4401582ca840f14dc0b9820704ce073405e86e2884b007c00e845488070b4401580de8803127422f85070a1a1cfc28043cd89060064265417382e618fc05f80b90ce10366103870a8163036405843bb8de2194c05e86d882e719f432080bd0cdd05b60b6817301d103ae17d831681d303a401a80ea84b7165c1568594842716642c9825f0b21083e12d826d0bad07be0f7820f044a084a1cbc4eb0a5e0ab429643578a9a1d1c2a143518aa213c4156854e86630dbc18942238d82088c198430d8856102418642238d821b441118742869309bc13684d086230d441a48310867713fc2d482ad0b4d0cc639b82250e610ca6130835685db08f41e642bf86be0bb2014c17300510aee1b28424853f0d8c201428b81261002096c28b0ade04b42ce421384261354396412b8a2604ac27e42678cb2073432e40958b2e09042c64027804e02520f7c39709921ca41074015852210b400a41358522087200ac01504da09bc26c40e786be0cc40c340d782c60a7c0af40958646035a036c12f026a154201ac06d09d600d40f7809501ce01b415d82bf09ee099c10442bf84721d7415f42bb862a091c12c411985761d9408c42e18676058a133c5190a4204a428e42598a3e14ac29483350a4d08361018256812b0254106837101ce0574194833c812b07bc09080e700da096404a8400841b039c106816284b308e4104c2090a55083607383bb02bd08263a3851e840f1b7c05e865883fb14342838275093905c6138817083db09d426241e78b361c842f341b5836a17b42f3826709ad06d61be844682e309f425141538b4616a411f85a4828b0824041820d09a1039627f8589025204742b8406d82e201b417d837703de07b40f380e706220c4c0da82390a4501b60738145047202d407280cb01fe079c0f681b502e20ddc0f7852304720f8c358806d00ee080c0a985e5046d051607280cb01fe079c0f681b502e20ddc0f7831105c20d44073876302a6057c0ae8259040e07f42de85810b1a14f40a285be8bcb179433080bf01721b6c06786708bcb19243928642824713c427d812309e905c60f781ed03ce00cc073803502e206d42f2823909ee148e090819b0a4517963b182ba82e3039c0f781ed03ce04fc0b845d58b1a1c842df417180a208e40da856d00db01b4291407f82e20bf403f835884a7067c3b0423789f61c84283407f80fe08dc12982048af718442d245558b1a1d1c2df45238b121d1c2d2430f86c60c3a274c2bd0631139e20681a082730dec09c44e5812a01ba0d8c3270362066a26fc15701991356111820e8993083c1138396895709d425541ad811e070c1a081ac87df09b41f74491812601ba23dc47b04460894387447b8e12089c38c441384421aca1f3c01f003a11621f2c019097d0006182800087c70d441a48312873b024c1f2432180b60c841ce43bb812a0e0602f806e857f14bc294823f0a55020e13a825f099101ee03d8082857705c40218084853f02541c04029813200a4042421186e60a7a107c2bb041e1b3411086ba841f083c10886c285771afc369413985f604e2025c04b0a5a148c15d853080970afc2d382c10bc1002e005804a80ab002c02a416f801605ba1c0c00b0775037600580dc86b3002c1ac4085801602121b5c0890caa0daa03ec3e70321002e03e800a86ab056c077434f8c4e1752145c1350af50a261f3818e80fb0d3c1aa833d00fa0a241c085f885130a24145841307c6096c13284e887c70a2c144841309ce09b4272438180fa0a2414583e3070213821f1c2890516184a040c2c906d20f8c0ea407d80fa02040374389804a0b2415e8388888f111c13785e4888f135412d84d2884b0904374439580360e521cdc0190655070e04781c286af016c0458150869b0d5c1a68312866b08ec39042ed85da))) (q (q (ReplayFast.packedGroup 6 0x8b40ec819c8233001c10a818b07060f5c0d1863880df001c31c81a307a20dfc0378600822308843034107838206ac1ef8786820b08841138616800f18f400381050c62189430681cd03b20a1c14182810b6216cc2cf802703d216e42da82bd0a49041631282f90c19001e31586030c1a0a1c1428007032e0dfc1e883ad0c4901be14382850d91017e026809300de017c3b68078805300a40364103811a10c2080c08703fd03f611c872081e70af416c40e780b2050a072c00f03d605f2070c16d0739037e0b68358810b05b404240d788fe149c00c84c4819706bc0ed409f84a21434284850b0016117c047809f02d20ff42758415088e1d341a184f301cd027e1368502801f003c0658548801f05fc0f4809f0846032c007800501ae041435583050b85035e01686b4801f003c0848107005a1bca007c00f020600b438e40cb819607ba069c103001d032e0138204819314b400c84cc813f027c1248210815304ec054813902c602bc0af40c5801603b205fc0a3066501de2458077094902f6156850c81771d3415e835d075d02de0bf871a815b05fc33e40a3867e02da01bc09b0231009e1b9874e802f002c0fc401380260d941b385928027176c1b68596800b1b0c36b80bb0026001437686a0800b1b0c002864c8027193436186a500261a84002c6d5000a02f43bc40138c9a1b0c36a818f07a20f7405380130d8a067c00b866c80271b0c36b818f07aa10441e8837f074e0ad40c282a7033202b405182f30cda02fc067801301920b540138036802f1b0c0e981d90d8e070400b40bf856a0b1433640bb83921b4a057c093070102a617d8330801f19d405786f901521bd43808657017e02ec0c783db0716003c37d84e7016902be05786f8817702a437a86f90dba0a24057c1cb0dfd02a638087030cea0a3432b86f904d2063c06a83d1074e0e8c00980ab0dde1bb436e4097827e0404158404d812e0dcc19e832703d2078c0d882050099025e04b81e506a9025e04b800b03e902860db81dd037102661f8818c812f056c264407783a214ca024c04903e1013e00580ee809300d40f94033810e05ca006c2610ac5002e0b6800b0516002c019800d0492091c11c800b027a0a5410080a0801b0264006804f00a205fc213400d80160034019c07709c9003611c803302fe00d4090800b012e09640f0817f04460032019c17f0092026401980850016018406b80bb06c2079410081b3006a02a40f7802d015d02ee00582390e2600d40cd833b0446079a05bc3410615002e05b800b00a102de0bf800b0132013c021813f062210b2058c6eb061d0106020816a815f03940de81c481530cec11185a0801b0034281402d82e2140a008c2170756034a006c58d0b7e170c2e0820b0b59002e006802d001a002c14e8163067a05340ae400b8472002c00680a9048e0044016c0e10195004604c84f7016200b41018147002102a600580990d95018e2ca87210bb1004600885d4805313dc05b400d805207ac14e824903ca002c2478063015200d4025800c8153026427b80b4801b026427b802d01520354070856d001902a610180a903de1254328850280c70cf409181b1009b07bc2d0404586de037a008c22b002100a6005823901321b2c03b84f7005205841f1843e8053026401480e102ae026427b804d015e0114101809909ee03f401a802d00c608ac2a485730b7e14f42c084c50b8203cc0a080c50a4d018e0088502805313dc03b80ff05c1004610f80f90c920d1c008838707160e8c207812b017604441f4400b82fe05b40198029053a002c0b1815d029e0cf2014c17f009203a4014816302ba053c031834b0b7607bc11c873b04e209340cd81e6823304dc08c420784e6081c12d42738ab612ac2ab425184a2141a0dac1b50af509c60f0819e84b3096429d426982fe03a212dc4b704e615a212cc2510e8e096a128c5db055a176211bc1650b3108be1a7823f098e09842e3422b8c9210741a3420784e209f425941b1837606c20b9c35d071102ee05d817283ff09a419041d18036119a0b9c3050e9105c62e082ad0b8505ae17a822a825b022c14d411d823a1712095c649068e1c9c10f4123864e07fa08ec25f0b790396398869303821ce203ec0b5080501b6036807d06ee037e1a5831280fb01b40288249047201f40af812b09f2141c281850d052613c203ec06d00fa0d3406cc34b02dd01f606c806d00a20924123807d023a037c0aa82030246039412c865108f60b042e240df81b201b40288249006a058c09584ff04a213ac0b8850c81b301b406f815500a20924123823900fa047401a812301b2080c05c40df80da0144124803502c6077c06f812b80da0144123807d023a08bc10182d081b305ac2e2407d80ee12440368051049204ac11c853b00da092409582ff006a0b4c0b980d9092e081c26a807d031a0f5c1ea8163080e104419682ef05420b0a03ec22100f904ae0368051048e04ac23083ba8257118428140cd800a1de2036c06d00f3024c03c407b825a04aa036c06d09a601ea050c1ef0ba901b603d806d01420a3c09340a189be028203ec1d10c9d01ee03e82a900f501f6036807d02e600d4128407d81b20dc419682d30376125c0c781df07aa104416182b309b2135a03dc495006a0b4c212406d80f601b4275807b00da00d406682510a1a) (ReplayFast.packedGroup 6 0x20402186850079020609d80830e8e05940408175011602443a5823906e20a4406f832706fa04e40da81df04a5024611c80430e0d022e048836d010605ec1e583ff0e8e08e4148800b05fa045c24680a503be054c0df870701ad00f6048836d010605ec1e583ff0e8e08e40408291001603ac01e82fd091a035c052833903be054a01ec23901d6022c01e816e8117069c09a408382ea048406584d28103020402180c902421a12040c081052205d4269809902c90206005836d0102022c04183be81170324090800b06da020435e8291052a022c065c2fb01fa0c5a045c175011604a425c40c98522059406480ed02c90206040848881930a5404c40ab804a132c03cc39b0a5501be0ba84d30e8e16cc0128103041200642658079052a0814037813e814b00d40ba84d3043a1d1c2ed85c90b7e0bb41ab4035811a05d4269817b07960e4c0f4805f006a16b426280a50b4100d6046817509a605ec1e58393013600d4046817507ce032405280ab0b5d032626382ed095102ae17685468137133c2d480a50b6d02062868081025e154a040c0810b5602340bd83cb0726026c2ee83c90b89026e0f1805f0b720294268408183be07a42ee80810136173c19a85c48137067c11a4081811a05d426985e302f60f2c1ff808103d21774056871e810302042f1817509a6017c2ee80ad0e8d02062d584d1010209e42e24081811a16ac0ba84d302f60f2c1ca84d080cf0bc411e877e8077023c065805f0b25007e2cc8597006a11e4269801e804f084c1e78734803f164c0d6858c801f007c1bc800e803f003c00f85d9001612142e0803b0102133413780270bc20a5c1fc83990a9e032403540278bb2170404084cd04de009c00780630b96002c242806702ae161405480c90a9e15d41cf83b7022902062e0800f001601342f0826d015e16141918485011e00ec30d854e80cf153c0078509024a02a42ba40638136091c3ae403b8136009c2e0823904761d742e5401f81021652007c54f00c6133400785950bbe009c2e0803b026202aa007c5df001e153c0998508801f018c26685df0b8203bc2f0800f0bb20aec1fc839902ae153c0338584801f03bc2f08063099a1704007852d0b4e09e400f80e281df018c2ef80270b820b9c005848501921a02031c5c10bbe017c2ec824101de17840ad806281df17042ef805f0bb20904005848504da070c34583230b2a05542c240278b82009c2ec817f01de177c120806281df153c07d84cd0242009c2ec817f0b2a1a7c1e28409001603bc02685e081f7048401385d902fe165410c85c0804f017c266817f0b2a04842e0854f02c60dac01385d281df017c2ec85c1057e0c8c057858481db083c08e408b8a0e022c27d40dd81f21682040c00b0bb20374266804d0bc202041df40dd8bb20efc13785c0814b006c20b40a382ea024e02f8162807315dc04681210efa0f1420483c708560ecc087845308a2141c2a680dd0d06024c051831f063a0aac15183b1021a042c01c80a481bb15340908099052a03742df82650ba1037617481ad031216f206bc4cf098e132c11f835a8197021c04684be818f092c028408b83fa0efa040c26d0b8101060d28080802b0de400a80af015207dc05a80dc802b170402080a9027a0dec22d84bb09c20da404784a1002a055c25784bd024a022c1fd829b0472035a045c3b5022a1ac426e401589c2129427182bd086600540a28161086a10dc0d2808109b5010607680ef00ca0de40638539092617042fd8429028a022c054857d027a01442fd85c10472091c06585f5032a0102077c13d0089035e09e8050818f0de42df85c101e6149a026c3550ea20c4411c80450242056c193804d040a03ea014c17f005102b612085c481270c8c0bc407784fa0e5201ec3530ea100b601480510016017c1228249005a003c0b0803d041a080201ec1ef04ae035c3328100805b00a4005805100be0924122820303de01dc01686990d221a1c056866b021200f2010c147029a056c0a3814d009a053c288825d0a1e0134288800b08c6031c030832709fa0db407780e909de0dc4167801d01be08cc1958021012602120a7c147029a09ac0268506829b143413b8502828f127413c8502828309f421740d982ba03640b14139852208ba071c17f0cf500a604d80e3005104de00c81d502570e343b74119811e110a079c08b04ea0af4079834305c504062de84c50b82171423f835d0201044615b840b0981032e0fb80cb03f1035612382028157191c35b86690d5e1ad41d683d107461acc00281930d461bb434d806d0156035406240bf86ba044421580bf061610ec1a282d682230d7420d8439060d041e1b986e6820b14542a982bd0a9d03ee0f7855481bb099c0764007800e0e1203ac00700e902ce003840481430374059409981321774265827b0b7d02661a481ed0b8901be0cf8754800f01bc302806f000e0444003806f0c16181c0e4809904fd01be08280a100de073414382810b4216fc0ee85ac814303ec30e810500de001c143861f065e073c08380a1004e17ac0d785f2820f0a042fb85f1035e179a07dc105000e01bc0e3828701f60f841f9827f0c3d04160838007020a187a083c00704420894307406f8c4601bc31b800704360a141408243032101be003806f0c52046431a812b0c5e041c11086388257)) (q (ReplayFast.packedGroup 6 0x55c2a6800306d2001c0068183030205fc024801300b20c94163832907ee06941dc872f088a00d406181db080601f402381a0800b005c001800702fe153400a800505920034009803b04c20f641568551009a0c52006c42904de0032002c027000a157200ac01703061d3a003c017030215340038015004602240ad815500fe020c191811900f2013c015801900c206bc12a80850462076a00cc04f002a008c2a6801702fe02240ad807f02aa020c003806d04be017400c8239052e0fdc1dc83eb0eee111422080f10186069403e84e703b5006600b817f00a1005600a80170952056c00c4015802a001c2a6832d057a0c6400f8433004a12c40b08437040d00962a6801f08660cb414a8534803f00542a682bd002e007c0aa804906460fbc02a40158a9a023c01e4007802e15340038023004e007c164815b02aa010c0248323017609b402a4007800e0a54256854d0112005c0c1874f096e058415e80410869001e2a6808f002e016c01f815b000e020c040806d00fe0c8c02e802506be1dd412f831907ee0fd40678766800f15340038561002a1572003c2c900621084003874d0acd00c62a68369011e0ffc29a8186800f0094164854d06d2023c1de84210e9a0c2416d84490896150415c816700ba0c94222868f0166033c17282a5006201a400382a3060208a408982f6807f153400b808f00b606040bf8161011212b425884a700ba059c24d803f08420a7c0228550807f00940448369011e0ffc03a829b007e08e4029405b82aa055c04484b109d212da025c06701ca0dcc039833d0096048c04e837900b600b403d4071816a0a3c00b404b867a048c0f7403180fe010c2b483d30ac1006e00782bd0005003e00c800f0126177200cc17f0aa6143400785dd00be134401880190b560a3c00d8579024a012c33f4019801e177402f84d10a1a00c40ee8531003201c41bc85e280e300c400785dd00be134404380030b72009414c829e801f0a44007809909a200c400184290a61003e018808f0006027c11c807107f60ed400782470b9e02bc2c380a90aa615e408a81250a19027e04f82910516026204fc00f00a2048409e8236801f178c05680310006178c047800f017a01ba007c5e30a1a04cc2a940038006003a005c0030015026e0018508812f000c296409580060412048c003013d023600183968117000c1a8404b8006012a033c00300cd015e00180568113000c25a4083800614fa040c0030abd008e001802280ff000c2b5407980061562036c0030ac9013e00180c4802f000c0274009802e000e001817f00120b7406c400380da000c05a4047881a011c0a581a6808f103402382fd014205240d34073848a1b9a037c11f00e20d1405840698256075a02dc49501b9013628a8239009a0dbc01e84a90a9a016c19e83270a95016e00c805a80c704f40314009801205fc057804d02bd016e02d826100d1001613084288003001435380010d39005612f84328017002c00a404d80160132035c00b08f9019e005878080af002c0fb4055801611c2024c00b08d5010e0058476807b002c236403b8016117201ac00b08d100c60058488805f002c22f402980161192013c00b08dd008e0058474803f002c22b4013801611ca004c6150007002c01a800303c607a401484790b12162c014803b00be12fc00d8417071e0e642a1858d04f201aa001c00301520a3c2694003806a00f400584790076164c05485970a86000c2c783a105d61632001c035007a147c01785430152007c2bf85970026002c23c803b0b26010c07080610b220c9400180270b31000e01a80610b220c9402b82fd0a8613ec00584790076113c226837105ba015403f80a7033e077c2c4801d04ba00c41fa818702a2002401183fb07ee06a41d283b90182050c15580f701ea000a021c083015203a406d8096803f056400f403d805e05fc041402f851e00ba01cc23900a100be01a800b0b2612fc088802f07220ff401e8013007100f601a82fb02760c5c11c86790b1900be0058035097e164c23c802f0b161dbc00c851e80730254096402f806a12fc005859308f2077c2c4801b005e01cc0548013083d00d602180490242002c09d8039006a1164243846d0112028c037847f09020bac03340358072078c0f480490276010c090808d007a01bc01a8367013501be1228106807b010c0ba81628073012409d803d0016120c2ed806f00721772037c049027600f42a685bf06e200f4021800b0906176c0248121099605d400982ed06d617242e882fd064e037c16680ab0b65010e0248121007a002c09d805f0bb61534241808d0efa0f2c1e08043059a077c2d2806f0bba0dc40ac85830b7e0bb42e482fd01be0c9c2e88263049e07ec0f7406f80be04ec2ed800b00f2120a021c00b007a017c24180490276010c383823900dd01e61968039807216fa037c05f02ea004c03780a48093020c0ba809105fe134c1b38081007a002c08d808b01e202343be83c30772012426580c70b66009403c40c7811a0b340ef85a50036040c03981410bba0dc40b780df0b060c6c073404983d2078c2478048812300f4048409b82ee026a048c0a90121020601e800b05f6022c0408091813a176a045c09d0905020617d82fd0102078c063408380861a12040c2fb06ce0bf402481e9018d012601a8048807b) (ReplayFast.packedGroup 4 0x1801702fe00040168016800300a404b800500ce0004004808d0a5614bc0478133007201ba000c051002e018c0548005001602d4209800101aa02e2000c0170016080c07f834701f2087c32480130002001c066400989d6000e02780170006006c02580188007005c001817f06060022001c009002e000c006800f055a02da007c017000601c4017800f00960dd402b85070806173406183f707721d3c0ab8505088a13e2007c00d000a0024001836305fe003c17480bf01220044280830908360c3420c4011805e01c420181dd018613fc00e80210021003600482ff002e01c43288127006e00ac02b804b00be0032009c10901a50026004837900ce012c00d80130a1500260388017009e00540338008803301c400ac05709be100a004c01b0026006c0018071009e014411c802f0012141c2e6808f07f20fb41d485010806030c0684009805e000c007801b00be003424e800903ba13fa009c0710ca2125a006c06b093a026c280850d006600ba004c35d04fa01dc210843d066d001e0dd8008800b15240028379000e17a4025808b012a1d12003c0050096003a002c5150a9a001c032800301e6001402181610852081c1308567086e10d42b081a5026d001600a8005002e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11746 : (runProg 5 (evenMask 217) (s11746,get4 s11746 0) p11746).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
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
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h70 h76 h82 h84 h86 h88 h90 h94 h100 h104 h106 h110
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u66 := (R (R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86) u90 90)
  have u114 := (R (R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86) u90 90)
  have u115 := (R u114 (R u113 Z2525 113) 114)
  have u117 := (R u114 (R u113 Z2526 113) 114)
  have u121 := (R u114 (R u113 Z2527 113) 114)
  have u97 := (R u114 (R u113 Z2528 113) 114)
  have u50 := (R u114 Z2541 114)
  have u116 := (R u114 (R u113 (R u82 Z2571 82) 113) 114)
  have u118 := (R u114 (R u113 (R u82 Z2574 82) 113) 114)
  have u122 := (R u114 (R u113 (R u82 Z2576 82) 113) 114)
  have u98 := (R u114 (R u113 (R u82 Z2577 82) 113) 114)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u82 (R u66 (R u65 Z64 65) 66) 82)
  have u74 := (R u82 (R u66 (R u65 Z69 65) 66) 82)
  have good : Claims4 f s11746 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z2131 u73 73) u97 97) u106 106),Z3763,(R (R Z6023 u68 68) u118 118)⟩,⟨(R u79 Z750 79),(R u63 (R u15 Z2411 15) 63),(R (R Z4862 u36 36) u100 100),(R (R Z6981 u70 70) u122 122)⟩,⟨(R (R (R (R Z1286 u73 73) u81 81) u90 90) u121 121),Z3079,(R (R (R Z5269 u36 36) u84 84) u100 100),(R (R Z7631 u116 116) u122 122)⟩,⟨(R u94 (R u88 Z1646 88) 94),Z3320,(R (R (R Z5665 u36 36) u100 100) u106 106),(R u94 (R u88 Z1646 88) 94)⟩⟩,⟨⟨Z300,Z2153,Z3831,(R (R Z6556 u98 98) u110 110)⟩,⟨(R u49 (R u1 Z827 1) 49),(R u49 Z2518 49),(R (R Z5066 u84 84) u106 106),(R (R Z7067 u74 74) u122 122)⟩,⟨Z1394,(R u63 Z3127 63),(R Z5371 u86 86),(R (R Z7744 u98 98) u110 110)⟩,⟨(R (R (R (R Z1815 u67 67) u97 97) u100 100) u115 115),Z3465,(R (R (R Z5754 u36 36) u100 100) u106 106),(R (R (R (R Z1815 u67 67) u97 97) u100 100) u115 115)⟩⟩,⟨⟨(R u15 Z531 15),Z2254,Z3881,(R (R Z6719 u68 68) u70 70)⟩,⟨(R (R Z992 u18 18) u24 24),Z2773,Z5144,(R (R (R Z7134 u74 74) u98 98) u116 116)⟩,⟨(R Z1468 u30 30),(R u63 Z3237 63),(R Z5531 u90 90),(R (R Z7841 u116 116) u122 122)⟩,⟨Z1931,Z3613,(R (R (R Z5771 u36 36) u100 100) u106 106),Z1931⟩⟩,⟨⟨(R u79 Z648 79),Z2352,(R Z4775 u84 84),(R (R Z6842 u68 68) u98 98)⟩,⟨(R u88 Z1216 88),(R u49 Z2920 49),(R Z5174 u106 106),Z7335⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u63 Z3268 63),(R Z5565 u90 90),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R u104 Z2060 104),Z3666,(R (R Z5787 u36 36) u100 100),(R u104 Z2060 104)⟩⟩⟩,⟨⟨⟨Z147,Z2138,Z3773,(R (R Z6088 u70 70) u110 110)⟩,⟨(R u15 Z761 15),(R u127 (R u79 Z2437 79) 127),(R (R Z4867 u36 36) u100 100),(R (R (R Z6999 u70 70) u98 98) u118 118)⟩,⟨Z1304,Z3091,(R (R (R Z5274 u36 36) u84 84) u100 100),(R (R Z7648 u98 98) u110 110)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z3352,(R (R Z5708 u36 36) u100 100),(R u49 (R u1 Z1678 1) 49)⟩⟩,⟨⟨(R u79 Z334 79),Z2197,Z3855,(R Z6595 u118 118)⟩,⟨Z922,(R u49 Z2598 49),(R (R (R Z5105 u36 36) u90 90) u100 100),(R Z7101 u74 74)⟩,⟨Z1399,(R u127 Z3154 127),(R (R (R Z5376 u36 36) u86 86) u100 100),(R (R Z7755 u98 98) u110 110)⟩,⟨Z1879,Z3528,(R (R Z5759 u36 36) u100 100),Z1879⟩⟩,⟨⟨(R u76 Z601 76),(R u76 Z2287 76),(R Z4417 u90 90),(R (R (R Z6738 u68 68) u74 74) u98 98)⟩,⟨Z1048,(R u63 Z2814 63),(R (R Z5152 u36 36) u100 100),(R Z7158 u74 74)⟩,⟨(R u94 Z1479 94),(R u127 Z3248 127),(R (R (R (R Z5544 u36 36) u90 90) u100 100) u106 106),(R u94 Z1479 94)⟩,⟨Z1941,Z3617,(R (R Z5775 u36 36) u100 100),Z1941⟩⟩,⟨⟨(R Z695 u30 30),Z2358,(R Z4799 u90 90),(R (R Z6889 u70 70) u74 74)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z2978,Z5189,(R (R Z7361 u98 98) u122 122)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R u63 Z3272 63),(R Z5583 u90 90),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u104 Z2070 104),Z3726,(R Z5800 u106 106),(R u104 Z2070 104)⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u12 12) u36 36),Z2142,Z3813,(R (R Z6132 u74 74) u98 98)⟩,⟨(R u15 Z768 15),Z2454,(R Z4887 u106 106),(R (R Z7024 u70 70) u116 116)⟩,⟨Z1343,(R (R Z3118 u116 116) u122 122),(R (R Z5294 u84 84) u106 106),(R Z7664 u116 116)⟩,⟨(R (R (R Z1736 u2 2) u36 36) u50 50),Z3395,(R (R Z5712 u36 36) u100 100),(R (R (R Z1736 u2 2) u36 36) u50 50)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z2230,Z3866,(R Z6627 u122 122)⟩,⟨(R (R (R Z965 u81 81) u84 84) u115 115),(R (R Z2671 u36 36) u50 50),(R Z5110 u90 90),(R Z7112 u74 74)⟩,⟨Z1407,Z3198,(R (R (R Z5381 u36 36) u86 86) u100 100),(R (R (R Z7763 u98 98) u110 110) u116 116)⟩,⟨(R (R Z1918 u97 97) u117 117),Z3559,(R (R Z5763 u36 36) u100 100),(R (R Z1918 u97 97) u117 117)⟩⟩,⟨⟨(R u76 (R (R Z615 u68 68) u74 74) 76),Z2319,(R (R Z4573 u36 36) u100 100),(R (R Z6777 u68 68) u118 118)⟩,⟨(R (R (R Z1098 u18 18) u24 24) u30 30),(R u127 Z2852 127),(R (R Z5156 u36 36) u100 100),(R (R (R Z7167 u74 74) u110 110) u116 116)⟩,⟨Z1492,(R u127 Z3253 127),(R (R (R Z5549 u36 36) u90 90) u100 100),Z1492⟩,⟨(R (R (R (R Z1975 u70 70) u98 98) u110 110) u118 118),Z3632,(R (R Z5779 u36 36) u100 100),(R (R (R (R Z1975 u70 70) u98 98) u110 110) u118 118)⟩⟩,⟨⟨(R u15 Z726 15),Z2362,(R (R Z4819 u90 90) u106 106),(R (R Z6929 u70 70) u116 116)⟩,⟨Z1235,(R u63 Z3024 63),(R (R (R (R Z5225 u36 36) u84 84) u90 90) u100 100),(R Z7431 u116 116)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R u127 Z3292 127),(R (R Z5608 u36 36) u100 100),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u104 (R Z2077 u100 100) 104),Z3745,(R Z5819 u106 106),(R u104 (R Z2077 u100 100) 104)⟩⟩⟩,⟨⟨⟨Z261,Z2146,Z3827,(R (R Z6156 u74 74) u110 110)⟩,⟨(R u79 (R u76 Z789 76) 79),(R Z2478 u40 40),Z4899,(R (R (R Z7035 u70 70) u116 116) u122 122)⟩,⟨Z1388,(R (R Z3123 u116 116) u122 122),(R Z5341 u86 86),(R (R Z7684 u110 110) u122 122)⟩,⟨(R Z1788 u36 36),Z3452,(R (R Z5716 u36 36) u100 100),(R Z1788 u36 36)⟩⟩,⟨⟨Z469,Z2242,Z3876,(R (R Z6695 u110 110) u118 118)⟩,⟨Z978,Z2757,(R (R Z5117 u36 36) u100 100),(R (R Z7117 u74 74) u122 122)⟩,⟨Z1427,(R Z3202 u30 30),(R (R Z5402 u86 86) u106 106),(R (R Z7812 u110 110) u116 116)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z3589,(R (R Z5767 u36 36) u100 100),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩⟩,⟨⟨(R u15 Z621 15),(R Z2345 u110 110),(R (R Z4758 u36 36) u100 100),(R (R Z6819 u68 68) u98 98)⟩,⟨(R u88 Z1156 88),(R (R Z2883 u24 24) u40 40),Z5164,Z7295⟩,⟨(R u94 Z1536 94),(R u127 Z3263 127),(R Z5556 u90 90),(R u94 Z1536 94)⟩,⟨(R u104 Z2004 104),Z3639,(R (R Z5783 u36 36) u100 100),(R u104 Z2004 104)⟩⟩,⟨⟨(R u79 Z743 79),Z2366,(R (R Z4849 u36 36) u100 100),(R Z6974 u70 70)⟩,⟨Z1259,(R u127 Z3050 127),(R (R (R Z5248 u36 36) u84 84) u100 100),(R (R Z7596 u98 98) u122 122)⟩,⟨(R (R Z1628 u24 24) u30 30),(R u127 Z3296 127),(R (R Z5616 u36 36) u100 100),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u104 (R Z2082 u100 100) 104),Z3759,(R Z5846 u106 106),(R u104 (R Z2082 u100 100) 104)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R (R (R Z2133 u73 73) u97 97) u106 106) u121 121),Z3764,(R (R Z6027 u68 68) u122 122)⟩,⟨(R u79 Z751 79),(R u63 (R u15 Z2417 15) 63),(R (R Z4864 u36 36) u100 100),(R (R Z6993 u70 70) u98 98)⟩,⟨Z1291,Z3085,(R (R (R (R Z5270 u36 36) u84 84) u100 100) u106 106),(R (R Z7632 u118 118) u122 122)⟩,⟨(R u94 (R u88 Z1647 88) 94),Z3324,(R (R Z5668 u36 36) u100 100),(R u94 (R u88 Z1647 88) 94)⟩⟩,⟨⟨(R u15 Z302 15),Z2154,Z3832,(R (R Z6563 u98 98) u118 118)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R u49 Z2524 49) u50 50),(R Z5069 u84 84),(R Z7070 u74 74)⟩,⟨Z1395,(R u63 Z3128 63),(R (R (R Z5373 u36 36) u86 86) u100 100),(R (R Z7745 u98 98) u116 116)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z3498,(R (R Z5755 u36 36) u100 100),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z2264 u12 12) u36 36),Z3885,(R (R (R Z6728 u68 68) u70 70) u116 116)⟩,⟨Z1023,(R Z2774 u50 50),(R (R Z5148 u36 36) u100 100),(R (R (R Z7136 u74 74) u98 98) u122 122)⟩,⟨(R Z1470 u30 30),(R u63 Z3238 63),(R (R (R Z5532 u36 36) u90 90) u100 100),(R (R (R Z7850 u110 110) u116 116) u122 122)⟩,⟨Z1932,Z3614,(R (R (R Z5772 u36 36) u100 100) u106 106),Z1932⟩⟩,⟨⟨(R u79 Z660 79),Z2353,(R (R Z4777 u84 84) u106 106),(R (R (R Z6847 u68 68) u98 98) u122 122)⟩,⟨(R u88 Z1217 88),(R u49 Z2921 49),(R Z5177 u106 106),(R Z7341 u118 118)⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u63 Z3269 63),(R (R Z5567 u90 90) u106 106),(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩,⟨(R u104 Z2064 104),Z3680,(R (R Z5788 u36 36) u100 100),(R u104 Z2064 104)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u12 12) u36 36),Z2139,Z3793,(R (R Z6095 u70 70) u118 118)⟩,⟨(R u15 Z762 15),(R u127 (R u79 Z2443 79) 127),(R Z4869 u106 106),(R (R Z7012 u70 70) u110 110)⟩,⟨(R (R Z1310 u18 18) u30 30),Z3093,(R (R (R Z5275 u36 36) u84 84) u100 100),(R (R Z7649 u98 98) u116 116)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z3359,(R (R Z5709 u36 36) u100 100),(R u49 (R u1 Z1679 1) 49)⟩⟩,⟨⟨(R u79 Z346 79),Z2214,Z3860,(R Z6599 u122 122)⟩,⟨Z940,Z2656,(R Z5106 u90 90),(R (R Z7104 u74 74) u116 116)⟩,⟨Z1401,(R u127 Z3166 127),(R (R (R Z5378 u36 36) u86 86) u100 100),(R (R Z7756 u98 98) u116 116)⟩,⟨Z1893,Z3534,(R (R Z5760 u36 36) u100 100),Z1893⟩⟩,⟨⟨(R u76 Z610 76),(R (R Z2289 u100 100) u106 106),(R Z4419 u90 90),(R (R Z6742 u68 68) u74 74)⟩,⟨(R (R (R (R Z1072 u69 69) u81 81) u86 86) u117 117),(R u63 Z2826 63),(R (R Z5153 u36 36) u100 100),(R (R Z7159 u74 74) u110 110)⟩,⟨(R u94 Z1480 94),(R u127 Z3249 127),(R (R (R Z5546 u36 36) u90 90) u100 100),(R u94 Z1480 94)⟩,⟨Z1942,Z3618,(R (R Z5776 u36 36) u100 100),Z1942⟩⟩,⟨⟨(R Z696 u30 30),Z2359,(R Z4814 u90 90),(R (R (R Z6898 u70 70) u74 74) u116 116)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z2981,(R (R (R (R Z5198 u36 36) u84 84) u86 86) u100 100),(R Z7387 u122 122)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R u63 Z3273 63),(R Z5585 u90 90),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u104 Z2071 104),Z3733,(R Z5801 u106 106),(R u104 Z2071 104)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z2143,Z3816,(R Z6140 u74 74)⟩,⟨(R u79 (R u76 Z785 76) 79),(R Z2475 u40 40),(R Z4888 u106 106),(R (R (R Z7031 u70 70) u110 110) u116 116)⟩,⟨Z1357,(R (R Z3119 u116 116) u122 122),(R (R Z5296 u84 84) u106 106),(R Z7665 u118 118)⟩,⟨(R (R Z1737 u2 2) u50 50),Z3397,(R (R Z5713 u36 36) u100 100),(R (R Z1737 u2 2) u50 50)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z2231,Z3868,(R Z6660 u110 110)⟩,⟨(R (R (R (R Z966 u67 67) u81 81) u84 84) u115 115),(R u49 Z2706 49),(R Z5111 u90 90),(R (R Z7114 u74 74) u110 110)⟩,⟨Z1409,(R Z3199 u30 30),(R (R Z5383 u86 86) u106 106),(R (R (R Z7764 u98 98) u110 110) u118 118)⟩,⟨(R (R Z1919 u69 69) u97 97),Z3566,(R (R Z5764 u36 36) u100 100),(R (R Z1919 u69 69) u97 97)⟩⟩,⟨⟨(R u76 (R Z616 u68 68) 76),Z2340,(R (R Z4575 u36 36) u100 100),(R Z6781 u68 68)⟩,⟨(R (R Z1100 u24 24) u30 30),Z2859,(R Z5158 u106 106),(R (R (R Z7169 u74 74) u110 110) u122 122)⟩,⟨Z1499,(R u127 Z3254 127),(R (R (R Z5550 u36 36) u90 90) u100 100),Z1499⟩,⟨Z1977,Z3633,(R (R Z5780 u36 36) u100 100),Z1977⟩⟩,⟨⟨(R u15 Z732 15),Z2363,(R Z4821 u90 90),(R (R Z6930 u70 70) u118 118)⟩,⟨Z1236,(R u63 Z3030 63),(R (R (R Z5228 u84 84) u90 90) u106 106),(R Z7575 u116 116)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R u127 Z3293 127),(R (R (R Z5610 u36 36) u100 100) u106 106),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u104 (R Z2078 u100 100) 104),Z3746,(R Z5822 u106 106),(R u104 (R Z2078 u100 100) 104)⟩⟩⟩,⟨⟨⟨Z262,Z2150,Z3828,(R (R Z6168 u74 74) u122 122)⟩,⟨(R u79 (R u76 Z790 76) 79),(R Z2479 u40 40),(R (R Z5059 u84 84) u90 90),(R Z7056 u74 74)⟩,⟨Z1390,Z3124,(R (R Z5345 u86 86) u106 106),(R (R Z7685 u116 116) u118 118)⟩,⟨(R Z1789 u36 36),Z3456,(R Z5718 u106 106),(R Z1789 u36 36)⟩⟩,⟨⟨Z478,Z2243,Z3877,(R (R Z6700 u110 110) u122 122)⟩,⟨Z979,Z2767,(R Z5120 u106 106),(R (R Z7131 u74 74) u98 98)⟩,⟨(R u76 Z1430 76),(R Z3203 u30 30),(R (R Z5464 u36 36) u100 100),(R (R Z7813 u110 110) u118 118)⟩,⟨Z1924,Z3591,(R (R (R Z5768 u36 36) u100 100) u106 106),Z1924⟩⟩,⟨⟨(R u15 Z622 15),Z2349,(R Z4761 u106 106),(R Z6821 u68 68)⟩,⟨(R u88 Z1161 88),(R (R Z2884 u24 24) u40 40),(R Z5165 u106 106),(R Z7304 u116 116)⟩,⟨(R u94 Z1542 94),(R u63 Z3265 63),(R Z5558 u90 90),(R u94 Z1542 94)⟩,⟨Z2029,Z3641,(R (R Z5784 u36 36) u100 100),Z2029⟩⟩,⟨⟨(R u79 Z744 79),Z2367,Z4855,(R (R Z6978 u70 70) u110 110)⟩,⟨Z1261,(R u127 Z3051 127),(R (R (R Z5258 u36 36) u84 84) u100 100),(R Z7604 u122 122)⟩,⟨(R Z1629 u30 30),(R u127 Z3297 127),(R Z5636 u106 106),(R Z1629 u30 30)⟩,⟨Z2083,Z3760,(R Z5849 u106 106),Z2083⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R (R (R (R Z2134 u73 73) u97 97) u106 106) u121 121),Z3765,(R (R Z6063 u70 70) u98 98)⟩,⟨(R u79 Z757 79),(R u63 (R u15 Z2420 15) 63),(R (R Z4865 u36 36) u100 100),(R (R (R Z6997 u70 70) u98 98) u110 110)⟩,⟨Z1292,Z3086,(R (R (R Z5272 u36 36) u84 84) u100 100),(R Z7644 u98 98)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z3325,(R (R Z5669 u36 36) u100 100),(R u49 (R u1 Z1669 1) 49)⟩⟩,⟨⟨(R u15 Z309 15),Z2155,Z3847,(R (R Z6567 u98 98) u122 122)⟩,⟨(R u49 (R u1 Z831 1) 49),(R u49 Z2596 49),(R (R (R Z5078 u36 36) u86 86) u100 100),(R (R Z7081 u74 74) u122 122)⟩,⟨Z1396,(R u63 Z3140 63),(R (R (R Z5374 u36 36) u86 86) u100 100),(R (R Z7746 u98 98) u118 118)⟩,⟨Z1871,Z3510,(R (R Z5757 u36 36) u100 100),Z1871⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R u76 Z2275 76),Z3886,(R (R (R Z6729 u68 68) u70 70) u118 118)⟩,⟨Z1025,(R Z2776 u50 50),(R (R (R Z5150 u36 36) u100 100) u106 106),(R (R Z7144 u74 74) u122 122)⟩,⟨(R Z1471 u30 30),(R u63 Z3241 63),(R (R (R Z5542 u36 36) u90 90) u100 100),(R (R (R Z7852 u116 116) u118 118) u122 122)⟩,⟨Z1933,Z3615,(R (R (R Z5773 u36 36) u100 100) u106 106),Z1933⟩⟩,⟨⟨Z671,Z2354,(R (R (R Z4789 u36 36) u86 86) u100 100),(R (R Z6873 u68 68) u122 122)⟩,⟨(R u88 Z1218 88),(R u49 Z2927 49),Z5183,(R Z7342 u122 122)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R u63 Z3270 63),(R Z5578 u90 90),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u104 Z2065 104),Z3703,(R Z5797 u106 106),(R u104 Z2065 104)⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u36 36),Z2140,Z3794,(R (R Z6099 u70 70) u122 122)⟩,⟨(R u15 Z766 15),(R u127 (R u79 Z2446 79) 127),(R Z4883 u106 106),(R (R Z7013 u70 70) u116 116)⟩,⟨(R (R Z1314 u18 18) u30 30),Z3094,(R (R (R Z5276 u36 36) u84 84) u100 100),(R (R Z7650 u98 98) u118 118)⟩,⟨(R (R Z1734 u2 2) u36 36),Z3392,(R (R (R Z5710 u36 36) u100 100) u106 106),(R (R Z1734 u2 2) u36 36)⟩⟩,⟨⟨Z353,Z2217,Z3861,(R Z6616 u110 110)⟩,⟨Z941,Z2665,(R Z5107 u90 90),(R (R Z7106 u74 74) u122 122)⟩,⟨Z1403,Z3177,(R (R (R Z5379 u36 36) u86 86) u100 100),(R (R Z7758 u98 98) u122 122)⟩,⟨Z1894,Z3543,(R (R (R Z5761 u36 36) u100 100) u106 106),Z1894⟩⟩,⟨⟨(R u76 (R (R Z612 u68 68) u74 74) 76),Z2300,(R (R Z4513 u36 36) u100 100),(R (R (R Z6747 u68 68) u74 74) u122 122)⟩,⟨(R (R (R (R Z1074 u69 69) u81 81) u86 86) u117 117),(R u127 Z2840 127),(R (R Z5154 u36 36) u100 100),(R (R Z7162 u74 74) u122 122)⟩,⟨(R u94 Z1482 94),(R u127 Z3250 127),(R (R (R Z5547 u36 36) u90 90) u100 100),(R u94 Z1482 94)⟩,⟨Z1943,Z3619,(R (R Z5777 u36 36) u100 100),Z1943⟩⟩,⟨⟨(R Z697 u30 30),Z2360,(R (R (R Z4816 u36 36) u90 90) u100 100),(R (R (R Z6900 u70 70) u74 74) u122 122)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z2984,(R (R Z5199 u84 84) u86 86),(R (R Z7395 u116 116) u118 118)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R u63 Z3274 63),(R (R Z5598 u36 36) u100 100),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u104 Z2072 104),Z3735,Z5807,(R u104 Z2072 104)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z2144,Z3823,(R Z6148 u74 74)⟩,⟨(R u79 Z786 79),(R Z2476 u40 40),Z4890,(R (R (R Z7032 u70 70) u110 110) u118 118)⟩,⟨Z1364,(R (R Z3121 u116 116) u122 122),(R (R (R (R Z5330 u36 36) u86 86) u90 90) u100 100),(R Z7677 u122 122)⟩,⟨Z1765,Z3399,(R (R Z5714 u36 36) u100 100),Z1765⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z2240,Z3874,(R Z6667 u118 118)⟩,⟨(R (R (R (R Z967 u67 67) u81 81) u84 84) u115 115),(R u49 Z2707 49),(R Z5112 u90 90),(R (R Z7115 u74 74) u116 116)⟩,⟨Z1412,(R Z3200 u30 30),(R (R Z5390 u86 86) u106 106),(R (R (R Z7765 u98 98) u110 110) u122 122)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z3575,(R (R Z5765 u36 36) u100 100),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩⟩,⟨⟨(R u76 (R (R Z617 u68 68) u74 74) 76),(R Z2343 u110 110),(R Z4751 u84 84),(R (R Z6790 u68 68) u116 116)⟩,⟨Z1129,Z2870,Z5160,(R (R (R Z7171 u74 74) u116 116) u122 122)⟩,⟨(R u94 Z1529 94),(R u127 Z3255 127),(R (R Z5552 u90 90) u106 106),(R u94 Z1529 94)⟩,⟨(R Z2001 u40 40),Z3635,(R (R Z5781 u36 36) u100 100),(R Z2001 u40 40)⟩⟩,⟨⟨(R u15 Z741 15),Z2364,(R Z4823 u90 90),(R (R Z6970 u70 70) u122 122)⟩,⟨Z1241,(R u63 Z3037 63),(R (R (R Z5237 u36 36) u84 84) u100 100),(R Z7577 u122 122)⟩,⟨Z1606,(R u127 Z3294 127),(R (R Z5614 u36 36) u100 100),Z1606⟩,⟨(R u104 (R Z2079 u100 100) 104),Z3756,(R Z5842 u106 106),(R u104 (R Z2079 u100 100) 104)⟩⟩⟩,⟨⟨⟨Z263,Z2151,Z3829,(R Z6539 u98 98)⟩,⟨(R u79 (R u76 Z791 76) 79),(R u104 Z2497 104),(R (R (R Z5063 u36 36) u84 84) u100 100),(R (R Z7058 u74 74) u98 98)⟩,⟨Z1392,(R u63 Z3125 63),(R Z5350 u86 86),(R (R Z7686 u116 116) u122 122)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u100 100),Z3458,(R Z5736 u106 106),(R (R (R Z1813 u67 67) u97 97) u100 100)⟩⟩,⟨⟨(R (R Z483 u2 2) u12 12),Z2245,Z3878,(R (R Z6711 u118 118) u122 122)⟩,⟨Z980,Z2768,(R Z5131 u106 106),(R (R Z7132 u74 74) u98 98)⟩,⟨(R u76 Z1439 76),(R (R (R Z3224 u110 110) u118 118) u122 122),(R (R (R Z5466 u36 36) u100 100) u106 106),(R Z7836 u122 122)⟩,⟨Z1929,Z3595,(R (R (R Z5769 u36 36) u100 100) u106 106),Z1929⟩⟩,⟨⟨(R u15 Z634 15),Z2350,(R (R Z4770 u84 84) u90 90),(R (R Z6827 u68 68) u118 118)⟩,⟨Z1174,(R u104 (R u88 Z2895 88) 104),(R Z5172 u106 106),(R Z7331 u122 122)⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u63 Z3266 63),(R Z5561 u90 90),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨(R u104 Z2058 104),Z3642,(R (R Z5785 u36 36) u100 100),(R u104 Z2058 104)⟩⟩,⟨⟨(R u79 Z746 79),Z2368,(R (R Z4859 u36 36) u100 100),(R (R Z6979 u70 70) u116 116)⟩,⟨(R (R (R Z1282 u73 73) u81 81) u90 90),(R u127 Z3063 127),(R (R Z5261 u84 84) u106 106),(R Z7622 u122 122)⟩,⟨(R (R Z1630 u24 24) u30 30),Z3317,(R Z5637 u106 106),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2104,Z3761,Z5865,Z2104⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R (R (R Z2135 u73 73) u97 97) u121 121),Z3771,(R (R Z6087 u70 70) u110 110)⟩,⟨(R u15 Z760 15),(R u63 (R u15 Z2421 15) 63),(R (R Z4866 u36 36) u100 100),(R (R (R Z6998 u70 70) u98 98) u116 116)⟩,⟨Z1298,Z3087,(R (R (R Z5273 u36 36) u84 84) u100 100),(R Z7646 u98 98)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z3351,(R (R Z5671 u36 36) u100 100),(R u49 (R u1 Z1675 1) 49)⟩⟩,⟨⟨(R u15 Z320 15),Z2156,Z3854,(R Z6588 u110 110)⟩,⟨Z917,(R u49 Z2597 49),(R Z5103 u90 90),(R (R Z7097 u74 74) u98 98)⟩,⟨Z1398,(R u127 Z3153 127),(R (R (R (R Z5375 u36 36) u86 86) u100 100) u106 106),(R Z7754 u98 98)⟩,⟨Z1873,Z3517,(R (R Z5758 u36 36) u100 100),Z1873⟩⟩,⟨⟨(R u79 Z557 79),(R u76 Z2278 76),Z4153,(R (R Z6736 u68 68) u74 74)⟩,⟨Z1046,(R Z2778 u50 50),(R (R Z5151 u36 36) u100 100),(R (R Z7151 u74 74) u122 122)⟩,⟨(R u94 Z1478 94),(R u63 Z3247 63),(R (R (R Z5543 u36 36) u90 90) u100 100),(R u94 Z1478 94)⟩,⟨Z1934,Z3616,(R (R Z5774 u36 36) u100 100),Z1934⟩⟩,⟨⟨(R Z694 u30 30),Z2355,(R (R Z4792 u86 86) u106 106),(R (R (R Z6881 u68 68) u116 116) u118 118)⟩,⟨(R u88 Z1228 88),Z2977,Z5186,(R Z7356 u98 98)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R u63 Z3271 63),(R Z5580 u90 90),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u104 Z2066 104),Z3719,(R Z5798 u106 106),(R u104 Z2066 104)⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u12 12) u36 36),Z2141,Z3800,(R (R Z6131 u74 74) u98 98)⟩,⟨(R u15 Z767 15),(R u127 (R u79 Z2447 79) 127),(R Z4885 u106 106),(R (R Z7014 u70 70) u118 118)⟩,⟨Z1341,Z3096,(R (R Z5293 u84 84) u106 106),(R (R Z7651 u98 98) u122 122)⟩,⟨(R (R (R Z1735 u2 2) u36 36) u50 50),Z3393,(R (R Z5711 u36 36) u100 100),(R (R (R Z1735 u2 2) u36 36) u50 50)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z2218,Z3864,(R Z6623 u118 118)⟩,⟨(R (R (R Z964 u67 67) u81 81) u84 84),(R (R Z2670 u36 36) u50 50),(R (R Z5108 u90 90) u106 106),(R (R Z7108 u74 74) u98 98)⟩,⟨Z1405,Z3194,(R (R (R Z5380 u36 36) u86 86) u100 100),(R (R Z7762 u98 98) u122 122)⟩,⟨Z1899,Z3553,(R (R Z5762 u36 36) u100 100),Z1899⟩⟩,⟨⟨(R u76 (R (R Z613 u68 68) u74 74) 76),Z2318,(R (R Z4515 u36 36) u100 100),(R Z6764 u68 68)⟩,⟨Z1086,(R u127 Z2841 127),(R (R Z5155 u36 36) u100 100),(R (R Z7166 u74 74) u122 122)⟩,⟨(R u94 Z1483 94),(R u127 Z3251 127),(R (R (R Z5548 u36 36) u90 90) u100 100),(R u94 Z1483 94)⟩,⟨Z1944,Z3620,(R (R Z5778 u36 36) u100 100),Z1944⟩⟩,⟨⟨(R (R (R Z719 u70 70) u74 74) u110 110),Z2361,(R Z4818 u90 90),(R Z6920 u70 70)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z2986 u50 50),(R (R (R Z5201 u84 84) u86 86) u106 106),(R Z7422 u122 122)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R u127 Z3291 127),(R Z5601 u106 106),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u104 Z2076 104),Z3739,Z5816,(R u104 Z2076 104)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z2145,Z3826,(R (R Z6155 u74 74) u110 110)⟩,⟨(R u79 Z788 79),Z2477,Z4892,(R (R (R Z7034 u70 70) u116 116) u118 118)⟩,⟨Z1377,(R Z3122 u116 116),(R (R (R Z5333 u86 86) u90 90) u106 106),(R (R Z7683 u110 110) u118 118)⟩,⟨(R Z1787 u36 36),Z3420,(R (R Z5715 u36 36) u100 100),(R Z1787 u36 36)⟩⟩,⟨⟨(R u1 Z415 1),Z2241,Z3875,(R Z6683 u118 118)⟩,⟨(R (R (R Z969 u67 67) u81 81) u115 115),(R u49 Z2719 49),(R Z5114 u90 90),(R (R Z7116 u74 74) u118 118)⟩,⟨(R u76 Z1426 76),(R Z3201 u30 30),(R (R Z5398 u86 86) u106 106),(R (R (R Z7767 u98 98) u116 116) u122 122)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z3578,(R (R Z5766 u36 36) u100 100),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩⟩,⟨⟨Z618,(R Z2344 u110 110),(R Z4754 u90 90),(R (R Z6817 u68 68) u122 122)⟩,⟨(R Z1154 u24 24),(R Z2880 u40 40),Z5161,(R (R (R Z7172 u74 74) u118 118) u122 122)⟩,⟨(R u94 Z1530 94),(R u127 Z3257 127),(R Z5555 u90 90),(R u94 Z1530 94)⟩,⟨(R Z2002 u40 40),Z3637,(R (R Z5782 u36 36) u100 100),(R Z2002 u40 40)⟩⟩,⟨⟨(R u79 Z742 79),Z2365,(R Z4825 u90 90),(R (R Z6972 u70 70) u98 98)⟩,⟨Z1242,Z3042,(R (R Z5240 u84 84) u106 106),(R (R Z7593 u98 98) u110 110)⟩,⟨(R (R Z1627 u24 24) u30 30),(R u127 Z3295 127),(R (R Z5615 u36 36) u100 100),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u104 (R Z2081 u100 100) 104),Z3758,(R Z5843 u106 106),(R u104 (R Z2081 u100 100) 104)⟩⟩⟩,⟨⟨⟨Z267,Z2152,Z3830,(R (R Z6555 u98 98) u110 110)⟩,⟨(R u79 Z794 79),(R Z2503 u110 110),(R Z5064 u84 84),(R Z7062 u74 74)⟩,⟨Z1393,(R u63 Z3126 63),(R (R (R Z5363 u36 36) u86 86) u100 100),(R (R Z7687 u118 118) u122 122)⟩,⟨(R (R (R (R Z1814 u67 67) u97 97) u100 100) u115 115),Z3464,(R (R Z5753 u36 36) u100 100),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u115 115)⟩⟩,⟨⟨Z512,Z2248,Z3879,(R (R Z6715 u68 68) u70 70)⟩,⟨Z990,Z2769,(R (R Z5138 u36 36) u100 100),(R (R (R Z7133 u74 74) u98 98) u110 110)⟩,⟨(R (R Z1442 u84 84) u90 90),(R u63 Z3232 63),(R Z5529 u90 90),(R (R Z7839 u110 110) u122 122)⟩,⟨Z1930,Z3596,(R (R (R Z5770 u36 36) u100 100) u106 106),Z1930⟩⟩,⟨⟨(R u79 Z647 79),Z2351,(R (R (R Z4774 u36 36) u84 84) u100 100),(R (R Z6828 u68 68) u122 122)⟩,⟨Z1181,(R u104 (R u88 Z2905 88) 104),(R Z5173 u106 106),(R Z7333 u98 98)⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u63 Z3267 63),(R Z5563 u90 90),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨(R u104 Z2059 104),Z3661,(R (R Z5786 u36 36) u100 100),(R u104 Z2059 104)⟩⟩,⟨⟨(R u79 Z747 79),Z2369,(R (R (R Z4861 u36 36) u100 100) u106 106),(R (R Z6980 u70 70) u118 118)⟩,⟨(R (R (R (R Z1285 u73 73) u81 81) u90 90) u121 121),Z3071,(R (R (R Z5268 u36 36) u84 84) u100 100),(R (R Z7629 u110 110) u122 122)⟩,⟨(R u94 (R u88 Z1643 88) 94),Z3318,(R (R Z5653 u36 36) u100 100),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R (R (R Z2130 u97 97) u106 106) u121 121),Z3762,(R (R Z6016 u68 68) u110 110),(R (R (R Z2130 u97 97) u106 106) u121 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11746 ok11746)
