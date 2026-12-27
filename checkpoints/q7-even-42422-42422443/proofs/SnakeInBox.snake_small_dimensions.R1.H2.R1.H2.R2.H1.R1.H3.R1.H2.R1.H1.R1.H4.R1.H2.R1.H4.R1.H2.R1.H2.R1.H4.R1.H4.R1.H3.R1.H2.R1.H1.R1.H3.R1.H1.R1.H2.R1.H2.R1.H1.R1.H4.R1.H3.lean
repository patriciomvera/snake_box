import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s29251 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819749701120606252) (lf 1044943972181000260) (lf 57349)) (node (lf 57727112241161) (lf 9150548923247225389096) (lf 57727112241161) (lf 57727112241161)) (node (lf 12322920488879339945998) (lf 1098983324385181746) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16712114361) (lf 81371108769812) (lf 16712114361) (lf 16712114361))) (node (node (lf 2885787659) (lf 13087146056) (lf 2885787659) (lf 2885787659)) (node (lf 103915460059277) (lf 837765192095268910) (lf 103915460059277) (lf 103915460059277)) (node (lf 8389369947) (lf 6125057697579801018376) (lf 8389369947) (lf 8389369947)) (node (lf 3293443) (lf 891802890871013412) (lf 3293443) (lf 3293443))) (node (node (lf 117108525670533) (lf 116553870114840) (lf 117108525670533) (lf 117108525670533)) (node (lf 30239992635415) (lf 963870381587365942) (lf 30239992635415) (lf 30239992635415)) (node (lf 66527500755017) (lf 9002902895471056437256) (lf 66527500755017) (lf 66527500755017)) (node (lf 3473729) (lf 101166478819370) (lf 3473729) (lf 3473729))) (node (node (lf 270359) (lf 85767142047772) (lf 270359) (lf 270359)) (node (lf 139100905906333) (lf 105012756447244) (lf 139100905906333) (lf 139100905906333)) (node (lf 16846332147) (lf 891789699281633292) (lf 16846332147) (lf 16846332147)) (node (lf 3408249) (lf 846774593728774194) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1335435) (lf 107213927350316) (lf 8560199086184591867974) (lf 1335435)) (node (lf 828755251310133384) (lf 9297942734051098345516) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8929206034056095482002) (lf 105015977803836) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846250203) (lf 81371108966420) (lf 16846250203) (lf 16846250203))) (node (node (lf 1946263563) (lf 981902379597906006) (lf 1946263563) (lf 1946263563)) (node (lf 96218744414351) (lf 1135002771931070510) (lf 96218744414351) (lf 96218744414351)) (node (lf 1892581) (lf 7453232278088559411208) (lf 1892581) (lf 1892581)) (node (lf 3375389) (lf 1044925280752042020) (lf 3375389) (lf 3375389))) (node (node (lf 14429642887) (lf 117655261069336) (lf 14429642887) (lf 14429642887)) (node (lf 9076653869361651925158) (lf 117655261069384) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136355080093864) (lf 666609717912698892) (lf 136355080093864) (lf 136355080093864)) (node (lf 3359055) (lf 909820590465564714) (lf 3359055) (lf 3359055))) (node (node (lf 303139) (lf 774711498374479912) (lf 303139) (lf 303139)) (node (lf 565315) (lf 1098983322371915796) (lf 565315) (lf 565315)) (node (lf 68727329169461) (lf 9002749779680795328532) (lf 68727329169461) (lf 68727329169461)) (node (lf 3441023) (lf 909830491170488380) (lf 3441023) (lf 3441023)))) (node (node (node (lf 9463472261) (lf 102265520603188) (lf 1098989367538319434) (lf 9463472261)) (node (lf 129205167038635) (lf 837764093523214380) (lf 129205167038635) (lf 129205167038635)) (node (lf 16443416725) (lf 1098989372571549770) (lf 16443416725) (lf 16443416725)) (node (lf 114852675792886373586534460) (lf 7305676355290286866468) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1433743) (lf 954848888546885656) (lf 1433743) (lf 1433743)) (node (lf 1466419) (lf 100063074762804) (lf 1466419) (lf 1466419)) (node (lf 7315726437) (lf 74774038839304) (lf 7315726437) (lf 7315726437)) (node (lf 3227943) (lf 801732000385220646) (lf 3227943) (lf 3227943))) (node (node (lf 10537361555) (lf 774704901304713244) (lf 10537361555) (lf 10537361555)) (node (lf 11585104750433446281242) (lf 1135043453861691504) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 7315742765) (lf 765688905688498188) (lf 7315742765) (lf 7315742765)) (node (lf 3359067) (lf 134152767569968) (lf 3359067) (lf 3359067))) (node (node (lf 125905692598437) (lf 9150368779262130241576) (lf 125905692598437) (lf 125905692598437)) (node (lf 117661100425350) (lf 105014501408806) (lf 117661100425350) (lf 117661100425350)) (node (lf 1135041812513980628) (lf 1044916484390125588) (lf 1135041812513980628) (lf 1135041812513980628)) (node (lf 119859854393368) (lf 111063023190090) (lf 119859854393368) (lf 119859854393368)))) (node (node (node (lf 13355835527) (lf 981891933365026870) (lf 13355835527) (lf 13355835527)) (node (lf 33538124898317) (lf 1135001672419491884) (lf 33538124898317) (lf 33538124898317)) (node (lf 2040021) (lf 7305541231908302716936) (lf 2040021) (lf 2040021)) (node (lf 2056383) (lf 9002812838871671652388) (lf 2056383) (lf 2056383))) (node (node (lf 12013723795) (lf 94562832187416) (lf 12013723795) (lf 12013723795)) (node (lf 8929061901273685835922) (lf 138546787237940) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7047274535) (lf 846751501300236296) (lf 7047274535) (lf 7047274535)) (node (lf 3375413) (lf 891803992932794406) (lf 3375413) (lf 3375413))) (node (node (lf 85835946946058649289785356) (lf 819740897712701468) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1548349) (lf 909832137216704520) (lf 1548349) (lf 1548349)) (node (lf 70926084186161) (lf 101164465750028) (lf 70926084186161) (lf 70926084186161)) (node (lf 3244397) (lf 111057922768944) (lf 3244397) (lf 3244397))) (node (node (lf 127005338443943) (lf 981877083783888936) (lf 127005338443943) (lf 127005338443943)) (node (lf 6107521035) (lf 103360468844592) (lf 6107521035) (lf 6107521035)) (node (lf 2039929) (lf 945857086750343188) (lf 2039929) (lf 2039929)) (node (lf 954870333855924252) (lf 8560181066288524214332) (lf 954870333855924252) (lf 954870333855924252))))) (node (node (node (node (lf 155659) (lf 94568939323436) (lf 1044946171204288580) (lf 155659)) (node (lf 57727649128457) (lf 1116985074618597416) (lf 57727649128457) (lf 57727649128457)) (node (lf 63227757764691) (lf 111063493705802) (lf 63227757764691) (lf 63227757764691)) (node (lf 8389615723) (lf 891794096254402580) (lf 8389615723) (lf 8389615723))) (node (node (lf 5033517067) (lf 117660831105102) (lf 5033517067) (lf 5033517067)) (node (lf 95119165653132) (lf 1116988373152989230) (lf 95119165653132) (lf 95119165653132)) (node (lf 6241820701) (lf 828752500516749320) (lf 6241820701) (lf 6241820701)) (node (lf 3293449) (lf 90167201792036) (lf 3293449) (lf 3293449))) (node (node (lf 116558232961156) (lf 100060390408216) (lf 116558232961156) (lf 116558232961156)) (node (lf 1396180759362191382) (lf 1135007169977909302) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 66528037642281) (lf 945830694713180168) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178821) (lf 846770192997908522) (lf 3178821) (lf 3178821))) (node (node (lf 188431) (lf 1116978477548503068) (lf 188431) (lf 188431)) (node (lf 1135011022429847708) (lf 860277698713649172) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16577880243) (lf 909804097791148044) (lf 16577880243) (lf 16577880243)) (node (lf 3506553) (lf 1098976173398458418) (lf 3506553) (lf 3506553)))) (node (node (node (lf 7158066364012550996100) (lf 1135014320024813612) (lf 9002956972751445442630) (lf 7158066364012550996100)) (node (lf 1044936279962452104) (lf 94563234906156) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 51132995624981) (lf 111063492804676) (lf 51132995624981) (lf 51132995624981)) (node (lf 2072701) (lf 1098959680724369428) (lf 2072701) (lf 2072701))) (node (node (lf 95118293049483) (lf 119859854573658) (lf 95118293049483) (lf 95118293049483)) (node (lf 855780147877691534) (lf 954858786031042606) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1876131) (lf 828755799051681800) (lf 1876131) (lf 1876131)) (node (lf 3522845) (lf 6936741474914936373286) (lf 3522845) (lf 3522845))) (node (node (lf 18143619751945) (lf 6346436651858344083484) (lf 18143619751945) (lf 18143619751945)) (node (lf 136901614297257) (lf 116555749425230) (lf 136901614297257) (lf 136901614297257)) (node (lf 7315742763) (lf 828752500785184780) (lf 7315742763) (lf 7315742763)) (node (lf 3490127) (lf 101167015542832) (lf 3490127) (lf 3490127))) (node (node (lf 1351843) (lf 7822194198753371848744) (lf 1351843) (lf 1351843)) (node (lf 1630403) (lf 105015709827108) (lf 1630403) (lf 1630403)) (node (lf 112434676557187076642734132) (lf 7748380189865518874644) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (node (lf 13086867491) (lf 1098981675520393276) (lf 13086867491) (lf 13086867491)))) (node (node (node (lf 11074117765) (lf 116561319460916) (lf 127550597431388) (lf 11074117765)) (node (lf 8633913991695816810658) (lf 9297996777246626889772) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 12618104422856248672278) (lf 127556167467100) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139105000128700) (lf 846766893926055972) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 1171597) (lf 774711497837576216) (lf 1171597) (lf 1171597)) (node (lf 92484965266054652776169490) (lf 1116994970222805044) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 7852630117) (lf 801715505026449416) (lf 7852630117) (lf 7852630117)) (node (lf 3162411) (lf 1098979475289178150) (lf 3162411) (lf 3162411))) (node (node (lf 12550627475) (lf 7822194192156302082076) (lf 12550627475) (lf 12550627475)) (node (lf 138001394393267) (lf 127556167467103) (lf 138001394393267) (lf 138001394393267)) (node (lf 8389501029) (lf 101164465389580) (lf 8389501029) (lf 8389501029)) (node (lf 3318163) (lf 1044938474622779440) (lf 3318163) (lf 3318163))) (node (node (lf 8412490009117514285188) (lf 954855485616848936) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 40136939708425) (lf 860290894329774122) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121147495) (lf 6936777493816350752788) (lf 8121147495) (lf 8121147495)) (node (lf 138551552344088) (lf 1098993770148298834) (lf 138551552344088) (lf 138551552344088)))) (node (node (node (lf 7305658333200028598407) (lf 107214866595898) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26941055082509) (lf 9150539918246993887276) (lf 26941055082509) (lf 26941055082509)) (node (lf 104576584825608357357961242) (lf 666607514862911496) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 137455464202430) (lf 909828290805055524) (lf 137455464202430) (lf 137455464202430))) (node (node (lf 14161436819) (lf 94565516541976) (lf 14161436819) (lf 14161436819)) (node (lf 29140480991253) (lf 1117009263874179124) (lf 29140480991253) (lf 29140480991253)) (node (lf 16040927463) (lf 8560136001704948105224) (lf 16040927463) (lf 16040927463)) (node (lf 3359031) (lf 1044926379995136038) (lf 3359031) (lf 3359031))) (node (node (lf 85837127663780156267462668) (lf 954848888547082268) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8389107771) (lf 1098983321566609416) (lf 8389107771) (lf 8389107771)) (node (lf 13577312605488510992432) (lf 846753700323491852) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3408241) (lf 7248511024) (lf 3408241) (lf 3408241))) (node (node (lf 127005875364007) (lf 954855485617061928) (lf 127005875364007) (lf 127005875364007)) (node (lf 1053962173196812426) (lf 12818546736) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1693423836756623476) (lf 1098979474081218580) (lf 1693423836756623476) (lf 1693423836756623476)) (node (lf 1116999920441557020) (lf 909830486070214716) (lf 1116999920441557020) (lf 1116999920441557020))))) (node (node (node (node (lf 1204357) (lf 954857689941966892) (lf 1098993765584617540) (lf 1204357)) (node (lf 128104447402149) (lf 6715398563727063498796) (lf 128104447402149) (lf 128104447402149)) (node (lf 102158438020455122562727954) (lf 12819300460) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8255266875) (lf 909808494763917332) (lf 8255266875) (lf 8255266875))) (node (node (lf 13624254603) (lf 138551552344142) (lf 13624254603) (lf 13624254603)) (node (lf 26941189349415) (lf 837765193034842158) (lf 26941189349415) (lf 26941189349415)) (node (lf 778327) (lf 738665111853760520) (lf 778327) (lf 778327)) (node (lf 3293461) (lf 891802893421166628) (lf 3293461) (lf 3293461))) (node (node (lf 1677910035) (lf 116553870278680) (lf 1677910035) (lf 1677910035)) (node (lf 101717107859607) (lf 9150566947541339553850) (lf 101717107859607) (lf 101717107859607)) (node (lf 108807456308923179341512744) (lf 1098953083654471688) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3293509) (lf 846770195682263082) (lf 3293509) (lf 3293509))) (node (node (lf 1564827) (lf 954848890426392604) (lf 1564827) (lf 1564827)) (node (lf 1564855) (lf 105015709696020) (lf 1564855) (lf 1564855)) (node (lf 9224480056519836713138) (lf 738671705970737172) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3391869) (lf 9002902918560800620594) (lf 3391869) (lf 3391869)))) (node (node (node (lf 2483101701) (lf 95668450951214) (lf 1044943972449714246) (lf 2483101701)) (node (lf 58827831894059) (lf 94565516607532) (lf 58827831894059) (lf 58827831894059)) (node (lf 64327672045637) (lf 12818677828) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727329366109) (lf 747687702660694052) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 95118293049477) (lf 138546787516451) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719405) (lf 9150548926545760272430) (lf 3288719405) (lf 3288719405)) (node (lf 1892515) (lf 8560054936911655288840) (lf 1892515) (lf 1892515)) (node (lf 3178789) (lf 846767993437683750) (lf 3178789) (lf 3178789))) (node (node (lf 1261021641035644936) (lf 756690504540028956) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 136351858475176) (lf 981901274516242516) (lf 136351858475176) (lf 136351858475176)) (node (lf 16040943787) (lf 7453223273088327909388) (lf 16040943787) (lf 16040943787)) (node (lf 3391829) (lf 103366441533488) (lf 3391829) (lf 3391829))) (node (node (lf 1351717) (lf 9150359772062875484200) (lf 1351717) (lf 1351717)) (node (lf 6778691653) (lf 909832139095752740) (lf 6778691653) (lf 6778691653)) (node (lf 139104933028069) (lf 765693307761541140) (lf 139104933028069) (lf 139104933028069)) (node (lf 95668450738200) (lf 12348784708) (lf 95668450738200) (lf 95668450738200)))) (node (node (node (lf 4764803079) (lf 136350381572148) (lf 4764803079) (lf 4764803079)) (node (lf 1417261) (lf 981879282807144492) (lf 1417261) (lf 1417261)) (node (lf 14430134423) (lf 1099005865245966440) (lf 14430134423) (lf 14430134423)) (node (lf 1056887) (lf 90167201628196) (lf 1056887) (lf 1056887))) (node (node (lf 1204243) (lf 954855485616750616) (lf 1204243) (lf 1204243)) (node (lf 102816619585683) (lf 119852807815220) (lf 102816619585683) (lf 102816619585683)) (node (lf 7852564517) (lf 846777894142705672) (lf 7852564517) (lf 7852564517)) (node (lf 3178801) (lf 846767996659007526) (lf 3178801) (lf 3178801))) (node (node (lf 14698373275) (lf 9297933718055750565916) (lf 14698373275) (lf 14698373275)) (node (lf 102816351084699) (lf 860277697908342792) (lf 102816351084699) (lf 102816351084699)) (node (lf 7584211023) (lf 76971988353036) (lf 7584211023) (lf 7584211023)) (node (lf 3260771) (lf 111055641018416) (lf 3260771) (lf 3260771))) (node (node (lf 30239724216359) (lf 1134999473396023336) (lf 30239724216359) (lf 30239724216359)) (node (lf 1477220814650114056) (lf 105014769713194) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16712130803) (lf 7748434233061047418900) (lf 16712130803) (lf 16712130803)) (node (lf 783715955829489692) (lf 1099005864776204392) (lf 783715955829489692) (lf 783715955829489692)))) (node (node (node (lf 9740205152082650513412) (lf 1135014320964337722) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 59926672416781) (lf 9298122878036193493036) (lf 59926672416781) (lf 59926672416781)) (node (lf 138003407790235) (lf 666607516205088776) (lf 138003407790235) (lf 138003407790235)) (node (lf 8658034801) (lf 1098979475154960420) (lf 8658034801) (lf 8658034801))) (node (node (lf 15944596496389) (lf 95662343831576) (lf 15944596496389) (lf 15944596496389)) (node (lf 64325524299813) (lf 1117010363385823284) (lf 64325524299813) (lf 64325524299813)) (node (lf 16040911047) (lf 909801896486141960) (lf 16040911047) (lf 16040911047)) (node (lf 3359035) (lf 1098969576329019430) (lf 3359035) (lf 3359035))) (node (node (lf 103914386186381) (lf 1116978477548339228) (lf 103914386186381) (lf 103914386186381)) (node (lf 8389107765) (lf 105012756086796) (lf 8389107765) (lf 8389107765)) (node (lf 1990771) (lf 846753703007846412) (lf 1990771) (lf 1990771)) (node (lf 3506545) (lf 846777896961278002) (lf 3506545) (lf 3506545))) (node (node (lf 8486322021408760414342) (lf 1134999473396236328) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7315628107) (lf 105015709941810) (lf 7315628107) (lf 7315628107)) (node (lf 136905775554793) (lf 8560136008302017871892) (lf 136905775554793) (lf 136905775554793)) (node (lf 878296496611885096) (lf 103361341521980) (lf 878296496611885096) (lf 878296496611885096))))) (node (node (node (node (lf 1204359) (lf 981891932693938220) (lf 127550597431364) (lf 1204359)) (node (lf 101716168319113) (lf 7822203208151649861676) (lf 101716168319113) (lf 101716168319113)) (node (lf 133605092909203) (lf 909832140706365500) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980599003) (lf 945837291782946836) (lf 16980599003) (lf 16980599003))) (node (node (lf 13624369291) (lf 116555749425219) (lf 13624369291) (lf 13624369291)) (node (lf 61026049810471) (lf 954858784151896110) (lf 61026049810471) (lf 61026049810471)) (node (lf 942181) (lf 747672308155727880) (lf 942181) (lf 942181)) (node (lf 3424537) (lf 909817291930681380) (lf 3424537) (lf 3424537))) (node (node (lf 5838921751) (lf 7516831768) (lf 5838921751) (lf 5838921751)) (node (lf 135801968418983) (lf 981901273039798344) (lf 135801968418983) (lf 135801968418983)) (node (lf 136355080093924) (lf 6051198665889813790732) (lf 136355080093924) (lf 136355080093924)) (node (lf 3375433) (lf 93465736675370) (lf 3375433) (lf 3375433))) (node (node (lf 104463940632718) (lf 981870488190664732) (lf 104463940632718) (lf 104463940632718)) (node (lf 175930450870304) (lf 945860935041040404) (lf 175930450870304) (lf 175930450870304)) (node (lf 68727597867093) (lf 738671707312914452) (lf 68727597867093) (lf 68727597867093)) (node (lf 3539325) (lf 9003056040948131495986) (lf 3539325) (lf 3539325)))) (node (node (node (lf 4630618117) (lf 95668451278894) (lf 1044946171204436042) (lf 4630618117)) (node (lf 102816082665643) (lf 7822239236948668891180) (lf 102816082665643) (lf 102816082665643)) (node (lf 12544308438262509764628) (lf 108864469696582) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 114852675792889672658419804) (lf 765702099828031524) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 5301723143) (lf 756690501989793816) (lf 5301723143) (lf 5301723143)) (node (lf 3288703017) (lf 100060390408244) (lf 3288703017) (lf 3288703017)) (node (lf 1990851) (lf 74771354484744) (lf 1990851) (lf 1990851)) (node (lf 3309861) (lf 91266713255974) (lf 3309861) (lf 3309861))) (node (node (lf 1946378251) (lf 756690506821730332) (lf 1946378251) (lf 1946378251)) (node (lf 67624059232299) (lf 1117010363386036310) (lf 67624059232299) (lf 67624059232299)) (node (lf 1126030764498567338) (lf 6936723446222775697420) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3424599) (lf 115461069619248) (lf 3424599) (lf 3424599))) (node (node (lf 88255274378863047984037892) (lf 6862972514117985091624) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630687948871) (lf 105014367191076) (lf 56630687948871) (lf 56630687948871)) (node (lf 9298276040563618513108) (lf 81368424251412) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 13086867480) (lf 909835988728627270) (lf 13086867480) (lf 13086867480)))) (node (node (node (lf 10134560903) (lf 138551552344116) (lf 10134560903) (lf 10134560903)) (node (lf 59926672416811) (lf 954857684640317484) (lf 59926672416811) (lf 59926672416811)) (node (lf 1108003719927611542) (lf 630578717843881992) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 974959) (lf 801730898189238308) (lf 974959) (lf 974959))) (node (node (lf 10134659219) (lf 1134999473395925016) (lf 10134659219) (lf 10134659219)) (node (lf 837769598262853778) (lf 116553870327860) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16443547813) (lf 101164197314568) (lf 16443547813) (lf 16443547813)) (node (lf 3162419) (lf 91265639677990) (lf 3162419) (lf 3162419))) (node (node (lf 33537050976269) (lf 7822203199355556839452) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227824150620029098) (lf 105015709597704) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16040911023) (lf 801717706734059532) (lf 16040911023) (lf 16040911023)) (node (lf 3211625) (lf 134148203774000) (lf 3211625) (lf 3211625))) (node (node (lf 88859811120685952419553314) (lf 9297996775047603634216) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 6107553867) (lf 105015306240048) (lf 6107553867) (lf 6107553867)) (node (lf 16577880279) (lf 846777894948012052) (lf 16577880279) (lf 16577880279)) (node (lf 878301993364799516) (lf 103360267583548) (lf 878301993364799516) (lf 878301993364799516)))) (node (node (node (lf 11342520455) (lf 117653516124227) (lf 11342520455) (lf 11342520455)) (node (lf 59927477723149) (lf 1116987273641852972) (lf 59927477723149) (lf 59927477723149)) (node (lf 137453651968154) (lf 666607517815701512) (lf 137453651968154) (lf 137453651968154)) (node (lf 3187075) (lf 846766896073637924) (lf 3187075) (lf 3187075))) (node (node (lf 46732801187861) (lf 1135002771930857496) (lf 46732801187861) (lf 46732801187861)) (node (lf 11363716799950764785700) (lf 136347495825460) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 15503777959) (lf 74774039003144) (lf 15503777959) (lf 15503777959)) (node (lf 3350935) (lf 828760199379959850) (lf 3350935) (lf 3350935))) (node (node (lf 103364630364308) (lf 837755297430192156) (lf 103364630364308) (lf 103364630364308)) (node (lf 95509714816837451367415836) (lf 105012756250636) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7986896947) (lf 1044912086343778316) (lf 7986896947) (lf 7986896947)) (node (lf 3309941) (lf 1044936280565940274) (lf 3309941) (lf 3309941))) (node (node (lf 22542605918217) (lf 9150539916047970631720) (lf 22542605918217) (lf 22542605918217)) (node (lf 6241689613) (lf 945860937054306354) (lf 6241689613) (lf 6241689613)) (node (lf 136905775456441) (lf 909808493555908628) (lf 136905775456441) (lf 136905775456441)) (node (lf 1134999476013858856) (lf 1098981670956924988) (lf 1134999476013858856) (lf 1134999476013858856)))))) (node (node (node (node (node (lf 90117) (lf 878301994438541356) (lf 108858899480644) (lf 90117)) (node (lf 26940786647049) (lf 9298122875837170237480) (lf 26940786647049) (lf 26940786647049)) (node (lf 12322920488879339913230) (lf 105015978426428) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16712016057) (lf 1098959680724041748) (lf 16712016057) (lf 16712016057))) (node (node (lf 2885804043) (lf 136352529055816) (lf 2885804043) (lf 2885804043)) (node (lf 103915460010125) (lf 95662343880750) (lf 103915460010125) (lf 103915460010125)) (node (lf 6241869853) (lf 6272631650169745866760) (lf 6241869853) (lf 6241869853)) (node (lf 3350935) (lf 909817289648930852) (lf 3350935) (lf 3350935))) (node (node (lf 85771907383428) (lf 7516618776) (lf 85771907383428) (lf 85771907383428)) (node (lf 65424633258023) (lf 100063074910262) (lf 65424633258023) (lf 65424633258023)) (node (lf 62129454227529) (lf 909801897694150664) (lf 62129454227529) (lf 62129454227529)) (node (lf 3506497) (lf 1044936280029069354) (lf 3506497) (lf 3506497))) (node (node (lf 270351) (lf 954848888547246108) (lf 270351) (lf 270351)) (node (lf 103916332482716) (lf 1044940126306500620) (lf 103916332482716) (lf 103916332482716)) (node (lf 16443662547) (lf 9002902897670079692812) (lf 16443662547) (lf 16443662547)) (node (lf 3424633) (lf 9002857882564526833714) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1597579) (lf 1116987276527599660) (lf 909835983628353606) (lf 1597579)) (node (lf 1044936279962468516) (lf 819749693805723692) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1744981) (lf 103361341546556) (lf 1744981) (lf 1744981)) (node (lf 16846250171) (lf 1098959680724238356) (lf 16846250171) (lf 16846250171))) (node (node (lf 3020136461) (lf 117660831318102) (lf 3020136461) (lf 3020136461)) (node (lf 131403384971431) (lf 954858784151945262) (lf 131403384971431) (lf 131403384971431)) (node (lf 1925349) (lf 747672311108517896) (lf 1925349) (lf 1925349)) (node (lf 3391773) (lf 9003056033251550101540) (lf 3391773) (lf 3391773))) (node (node (lf 14429905047) (lf 119854284357656) (lf 14429905047) (lf 14429905047)) (node (lf 9076653869361651925142) (lf 119854284357704) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136355080077480) (lf 6125057699778824273932) (lf 136355080077480) (lf 136355080077480)) (node (lf 3408207) (lf 93465736871978) (lf 3408207) (lf 3408207))) (node (node (lf 319523) (lf 6862963506918730334248) (lf 319523) (lf 319523)) (node (lf 581699) (lf 860280998322323492) (lf 581699) (lf 581699)) (node (lf 112434676557187077582389332) (lf 747678905225494548) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3506559) (lf 103366441795644) (lf 3506559) (lf 3506559)))) (node (node (node (lf 10000343173) (lf 13086818356) (lf 1044950569250947154) (lf 10000343173)) (node (lf 102816082649227) (lf 7822257251347178405932) (lf 102816082649227) (lf 102816082649227)) (node (lf 134154714497172) (lf 1044950575089516626) (lf 134154714497172) (lf 134154714497172)) (node (lf 139105067245757) (lf 765702103854563364) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 11745222795) (lf 963856087935844376) (lf 11745222795) (lf 11745222795)) (node (lf 32439284441139) (lf 102259413696564) (lf 32439284441139) (lf 32439284441139)) (node (lf 7852597349) (lf 1098953083654111240) (lf 7852597349) (lf 7852597349)) (node (lf 3309863) (lf 846777896155971622) (lf 3309863) (lf 3309863))) (node (node (lf 10537361547) (lf 6715389547731715719196) (lf 10537361547) (lf 10537361547)) (node (lf 11585104750433446215706) (lf 105013293342740) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 8389533805) (lf 828755799320117260) (lf 8389533805) (lf 8389533805)) (node (lf 3391835) (lf 103358656905264) (lf 3391835) (lf 3391835))) (node (node (lf 125905424130181) (lf 9297942731852075089960) (lf 125905424130181) (lf 125905424130181)) (node (lf 126457193447558) (lf 105014769352746) (lf 126457193447558) (lf 126457193447558)) (node (lf 1135043461982748884) (lf 81371108605972) (lf 1135043461982748884) (lf 1135043461982748884)) (node (lf 10939662360) (lf 1044946176573243466) (lf 10939662360) (lf 10939662360)))) (node (node (node (lf 11208417415) (lf 1135007172595253302) (lf 11208417415) (lf 11208417415)) (node (lf 59927477723179) (lf 7896161321232462676012) (lf 59927477723179) (lf 59927477723179)) (node (lf 16644751572) (lf 8559919828922833928200) (lf 16644751572) (lf 16644751572)) (node (lf 2023663) (lf 846777896021753892) (lf 2023663) (lf 2023663))) (node (node (lf 14161207443) (lf 94563234840600) (lf 14161207443) (lf 14161207443)) (node (lf 33538661834789) (lf 963886874261880884) (lf 33538661834789) (lf 33538661834789)) (node (lf 7449927719) (lf 7305757404690416893960) (lf 7449927719) (lf 7449927719)) (node (lf 3391797) (lf 8560199068592405823526) (lf 3391797) (lf 3391797))) (node (node (lf 85837127537679366701088780) (lf 837755296490618908) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 4094124085) (lf 945860934235734024) (lf 4094124085) (lf 4094124085)) (node (lf 70926084153393) (lf 1044936278015803404) (lf 70926084153393) (lf 70926084153393)) (node (lf 3342701) (lf 115454895603760) (lf 3342701) (lf 3342701))) (node (node (lf 100616656707719) (lf 92366493515816) (lf 100616656707719) (lf 100616656707719)) (node (lf 128657491845314) (lf 12818350128) (lf 128657491845314) (lf 128657491845314)) (node (lf 66528440393833) (lf 101165002620948) (lf 66528440393833) (lf 66528440393833)) (node (lf 963877533110681628) (lf 891816087560699964) (lf 963877533110681628) (lf 963877533110681628))))) (node (node (node (node (lf 77978150488493595035746308) (lf 107213927022636) (lf 111057922768964) (lf 77978150488493595035746308)) (node (lf 10920940892388331913224) (lf 1134999473396514856) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 47834460741651) (lf 115461540216914) (lf 47834460741651) (lf 47834460741651)) (node (lf 8389615707) (lf 8560181044298291658772) (lf 8389615707) (lf 8389615707))) (node (node (lf 9597722763) (lf 119859854393422) (lf 9597722763) (lf 9597722763)) (node (lf 103365704237196) (lf 1135002771930906670) (lf 103365704237196) (lf 103365704237196)) (node (lf 68725718556701) (lf 6936714436824497684488) (lf 68725718556701) (lf 68725718556701)) (node (lf 3326217) (lf 1098968476817063972) (lf 3326217) (lf 3326217))) (node (node (lf 954848892909928580) (lf 100063074762776) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101717107957927) (lf 954865381221662778) (lf 101717107957927) (lf 101717107957927)) (node (lf 62129453998121) (lf 9002956938666584981512) (lf 62129453998121) (lf 62129453998121)) (node (lf 3195205) (lf 7453331375972059414570) (lf 3195205) (lf 3195205))) (node (node (lf 10551960966120767406094) (lf 1134992876326420508) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 1135011022429847708) (lf 860280997248581652) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16846315731) (lf 76973062455308) (lf 16846315731) (lf 16846315731)) (node (lf 3539321) (lf 7453376416366379712562) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1089541) (lf 95668450787374) (lf 1044943972181180486) (lf 1089541)) (node (lf 1400875) (lf 954857684640104492) (lf 1400875) (lf 1400875)) (node (lf 64327135158341) (lf 115461539381316) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727732084845) (lf 747687701318516772) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10537246853) (lf 1117012567442522202) (lf 10537246853) (lf 10537246853)) (node (lf 1071961176664260774) (lf 9150539919346505515054) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1925351) (lf 6936741458422261956616) (lf 1925351) (lf 1925351)) (node (lf 3408159) (lf 765703203366191142) (lf 3408159) (lf 3408159))) (node (node (lf 10330320810210796666888) (lf 6420223628153316507676) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12416630952) (lf 136347495825486) (lf 12416630952) (lf 12416630952)) (node (lf 8255266859) (lf 6936714439023520940044) (lf 8255266859) (lf 8255266859)) (node (lf 3539279) (lf 846774590507466800) (lf 3539279) (lf 3539279))) (node (node (lf 1368227) (lf 7895981175048344272936) (lf 1368227) (lf 1368227)) (node (lf 1663171) (lf 101166076387364) (lf 1663171) (lf 1663171)) (node (lf 139104933028083) (lf 747678909252026388) (lf 139104933028083) (lf 139104933028083)) (node (lf 107212852920344) (lf 108863999754308) (lf 107212852920344) (lf 107212852920344)))) (node (node (node (lf 11074183301) (lf 117660831105076) (lf 1099005860212703324) (lf 11074183301)) (node (lf 8633859947400709554314) (lf 94563235069996) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12618104422856248573974) (lf 12818677852) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980590780) (lf 90164517273636) (lf 16980590780) (lf 16980590780))) (node (node (lf 1171593) (lf 783718697226534936) (lf 1171593) (lf 1171593)) (node (lf 92487031301390908245950482) (lf 1135009369000722484) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7315693637) (lf 8560090965708674318344) (lf 7315693637) (lf 7315693637)) (node (lf 3195179) (lf 846767993974652966) (lf 3195179) (lf 3195179))) (node (node (lf 14698111123) (lf 7895981168451274506268) (lf 14698111123) (lf 14698111123)) (node (lf 103916399583387) (lf 134153237332063) (lf 103916399583387) (lf 103916399583387)) (node (lf 8389500973) (lf 846753699786522636) (lf 8389500973) (lf 8389500973)) (node (lf 3514795) (lf 103361341259824) (lf 3514795) (lf 3514795))) (node (node (lf 1026913085091496068) (lf 981877083783725096) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 57729259986953) (lf 105014769516586) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121147479) (lf 801722102096216084) (lf 8121147479) (lf 8121147479)) (node (lf 756694358065217564) (lf 12348915804) (lf 756694358065217564) (lf 756694358065217564)))) (node (node (node (lf 1122313) (lf 954870335869190202) (lf 1122313) (lf 1122313)) (node (lf 59926672416805) (lf 9298113870836938735660) (lf 59926672416805) (lf 59926672416805)) (node (lf 104576584825608357357895706) (lf 6567707497755597504520) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658067577) (lf 101166076362788) (lf 8658067577) (lf 8658067577))) (node (node (lf 7748434236364146507923) (lf 1116987273641295896) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64324987412517) (lf 1135023662652096564) (lf 64324987412517) (lf 64324987412517)) (node (lf 16577798375) (lf 846751503984590856) (lf 16577798375) (lf 16577798375)) (node (lf 3424567) (lf 91266713616422) (lf 3424567) (lf 3424567))) (node (node (lf 85837127663781805736230924) (lf 963856087936040988) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723570860061) (lf 860268902083624972) (lf 68723570860061) (lf 68723570860061)) (node (lf 13577380161132323242032) (lf 7453331359479384997900) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3441009) (lf 134148203970608) (lf 3441009) (lf 3441009))) (node (node (lf 6715398561535624495238) (lf 981877083783938088) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6241738821) (lf 127556167467056) (lf 6241738821) (lf 6241738821)) (node (lf 1693419988264583272) (lf 846758098370002964) (lf 1693419988264583272) (lf 1693419988264583272)) (node (lf 1134996726765027356) (lf 9002920938456868274236) (lf 1134996726765027356) (lf 1134996726765027356))))) (node (node (node (node (lf 1335429) (lf 954870334929666092) (lf 127550328897604) (lf 1335429)) (node (lf 101716168335497) (lf 6862972516317008347180) (lf 101716168335497) (lf 101716168335497)) (node (lf 133605361361107) (lf 12348915807) (lf 133605361361107) (lf 133605361361107)) (node (lf 8255135803) (lf 8560199058696801173524) (lf 8255135803) (lf 8255135803))) (node (node (lf 11476787339) (lf 963886881576763476) (lf 11476787339) (lf 11476787339)) (node (lf 26941189316623) (lf 7822257252446690033710) (lf 26941189316623) (lf 26941189316623)) (node (lf 778319) (lf 8560027915313891016712) (lf 778319) (lf 778319)) (node (lf 3326229) (lf 9002902910864219226148) (lf 3326229) (lf 3326229))) (node (node (lf 1677910023) (lf 117653516124184) (lf 1677910023) (lf 1677910023)) (node (lf 135802102669479) (lf 1116994970223247418) (lf 135802102669479) (lf 135802102669479)) (node (lf 108807751456828358694338600) (lf 1044909887589253128) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3342661) (lf 9002857878166480322602) (lf 3342661) (lf 3342661))) (node (node (lf 1237135) (lf 9150539909450900865052) (lf 1237135) (lf 1237135)) (node (lf 1564847) (lf 860290892853379092) (lf 1564847) (lf 1564847)) (node (lf 2007157) (lf 6567779561946705330196) (lf 2007157) (lf 2007157)) (node (lf 3416479) (lf 909824987438334002) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630585349) (lf 954858789453594670) (lf 9003056051943247773766) (lf 4630585349)) (node (lf 90068884532267570048622626) (lf 1116987273641361452) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 51132995510293) (lf 134153237332036) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727329366077) (lf 7453232293481722200100) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 774704907278172292) (lf 138546787516483) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 62125695688749) (lf 1116988373153480750) (lf 62125695688749) (lf 62125695688749)) (node (lf 1990891) (lf 765686710691774472) (lf 1990891) (lf 1990891)) (node (lf 3195173) (lf 91264028901414) (lf 3195173) (lf 3195173))) (node (node (lf 1261025489527685128) (lf 7822176177757792567324) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 16644513960) (lf 1117009263874408532) (lf 16644513960) (lf 16644513960)) (node (lf 16846250187) (lf 8560027917512914272268) (lf 16846250187) (lf 16846250187)) (node (lf 3424597) (lf 12348588080) (lf 3424597) (lf 3424597))) (node (node (lf 29140078370853) (lf 9297933724652820332584) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681115941660810297348) (lf 945860936114782244) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 139104933028053) (lf 801722100888240148) (lf 139104933028053) (lf 139104933028053)) (node (lf 13086654488) (lf 127555697705028) (lf 13086654488) (lf 13086654488)))) (node (node (node (lf 2617434119) (lf 136347495456820) (lf 2617434119) (lf 2617434119)) (node (lf 26941055131685) (lf 94565516771372) (lf 26941055131685) (lf 26941055131685)) (node (lf 16577650887) (lf 134153237332076) (lf 16577650887) (lf 16577650887)) (node (lf 1056879) (lf 1098968476816900132) (lf 1056879) (lf 1056879))) (node (node (lf 3422724115) (lf 981877083783626776) (lf 3422724115) (lf 3422724115)) (node (lf 133603213631667) (lf 7516782644) (lf 133603213631667) (lf 133603213631667)) (node (lf 6778560549) (lf 101164197117960) (lf 6778560549) (lf 6778560549)) (node (lf 3211569) (lf 9002857875967457067046) (lf 3211569) (lf 3211569))) (node (node (lf 8043618171440365453450) (lf 783712100559470620) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138001260109979) (lf 860280996443275272) (lf 138001260109979) (lf 138001260109979)) (node (lf 7584210991) (lf 1044912086343614476) (lf 7584210991) (lf 7584210991)) (node (lf 3309923) (lf 6174572592) (lf 3309923) (lf 3309923))) (node (node (lf 30239724199943) (lf 819747498674798632) (lf 30239724199943) (lf 30239724199943)) (node (lf 1477237857281687560) (lf 1044940128319766570) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16712130791) (lf 801722103706828820) (lf 16712130791) (lf 16712130791)) (node (lf 89620667072540) (lf 134152767570028) (lf 89620667072540) (lf 89620667072540)))) (node (node (node (lf 79791760605869319544422404) (lf 13086867528) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 33538124849165) (lf 981879284283686956) (lf 33538124849165) (lf 33538124849165)) (node (lf 137453652033738) (lf 7305577260705321746440) (lf 137453652033738) (lf 137453652033738)) (node (lf 1056889) (lf 846766894463025188) (lf 1056889) (lf 1056889))) (node (node (lf 29139004497941) (lf 954858784151683096) (lf 29139004497941) (lf 29139004497941)) (node (lf 64325524299797) (lf 1135024762163740724) (lf 64325524299797) (lf 64325524299797)) (node (lf 16040911015) (lf 945830694041976840) (lf 16040911015) (lf 16040911015)) (node (lf 3391803) (lf 101166478655530) (lf 3391803) (lf 3391803))) (node (node (lf 103914386137229) (lf 1134992876326256668) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094009373) (lf 860285394758287372) (lf 4094009373) (lf 4094009373)) (node (lf 8255348851) (lf 891789696731480076) (lf 8255348851) (lf 8255348851)) (node (lf 3539313) (lf 101167015690290) (lf 3539313) (lf 3539313))) (node (node (lf 8486322024707295297670) (lf 7896161319033439420456) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6241738765) (lf 860290894866645042) (lf 6241738765) (lf 6241738765)) (node (lf 16712130805) (lf 846758101054357524) (lf 16712130805) (lf 16712130805)) (node (lf 819747502097350696) (lf 1098981670956793916) (lf 819747502097350696) (lf 819747502097350696))))) (node (node (node (node (lf 1335431) (lf 94565516541987) (lf 1099005860212703300) (lf 1335431)) (node (lf 128105521160357) (lf 7895990184446622285868) (lf 128105521160357) (lf 128105521160357)) (node (lf 8929206034056162730178) (lf 945860937725395004) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16980598971) (lf 945837292856688660) (lf 16980598971) (lf 16980598971))) (node (node (lf 13624500363) (lf 116561319690324) (lf 13624500363) (lf 13624500363)) (node (lf 11142328842871013457934) (lf 963865983540854830) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 876647) (lf 828753600028393480) (lf 876647) (lf 876647)) (node (lf 3473689) (lf 1044925280483508260) (lf 3473689) (lf 3473689))) (node (node (lf 12282159251) (lf 116555749425176) (lf 12282159251) (lf 12282159251)) (node (lf 135801968418967) (lf 116555749425224) (lf 135801968418967) (lf 135801968418967)) (node (lf 1117020816129425576) (lf 666609713886167052) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3424585) (lf 7453376411968333201450) (lf 3424585) (lf 3424585))) (node (node (lf 2214830105) (lf 1116978477548830748) (lf 2214830105) (lf 2214830105)) (node (lf 1441222253529661472) (lf 105013293318164) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 68727597867061) (lf 7305649324896429572116) (lf 68727597867061) (lf 68727597867061)) (node (lf 3359103) (lf 1098976173398786098) (lf 3359103) (lf 3359103)))) (node (node (node (lf 2483200005) (lf 107214061568046) (lf 111057922916426) (lf 2483200005)) (node (lf 96218878664843) (lf 7896026213243641315372) (lf 96218878664843) (lf 96218878664843)) (node (lf 16443416787) (lf 108864469827654) (lf 16443416787) (lf 16443416787)) (node (lf 114852675792889672658419772) (lf 828755800930730020) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5301985295) (lf 774704900767711256) (lf 5301985295) (lf 5301985295)) (node (lf 7583703085) (lf 100060793061428) (lf 7583703085) (lf 7583703085)) (node (lf 1990819) (lf 891787497708060680) (lf 1990819) (lf 1990819)) (node (lf 3326245) (lf 1098969576328527910) (lf 3326245) (lf 3326245))) (node (node (lf 3959660571) (lf 9150341751067296202780) (lf 3959660571) (lf 3959660571)) (node (lf 32439015923739) (lf 1135024762163953750) (lf 32439015923739) (lf 32439015923739)) (node (lf 7584194667) (lf 8560036924712169029644) (lf 7584194667) (lf 7584194667)) (node (lf 3473751) (lf 12348784688) (lf 3473751) (lf 3473751))) (node (node (lf 88255274414891845003001860) (lf 783718698971414568) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217785703672605851654) (lf 1098983323445657636) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1135043461982863588) (lf 891794094777827348) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 116561319460888) (lf 1044943977549987910) (lf 116561319460888) (lf 116561319460888)))) (node (node (node (lf 11208302727) (lf 107214598160438) (lf 11208302727) (lf 11208302727)) (node (lf 33538124898341) (lf 963864884029276204) (lf 33538124898341) (lf 33538124898341)) (node (lf 1761493) (lf 828739306377019400) (lf 1761493) (lf 1761493)) (node (lf 14093889000144529899614) (lf 7305712384087305895972) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 10403094675) (lf 783720896249823256) (lf 10403094675) (lf 10403094675)) (node (lf 1089973376620322978) (lf 119852807864372) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 134155989721252) (lf 1044936277747367944) (lf 134155989721252) (lf 134155989721252)) (node (lf 3195187) (lf 1044926379994939430) (lf 3195187) (lf 3195187))) (node (node (lf 51129237020685) (lf 783712104586002460) (lf 51129237020685) (lf 51129237020685)) (node (lf 9224227824150620029082) (lf 860290892048072712) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 131407344877742) (lf 846777894411141132) (lf 131407344877742) (lf 131407344877742)) (node (lf 3309929) (lf 1044943972181000240) (lf 3309929) (lf 3309929))) (node (node (lf 88859811084653856798556166) (lf 92364211814440) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7181295691) (lf 12819300400) (lf 7181295691) (lf 7181295691)) (node (lf 16577880247) (lf 101165002424340) (lf 16577880247) (lf 16577880247)) (node (lf 837759151358033948) (lf 1044938474622844988) (lf 837759151358033948) (lf 837759151358033948)))) (node (node (node (lf 11342520453) (lf 117660831105096) (lf 11342520453) (lf 11342520453)) (node (lf 90673421238059478307651596) (lf 1135001672419770412) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1126020317460381850) (lf 8559955857719852957704) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3195139) (lf 8560136017098110894116) (lf 3195139) (lf 3195139))) (node (node (lf 83418980840614172431630340) (lf 100059182432280) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11363716799950764785684) (lf 138546787516468) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 9076870068535266164902) (lf 1098953083654275080) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375425) (lf 6936777505910978658346) (lf 3375425) (lf 3375425))) (node (node (lf 103364630364300) (lf 7822257242551085383708) (lf 103364630364300) (lf 103364630364300)) (node (lf 103916399599773) (lf 891817738975625228) (lf 103916399599773) (lf 103916399599773)) (node (lf 8255332403) (lf 76973062258700) (lf 8255332403) (lf 8255332403)) (node (lf 3342709) (lf 101167016017970) (lf 3342709) (lf 3342709))) (node (node (lf 57727112241189) (lf 9298113868637915480104) (lf 57727112241189) (lf 57727112241189)) (node (lf 7315431437) (lf 105015306584114) (lf 7315431437) (lf 7315431437)) (node (lf 16712130745) (lf 945837291111743508) (lf 16712130745) (lf 16712130745)) (node (lf 783720904101576748) (lf 909835981346619460) (lf 783720904101576748) (lf 783720904101576748)))))) (node (node (node (node (node (lf 286725) (lf 837764099630121004) (lf 1098987168514752580) (lf 286725)) (node (lf 57727649128485) (lf 981877085260431400) (lf 57727649128485) (lf 57727649128485)) (node (lf 1728595) (lf 12819300420) (lf 1728595) (lf 1728595)) (node (lf 1121531563521933496) (lf 7453376399873705295892) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5033287691) (lf 138551552344136) (lf 5033287691) (lf 5033287691)) (node (lf 846771849111306380) (lf 954858784151732270) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 68725718605853) (lf 738665108900970504) (lf 68725718605853) (lf 68725718605853)) (node (lf 3178761) (lf 90166128050212) (lf 3178761) (lf 3178761))) (node (node (lf 954848892909928580) (lf 136347495333912) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1396146124410372118) (lf 954863184077553718) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 66527500738633) (lf 8560199052099731406856) (lf 66527500738633) (lf 66527500738633)) (node (lf 3522881) (lf 101166479147050) (lf 3522881) (lf 3522881))) (node (node (lf 221207) (lf 981870486714122268) (lf 221207) (lf 221207)) (node (lf 138551150198956) (lf 105012756578316) (lf 138551150198956) (lf 138551150198956)) (node (lf 16443662515) (lf 909804096717406220) (lf 16443662515) (lf 16443662515)) (node (lf 3449251) (lf 1044932977064706098) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335443) (lf 1116999921515298860) (lf 945864779573641286) (lf 1335443)) (node (lf 1044928033423917192) (lf 837764092583641132) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 51132995625029) (lf 1098983325056270396) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846119099) (lf 1044916484659019796) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537246859) (lf 1117010368419266646) (lf 10537246859) (lf 10537246859)) (node (lf 131403384971407) (lf 95665028448302) (lf 131403384971407) (lf 131403384971407)) (node (lf 1990885) (lf 8560036922513145774088) (lf 1990885) (lf 1990885)) (node (lf 3440925) (lf 1098968476817391652) (lf 3440925) (lf 3440925))) (node (node (lf 963870385950048390) (lf 136347495825432) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076653869361651826838) (lf 136347495825480) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925227) (lf 6272631652368769122316) (lf 1925227) (lf 1925227)) (node (lf 3440975) (lf 1044928579286925354) (lf 3440975) (lf 3440975))) (node (node (lf 352291) (lf 774711499716657192) (lf 352291) (lf 352291)) (node (lf 614467) (lf 105014366699556) (lf 614467) (lf 614467)) (node (lf 112434528969722038816768052) (lf 6936723450620822208532) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 3539327) (lf 1044938479991849020) (lf 3539327) (lf 3539327)))) (node (node (node (lf 11074084997) (lf 13086867508) (lf 1098993765584699474) (lf 11074084997)) (node (lf 129205167055019) (lf 837764096207568940) (lf 129205167055019) (lf 129205167055019)) (node (lf 1761367) (lf 115461539594322) (lf 1761367) (lf 1761367)) (node (lf 16980590836) (lf 801730896981262372) (lf 16980590836) (lf 16980590836))) (node (node (lf 11745222791) (lf 85769423388696) (lf 11745222791) (lf 11745222791)) (node (lf 63225878470707) (lf 954865381221548084) (lf 63225878470707) (lf 63225878470707)) (node (lf 7047258181) (lf 828760197098258440) (lf 7047258181) (lf 7047258181)) (node (lf 3326247) (lf 1044936279760633894) (lf 3326247) (lf 3326247))) (node (node (lf 12550643867) (lf 774704902646890524) (lf 12550643867) (lf 12550643867)) (node (lf 103916399648939) (lf 12819300447) (lf 103916399648939) (lf 103916399648939)) (node (lf 68727060930605) (lf 6936741460621285212172) (lf 68727060930605) (lf 68727060930605)) (node (lf 3490139) (lf 909830483788398640) (lf 3490139) (lf 3490139))) (node (node (lf 774711505958748292) (lf 92363808997416) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1035945575395639430) (lf 860285396771553322) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2023543) (lf 1098959680723877908) (lf 2023543) (lf 2023543)) (node (lf 13087146008) (lf 111063023321162) (lf 13087146008) (lf 13087146008)))) (node (node (node (lf 13355901063) (lf 1135014320695902262) (lf 13355901063) (lf 13355901063)) (node (lf 59926403964941) (lf 8043735273822407524396) (lf 59926403964941) (lf 59926403964941)) (node (lf 1794139) (lf 630578721870413832) (lf 1794139) (lf 1794139)) (node (lf 2023615) (lf 101166076166180) (lf 2023615) (lf 2023615))) (node (node (lf 12013756563) (lf 954857684640038936) (lf 12013756563) (lf 12013756563)) (node (lf 33538661834773) (lf 981901273039798324) (lf 33538661834773) (lf 33538661834773)) (node (lf 7986798631) (lf 7453331357280361742344) (lf 7986798631) (lf 7986798631)) (node (lf 3424565) (lf 909818391442309158) (lf 3424565) (lf 3424565))) (node (node (lf 85837127663781805736280084) (lf 85766739230748) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4094124077) (lf 105012488011784) (lf 4094124077) (lf 4094124077)) (node (lf 13577380161132323242088) (lf 101164465881100) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3285391) (lf 1044950569250865200) (lf 3285391) (lf 3285391))) (node (node (lf 127005875314855) (lf 1116985074618269736) (lf 127005875314855) (lf 127005875314855)) (node (lf 119860392116362) (lf 111063492804656) (lf 119860392116362) (lf 119860392116362)) (node (lf 70926621122665) (lf 1044936278552674324) (lf 70926621122665) (lf 70926621122665)) (node (lf 981891931620196380) (lf 909830484996472892) (lf 981891931620196380) (lf 981891931620196380))))) (node (node (node (node (lf 1106053) (lf 94568939372588) (lf 115454895603780) (lf 1106053)) (node (lf 101716168335525) (lf 9298275998224501112872) (lf 101716168335525) (lf 101716168335525)) (node (lf 50033483997203) (lf 12819300444) (lf 50033483997203) (lf 50033483997203)) (node (lf 8389615675) (lf 9002902902068126203924) (lf 8389615675) (lf 8389615675))) (node (node (lf 10403029131) (lf 13087146062) (lf 10403029131) (lf 10403029131)) (node (lf 103365704188044) (lf 819750794525327406) (lf 103365704188044) (lf 103365704188044)) (node (lf 8389369885) (lf 738665110243147784) (lf 8389369885) (lf 8389369885)) (node (lf 3178773) (lf 891802892347424804) (lf 3178773) (lf 3178773))) (node (node (lf 116558702747780) (lf 102262098051096) (lf 116558702747780) (lf 116558702747780)) (node (lf 101717107957911) (lf 102262098165818) (lf 101717107957911) (lf 101717107957911)) (node (lf 66527500509225) (lf 1044909887320719368) (lf 66527500509225) (lf 66527500509225)) (node (lf 3227973) (lf 846770194608521258) (lf 3227973) (lf 3227973))) (node (node (lf 1269911) (lf 954848888547295260) (lf 1269911) (lf 1269911)) (node (lf 138551150084252) (lf 105013292957716) (lf 138551150084252) (lf 138551150084252)) (node (lf 16846315699) (lf 1044912086612508684) (lf 16846315699) (lf 16846315699)) (node (lf 3187075) (lf 891810588928819250) (lf 3187075) (lf 3187075)))) (node (node (node (lf 872488965) (lf 95662008336430) (lf 108858899660870) (lf 872488965)) (node (lf 32438747504683) (lf 963864884029063212) (lf 32438747504683) (lf 32438747504683)) (node (lf 46734814781461) (lf 12818546756) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727732019261) (lf 828753601907441700) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 11610988677) (lf 1135026965952036954) (lf 11610988677) (lf 11610988677)) (node (lf 1071961176664260750) (lf 9298113871936450363438) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1990887) (lf 765686708007419912) (lf 1990887) (lf 1990887)) (node (lf 3490079) (lf 801731996492890150) (lf 3490079) (lf 3490079))) (node (node (lf 10330320810210796666888) (lf 756690502795198492) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 136351858475176) (lf 138546787516494) (lf 136351858475176) (lf 136351858475176)) (node (lf 7181262891) (lf 738667309266403340) (lf 7181262891) (lf 7181262891)) (node (lf 3162451) (lf 97863783039024) (lf 3162451) (lf 3162451))) (node (node (lf 1400995) (lf 8043555127638289121320) (lf 1400995) (lf 1400995)) (node (lf 1728707) (lf 105014366863396) (lf 1728707) (lf 1728707)) (node (lf 136905641320661) (lf 9002758786880050085908) (lf 136905641320661) (lf 136905641320661)) (node (lf 94568939094040) (lf 111063023042628) (lf 94568939094040) (lf 94568939094040)))) (node (node (node (lf 1105927) (lf 13087146036) (lf 134148204101724) (lf 1105927)) (node (lf 8633913990596238000266) (lf 954857684640268332) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14430134471) (lf 134153237332060) (lf 14430134471) (lf 14430134471)) (node (lf 16980541628) (lf 90166127886372) (lf 16980541628) (lf 16980541628))) (node (node (lf 1155209) (lf 92362466721816) (lf 1155209) (lf 1155209)) (node (lf 92487031319405306755432466) (lf 5235081268) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 7315693605) (lf 801715507710803976) (lf 7315693605) (lf 7315693605)) (node (lf 3391789) (lf 7453331373773036159014) (lf 3391789) (lf 3391789))) (node (node (lf 12550627467) (lf 774704905331245084) (lf 12550627467) (lf 12550627467)) (node (lf 138001394393259) (lf 860264503768612872) (lf 138001394393259) (lf 138001394393259)) (node (lf 110016824881924623630630956) (lf 76970377740300) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3162467) (lf 1098981670956531760) (lf 3162467) (lf 3162467))) (node (node (lf 1026915284114751620) (lf 92366493351976) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259970569) (lf 891817740988891178) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121147447) (lf 7305712375291212873748) (lf 8121147447) (lf 8121147447)) (node (lf 774708756574732316) (lf 134152767570012) (lf 774708756574732316) (lf 774708756574732316)))) (node (node (node (lf 40133852209157) (lf 981891933633462330) (lf 40133852209157) (lf 40133852209157)) (node (lf 33538393350157) (lf 963864885774172204) (lf 33538393350157) (lf 33538393350157)) (node (lf 138003407855819) (lf 828743704423596040) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658067569) (lf 1044936279626416164) (lf 8658067569) (lf 8658067569))) (node (node (lf 1220629) (lf 1135001672419213336) (lf 1220629) (lf 1220629)) (node (lf 64324987412501) (lf 981902372551442484) (lf 64324987412501) (lf 64324987412501)) (node (lf 15638257863) (lf 9002857859474782650376) (lf 15638257863) (lf 15638257863)) (node (lf 3506487) (lf 1044926380263669798) (lf 3506487) (lf 3506487))) (node (node (lf 86322065875085) (lf 981870486713958428) (lf 86322065875085) (lf 86322065875085)) (node (lf 4094074925) (lf 860277698176778252) (lf 4094074925) (lf 4094074925)) (node (lf 13577380161132323209264) (lf 846753701934104588) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3457393) (lf 127550597431344) (lf 3457393) (lf 3457393))) (node (node (lf 8486322024707362447522) (lf 92366493564968) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7315480645) (lf 12818677808) (lf 7315480645) (lf 7315480645)) (node (lf 1693423836756623464) (lf 7453331363877431509012) (lf 1693423836756623464) (lf 1693423836756623464)) (node (lf 1135014318951071772) (lf 945859283089244220) (lf 1135014318951071772) (lf 1135014318951071772))))) (node (node (node (node (lf 1597573) (lf 963877534184423468) (lf 7248511044) (lf 1597573)) (node (lf 128105521160359) (lf 783720897994670124) (lf 128105521160359) (lf 128105521160359)) (node (lf 133605361377491) (lf 134153237889140) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980599027) (lf 909808495837659156) (lf 16980599027) (lf 16980599027))) (node (node (lf 13624270987) (lf 981901280086278228) (lf 13624270987) (lf 13624270987)) (node (lf 61026184060967) (lf 837765195719196718) (lf 61026184060967) (lf 61026184060967)) (node (lf 843877) (lf 738665112927502344) (lf 843877) (lf 843877)) (node (lf 3375385) (lf 909817290856939556) (lf 3375385) (lf 3375385))) (node (node (lf 3691192343) (lf 7516782616) (lf 3691192343) (lf 3691192343)) (node (lf 135802102669463) (lf 116553870327880) (lf 135802102669463) (lf 135802102669463)) (node (lf 136904835915945) (lf 9003056017858387312648) (lf 136904835915945) (lf 136904835915945)) (node (lf 3162439) (lf 891806189405896746) (lf 3162439) (lf 3162439))) (node (node (lf 1564823) (lf 9298113862040845713436) (lf 1564823) (lf 1564823)) (node (lf 175925887369248) (lf 105013293121556) (lf 175925887369248) (lf 175925887369248)) (node (lf 66528306159701) (lf 828752501322055700) (lf 66528306159701) (lf 66528306159701)) (node (lf 3441021) (lf 909824988512075826) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1409392645) (lf 963865988708352046) (lf 1098987168515063878) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 1135001672419278892) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 64327672045589) (lf 909835989198389318) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727329235005) (lf 8560036937906308562980) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1171471) (lf 138551552344176) (lf 1171471) (lf 1171471)) (node (lf 3288719401) (lf 1135002771931398190) (lf 3288719401) (lf 3288719401)) (node (lf 1925315) (lf 101164196954120) (lf 1925315) (lf 1925315)) (node (lf 3227941) (lf 945847186716229670) (lf 3227941) (lf 3227941))) (node (node (lf 1261025489527668744) (lf 7895963154052764991516) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1531963) (lf 1135023662652325972) (lf 1531963) (lf 1531963)) (node (lf 16846250155) (lf 738667311950757900) (lf 16846250155) (lf 16846250155)) (node (lf 3359063) (lf 108863999754288) (lf 3359063) (lf 3359063))) (node (node (lf 88253503491431971867082756) (lf 783718697629237288) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 105014367060004) (lf 1630279) (lf 1630279)) (node (lf 136905641205973) (lf 101165002260500) (lf 136905641205973) (lf 136905641205973)) (node (lf 107214597963800) (lf 12348915780) (lf 107214597963800) (lf 107214597963800)))) (node (node (node (lf 4765048839) (lf 136352529055796) (lf 4765048839) (lf 4765048839)) (node (lf 33538393350187) (lf 1116987273641525292) (lf 33538393350187) (lf 33538393350187)) (node (lf 14430036119) (lf 5460866824533992112136) (lf 14430036119) (lf 14430036119)) (node (lf 1007735) (lf 828760198977306660) (lf 1007735) (lf 1007735))) (node (node (lf 5570207763) (lf 92366493253656) (lf 5570207763) (lf 5570207763)) (node (lf 133602945163411) (lf 136347495497780) (lf 133602945163411) (lf 133602945163411)) (node (lf 16443580645) (lf 891813890416492552) (lf 16443580645) (lf 16443580645)) (node (lf 3244337) (lf 909818389160558630) (lf 3244337) (lf 3244337))) (node (node (lf 1286173) (lf 6715398554930970476572) (lf 1286173) (lf 1286173)) (node (lf 138001260044443) (lf 105012487651336) (lf 138001260044443) (lf 138001260044443)) (node (lf 7449731119) (lf 76973062094860) (lf 7449731119) (lf 7449731119)) (node (lf 3342691) (lf 127550328700976) (lf 3342691) (lf 3342691))) (node (node (lf 56628540203047) (lf 7822257249148155150376) (lf 56628540203047) (lf 56628540203047)) (node (lf 1477237857281671176) (lf 105014769844266) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 16712130775) (lf 8560090972305744085012) (lf 16712130775) (lf 16712130775)) (node (lf 107212853116956) (lf 891816085010546748) (lf 107212853116956) (lf 107212853116956)))) (node (node (node (lf 9740205152083657170950) (lf 116559171977288) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 59927477723173) (lf 9150566939844758159404) (lf 59927477723173) (lf 59927477723173)) (node (lf 120410617757850) (lf 7453151213295266594824) (lf 120410617757850) (lf 120410617757850)) (node (lf 1056881) (lf 7305757420083579682852) (lf 1056881) (lf 1056881))) (node (node (lf 46731190542357) (lf 95665028186136) (lf 46731190542357) (lf 46731190542357)) (node (lf 64324987297813) (lf 119854284357684) (lf 64324987297813) (lf 64324987297813)) (node (lf 16577781959) (lf 74772965261320) (lf 16577781959) (lf 16577781959)) (node (lf 3440955) (lf 846770192460939306) (lf 3440955) (lf 3440955))) (node (node (lf 846763051944411276) (lf 819740898920677404) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8389107757) (lf 105015709630476) (lf 8389107757) (lf 8389107757)) (node (lf 7852679251) (lf 909804095509397516) (lf 7852679251) (lf 7852679251)) (node (lf 3178869) (lf 891813893235064882) (lf 3178869) (lf 3178869))) (node (node (lf 1384489) (lf 8043735271623384268840) (lf 1384489) (lf 1384489)) (node (lf 7315480589) (lf 105015306387506) (lf 7315480589) (lf 7315480589)) (node (lf 136905775554745) (lf 9002857866071852417044) (lf 136905775554745) (lf 136905775554745)) (node (lf 837761900606865448) (lf 1044938474891575356) (lf 837761900606865448) (lf 837761900606865448))))) (node (node (node (node (lf 1597575) (lf 94568939651116) (lf 134148204101700) (lf 1597575)) (node (lf 128104447385737) (lf 783720900679024684) (lf 128104447385737) (lf 128104447385737)) (node (lf 8929188018558074372242) (lf 105015977672764) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846315739) (lf 9002956945263654748180) (lf 16846315739) (lf 16846315739))) (node (node (lf 7453250302387237781643) (lf 1117009268907638868) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11142328842871013425166) (lf 95665028399150) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 942183) (lf 6936723444023752441864) (lf 942183) (lf 942183)) (node (lf 3490073) (lf 90167201988644) (lf 3490073) (lf 3490073))) (node (node (lf 14429642899) (lf 1117009263874179096) (lf 14429642899) (lf 14429642899)) (node (lf 135801968320663) (lf 1117009263874179144) (lf 135801968320663) (lf 135801968320663)) (node (lf 128108541542568) (lf 828743704692031500) (lf 128108541542568) (lf 128108541542568)) (node (lf 3457353) (lf 8560181056392919564330) (lf 3457353) (lf 3457353))) (node (node (lf 270365) (lf 1134992876326748188) (lf 270365) (lf 270365)) (node (lf 175930450772000) (lf 1044940126843371540) (lf 175930450772000) (lf 175930450772000)) (node (lf 66528306044981) (lf 8560027921910960783380) (lf 66528306044981) (lf 66528306044981)) (node (lf 3383707) (lf 103366441599036) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630683653) (lf 1116988376039227438) (lf 1098989367538188362) (lf 4630683653)) (node (lf 129204361732267) (lf 819749697698054188) (lf 129204361732267) (lf 129204361732267)) (node (lf 14295916693) (lf 1098987173548294214) (lf 14295916693) (lf 14295916693)) (node (lf 114852675792889672658288700) (lf 6936741473815424745508) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1171595) (lf 783712100156669976) (lf 1171595) (lf 1171595)) (node (lf 7583703081) (lf 954863182198259764) (lf 7583703081) (lf 7583703081)) (node (lf 8929278100447367282850) (lf 74772965097480) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162407) (lf 828760199111524390) (lf 3162407) (lf 3162407))) (node (node (lf 6107144219) (lf 9297915703657241051164) (lf 6107144219) (lf 6107144219)) (node (lf 67623924949035) (lf 1117012562409291866) (lf 67623924949035) (lf 67623924949035)) (node (lf 8389501035) (lf 747674511205515276) (lf 8389501035) (lf 8389501035)) (node (lf 3490135) (lf 127555697705008) (lf 3490135) (lf 3490135))) (node (node (lf 88255274414894044026257412) (lf 7822203205952626606120) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98531217821732469624815622) (lf 105014501081126) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1135043461982863572) (lf 909808493555744788) (lf 1135043461982863572) (lf 1135043461982863572)) (node (lf 117658683621400) (lf 108864000065606) (lf 117658683621400) (lf 117658683621400)))) (node (node (node (lf 13355786375) (lf 954870335600754742) (lf 13355786375) (lf 13355786375)) (node (lf 24741897609229) (lf 94565516820524) (lf 24741897609229) (lf 24741897609229)) (node (lf 16711868629) (lf 6936606350433440595976) (lf 16711868629) (lf 16711868629)) (node (lf 2056439) (lf 8560090981101837107236) (lf 2056439) (lf 2056439))) (node (node (lf 12013707411) (lf 94561490010136) (lf 12013707411) (lf 12013707411)) (node (lf 1089971177395601554) (lf 7516831796) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1892455) (lf 101164197445640) (lf 1892455) (lf 1892455)) (node (lf 3277107) (lf 91266713419814) (lf 3277107) (lf 3277107))) (node (node (lf 51131384569877) (lf 9150368772665060474908) (lf 51131384569877) (lf 51131384569877)) (node (lf 9224227824150619963546) (lf 105012487815176) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 62129856913457) (lf 101164465553420) (lf 62129856913457) (lf 62129856913457)) (node (lf 3342697) (lf 111056849027120) (lf 3342697) (lf 3342697))) (node (node (lf 100617059377319) (lf 954855485617012776) (lf 100617059377319) (lf 100617059377319)) (node (lf 5302214667) (lf 12348809264) (lf 5302214667) (lf 5302214667)) (node (lf 16577781943) (lf 891813891221798932) (lf 16577781943) (lf 16577781943)) (node (lf 89620667236380) (lf 103361341325372) (lf 89620667236380) (lf 89620667236380)))) (node (node (node (lf 92368171745412) (lf 119859854393416) (lf 92368171745412) (lf 92368171745412)) (node (lf 103915460059301) (lf 9298276000423524368428) (lf 103915460059301) (lf 103915460059301)) (node (lf 6241869909) (lf 666607518889443336) (lf 6241869909) (lf 6241869909)) (node (lf 3219847) (lf 846766897147379748) (lf 3219847) (lf 3219847))) (node (node (lf 83418980840616371454885892) (lf 4832264216) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11363716799950764670996) (lf 1135043453861691444) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1908841) (lf 7453376393276635529224) (lf 1908841) (lf 1908841)) (node (lf 3408193) (lf 801734199408476202) (lf 3408193) (lf 3408193))) (node (node (lf 103364630315148) (lf 837755300114546716) (lf 103364630315148) (lf 103364630315148)) (node (lf 139100906021037) (lf 909832137485139980) (lf 139100906021037) (lf 139100906021037)) (node (lf 7718199347) (lf 7453376395475658784780) (lf 7718199347) (lf 7718199347)) (node (lf 3252619) (lf 1098979476094484530) (lf 3252619) (lf 3252619))) (node (node (lf 26940786663433) (lf 8043744278822639026216) (lf 26940786663433) (lf 26940786663433)) (node (lf 7315628045) (lf 1044940128856637490) (lf 7315628045) (lf 7315628045)) (node (lf 16712114409) (lf 81370035027988) (lf 16712114409) (lf 16712114409)) (node (lf 94568939159596) (lf 945864778902454340) (lf 94568939159596) (lf 94568939159596)))))) (node (node (node (node (node (lf 155655) (lf 878304193461829676) (lf 111056849027140) (lf 155655)) (node (lf 57727112224777) (lf 9298140890235679752232) (lf 57727112224777) (lf 57727112224777)) (node (lf 50033618231379) (lf 108864470450246) (lf 50033618231379) (lf 50033618231379)) (node (lf 2056315) (lf 7748524305053594992660) (lf 2056315) (lf 2056315))) (node (node (lf 2885902347) (lf 116561319460942) (lf 2885902347) (lf 2885902347)) (node (lf 103365704237220) (lf 95665028235310) (lf 103365704237220) (lf 103365704237220)) (node (lf 8389369941) (lf 6567779555349635563528) (lf 8389369941) (lf 8389369941)) (node (lf 3211529) (lf 1044925280483311652) (lf 3211529) (lf 3211529))) (node (node (lf 116558702747794) (lf 138546787024920) (lf 116558702747794) (lf 116558702747794)) (node (lf 1396180759362289686) (lf 963870383332311094) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 66528037642313) (lf 909801898767892488) (lf 66528037642313) (lf 66528037642313)) (node (lf 3547567) (lf 1098979475557613610) (lf 3547567) (lf 3547567))) (node (node (lf 221199) (lf 85769423749148) (lf 221199) (lf 221199)) (node (lf 138551150198940) (lf 1098983321835044876) (lf 138551150198940) (lf 138551150198940)) (node (lf 16577880275) (lf 8560199054298754662412) (lf 16577880275) (lf 16577880275)) (node (lf 3473785) (lf 97863783186482) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1597587) (lf 1135001675037114412) (lf 945864780647383110) (lf 1597587)) (node (lf 1044936279962468488) (lf 94562832252972) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 64327672045651) (lf 108864469516356) (lf 64327672045651) (lf 64327672045651)) (node (lf 9298289549712696230074) (lf 9003056024455457079316) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 11610988683) (lf 1135024766928781398) (lf 11610988683) (lf 11610988683)) (node (lf 131403384938639) (lf 7896161322331974303790) (lf 131403384938639) (lf 131403384938639)) (node (lf 1876163) (lf 747672312182259720) (lf 1876163) (lf 1876163)) (node (lf 3490077) (lf 765703199339659302) (lf 3490077) (lf 3490077))) (node (node (lf 13745439023113) (lf 138546787516440) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653868811560468630) (lf 138546787516488) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7315742795) (lf 738667307924226060) (lf 7315742795) (lf 7315742795)) (node (lf 3457359) (lf 1098971775352274986) (lf 3457359) (lf 3457359))) (node (node (lf 417827) (lf 774711500119310376) (lf 417827) (lf 417827)) (node (lf 680003) (lf 860285396368900132) (lf 680003) (lf 680003)) (node (lf 112434676543674628493180980) (lf 747678906567671828) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 13086818339) (lf 103366441926716) (lf 13086818339) (lf 13086818339)))) (node (node (node (lf 10000375941) (lf 116559171977268) (lf 9003056058540317540434) (lf 10000375941)) (node (lf 6862972516324592599178) (lf 9150422824656682041388) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12617996332616565440534) (lf 1098993770618060882) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 139105000128700) (lf 101166076002340) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 9597722761) (lf 1116978477548142616) (lf 9597722761) (lf 9597722761)) (node (lf 63225878437907) (lf 102262098051124) (lf 63225878437907) (lf 63225878437907)) (node (lf 7047258149) (lf 6936777487219280986120) (lf 7047258149) (lf 7047258149)) (node (lf 3424553) (lf 101166210711590) (lf 3424553) (lf 3424553))) (node (node (lf 14698127515) (lf 774704903049543708) (lf 14698127515) (lf 14698127515)) (node (lf 103916399648923) (lf 12818571332) (lf 103916399648923) (lf 103916399648923)) (node (lf 7584194605) (lf 765688909715030028) (lf 7584194605) (lf 7584194605)) (node (lf 3539291) (lf 103360267518000) (lf 3539291) (lf 3539291))) (node (node (lf 1026915284316102818) (lf 92364211650600) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 57729259987013) (lf 105015709876266) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121147507) (lf 828760197903564820) (lf 8121147507) (lf 8121147507)) (node (lf 136352529055768) (lf 115461069701202) (lf 136352529055768) (lf 136352529055768)))) (node (node (node (lf 13356032135) (lf 107214866546746) (lf 13356032135) (lf 13356032135)) (node (lf 33538393350181) (lf 954857686519414828) (lf 33538393350181) (lf 33538393350181)) (node (lf 51133398278219) (lf 6051198663690790535176) (lf 51133398278219) (lf 51133398278219)) (node (lf 1958079) (lf 891813892295540772) (lf 1958079) (lf 1958079))) (node (node (lf 14161240211) (lf 963864884028997656) (lf 14161240211) (lf 14161240211)) (node (lf 64325524299827) (lf 116555749425204) (lf 64325524299827) (lf 64325524299827)) (node (lf 6912794663) (lf 846751502910849032) (lf 6912794663) (lf 6912794663)) (node (lf 3522869) (lf 9002956955159259398182) (lf 3522869) (lf 3522869))) (node (node (lf 85837127663781805736280076) (lf 85767141883932) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4094124061) (lf 105012488142856) (lf 4094124061) (lf 4094124061)) (node (lf 111225898279995991999184944) (lf 1098979473544347660) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3375473) (lf 127550328897584) (lf 3375473) (lf 3375473))) (node (node (lf 100617059360903) (lf 1134999473396187176) (lf 100617059360903) (lf 100617059360903)) (node (lf 128656485138570) (lf 115461539381296) (lf 128656485138570) (lf 128656485138570)) (node (lf 13872528070710259515496) (lf 101165002752020) (lf 13872528070710259515496) (lf 13872528070710259515496)) (node (lf 107212853608476) (lf 8560199080687033729084) (lf 107212853608476) (lf 107212853608476))))) (node (node (node (node (lf 1138821) (lf 107213927071788) (lf 1044950569250865220) (lf 1138821)) (node (lf 92919941079177) (lf 783720896652492844) (lf 92919941079177) (lf 92919941079177)) (node (lf 102158438002440724053245970) (lf 127556168122472) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8255332411) (lf 7748542319452104507412) (lf 8255332411) (lf 8255332411))) (node (node (lf 11476770955) (lf 136352529055822) (lf 11476770955) (lf 11476770955)) (node (lf 1433647) (lf 819750797209681966) (lf 1433647) (lf 1433647)) (node (lf 778331) (lf 7305649318299359805448) (lf 778331) (lf 778331)) (node (lf 3277077) (lf 8560181053094384680996) (lf 3277077) (lf 3277077))) (node (node (lf 1237015) (lf 5235081240) (lf 1237015) (lf 1237015)) (node (lf 135802102669491) (lf 9298113878533520130106) (lf 135802102669491) (lf 135802102669491)) (node (lf 108807751488355205487820840) (lf 74774039199752) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3260741) (lf 8560136020396645777450) (lf 3260741) (lf 3260741))) (node (node (lf 1269903) (lf 85769423798300) (lf 1269903) (lf 1269903)) (node (lf 1564859) (lf 860285395295158292) (lf 1564859) (lf 1564859)) (node (lf 16309182643) (lf 1098955282677858316) (lf 16309182643) (lf 16309182643)) (node (lf 3219847) (lf 8560181060790966075442) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409359877) (lf 837765199141748782) (lf 1098987168514932806) (lf 1409359877)) (node (lf 32438747488267) (lf 981879282806980652) (lf 32438747488267) (lf 32438747488267)) (node (lf 64327135158293) (lf 127556167467076) (lf 64327135158293) (lf 64327135158293)) (node (lf 70926889558125) (lf 6936723459416915230756) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 11611119757) (lf 136352529055856) (lf 11611119757) (lf 11611119757)) (node (lf 1071961176664227982) (lf 963865985285799982) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1892547) (lf 7305676339897124077576) (lf 1892547) (lf 1892547)) (node (lf 3522847) (lf 101166210220070) (lf 3522847) (lf 3522847))) (node (node (lf 1261025489527685140) (lf 756690504137375772) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 16644513974) (lf 963886876006727764) (lf 16644513974) (lf 16644513974)) (node (lf 16040943819) (lf 7305649320498383061004) (lf 16040943819) (lf 16040943819)) (node (lf 3293523) (lf 1098976173398310960) (lf 3293523) (lf 3293523))) (node (node (lf 1466531) (lf 774711502401011752) (lf 1466531) (lf 1466531)) (node (lf 5704851525) (lf 891817740586237988) (lf 5704851525) (lf 5704851525)) (node (lf 139104664576213) (lf 6936741465019331723284) (lf 139104664576213) (lf 139104664576213)) (node (lf 107213926793240) (lf 115461069619268) (lf 107213926793240) (lf 107213926793240)))) (node (node (node (lf 2617319431) (lf 136347495333923) (lf 1099005860212736104) (lf 2617319431)) (node (lf 8633913991695749628042) (lf 963864884029227052) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16577650899) (lf 127556167499880) (lf 16577650899) (lf 16577650899)) (node (lf 1056891) (lf 1044925280483147812) (lf 1056891) (lf 1056891))) (node (node (lf 9530605704) (lf 92363808899096) (lf 9530605704) (lf 9530605704)) (node (lf 92487031319406406267060242) (lf 116553870278708) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 7852564549) (lf 9002812823478508863496) (lf 7852564549) (lf 7852564549)) (node (lf 3359023) (lf 846767995585265702) (lf 3359023) (lf 3359023))) (node (node (lf 14698111115) (lf 9150359765465805717532) (lf 14698111115) (lf 14698111115)) (node (lf 138001394393243) (lf 860268901815189512) (lf 138001394393243) (lf 138001394393243)) (node (lf 1957999) (lf 909804095509233676) (lf 1957999) (lf 1957999)) (node (lf 3195235) (lf 108856349327408) (lf 3195235) (lf 3195235))) (node (node (lf 1368103) (lf 1116985074618105896) (lf 1368103) (lf 1368103)) (node (lf 1477237857281687620) (lf 945860936517435434) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 7986667575) (lf 7453286327881157722132) (lf 7986667575) (lf 7986667575)) (node (lf 878296495806578716) (lf 127555697737832) (lf 878296495806578716) (lf 878296495806578716)))) (node (node (node (lf 40134926082057) (lf 107214866874426) (lf 40134926082057) (lf 40134926082057)) (node (lf 59927477755949) (lf 9150548925446248644652) (lf 59927477755949) (lf 59927477755949)) (node (lf 138003407855771) (lf 6936642379230459625480) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056893) (lf 101166076493860) (lf 1056893) (lf 1056893))) (node (node (lf 46730922074131) (lf 95661001654296) (lf 46730922074131) (lf 46730922074131)) (node (lf 33538661720085) (lf 117655261069364) (lf 33538661720085) (lf 33538661720085)) (node (lf 15638257831) (lf 891787497708224520) (lf 15638257831) (lf 15638257831)) (node (lf 3522871) (lf 9003056034351061729318) (lf 3522871) (lf 3522871))) (node (node (lf 103914386186389) (lf 85769423585308) (lf 103914386186389) (lf 103914386186389)) (node (lf 4094074909) (lf 860280996711710732) (lf 4094074909) (lf 4094074909)) (node (lf 13577380161132188991536) (lf 8560136003903971360780) (lf 13577380161132188991536) (lf 13577380161132188991536)) (node (lf 3482023) (lf 1099005860212703280) (lf 3482023) (lf 3482023))) (node (node (lf 8486285992611741450374) (lf 1116985074618318888) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5033730061) (lf 134153237332016) (lf 5033730061) (lf 5033730061)) (node (lf 1693423836756607080) (lf 846758099980615700) (lf 1693423836756607080) (lf 1693423836756607080)) (node (lf 774711505823563816) (lf 1044938474623041596) (lf 774711505823563816) (lf 774711505823563816))))) (node (node (node (node (lf 1138823) (lf 981879287706239020) (lf 134148203970628) (lf 1138823)) (node (lf 128104447402121) (lf 783720898397323308) (lf 128104447402121) (lf 128104447402121)) (node (lf 120410953375891) (lf 105015977476156) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980599019) (lf 9002920916466635718676) (lf 16980599019) (lf 16980599019))) (node (node (lf 11476885643) (lf 116555749425187) (lf 11476885643) (lf 11476885643)) (node (lf 25841409253391) (lf 9297996778346138517550) (lf 25841409253391) (lf 25841409253391)) (node (lf 876645) (lf 9002749773083725561864) (lf 876645) (lf 876645)) (node (lf 3408153) (lf 8560199067492894195748) (lf 3408153) (lf 3408153))) (node (node (lf 5838675991) (lf 116553870327832) (lf 5838675991) (lf 5838675991)) (node (lf 100617327796375) (lf 7516831816) (lf 100617327796375) (lf 100617327796375)) (node (lf 136904835899561) (lf 1098953083654602760) (lf 136904835899561) (lf 136904835899561)) (node (lf 3293511) (lf 1044928579018194986) (lf 3293511) (lf 3293511))) (node (node (lf 1564815) (lf 963856089681149980) (lf 1564815) (lf 1564815)) (node (lf 175930450870320) (lf 909832138022010900) (lf 175930450870320) (lf 175930450870320)) (node (lf 68727329415221) (lf 6936714443421567451156) (lf 68727329415221) (lf 68727329415221)) (node (lf 3506557) (lf 1098976173398655026) (lf 3506557) (lf 3506557)))) (node (node (node (lf 2483134469) (lf 981880387217866798) (lf 945866978596896842) (lf 2483134469)) (node (lf 90068884532266470469812234) (lf 819749695013699628) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327135043605) (lf 945864786217418822) (lf 64327135043605) (lf 64327135043605)) (node (lf 68726792364093) (lf 747687705345048612) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5301723147) (lf 1135043458626453624) (lf 5301723147) (lf 5301723147)) (node (lf 7583703087) (lf 9298276001523035996206) (lf 7583703087) (lf 7583703087)) (node (lf 1925283) (lf 846751500763267080) (lf 1925283) (lf 1925283)) (node (lf 3260709) (lf 1044926379994775590) (lf 3260709) (lf 3260709))) (node (node (lf 1269787) (lf 8043537106642709839900) (lf 1269787) (lf 1269787)) (node (lf 33539064487979) (lf 981902374027870294) (lf 33539064487979) (lf 33539064487979)) (node (lf 15772246187) (lf 747674507178983436) (lf 15772246187) (lf 15772246187)) (node (lf 3408215) (lf 111063023042608) (lf 3408215) (lf 3408215))) (node (node (lf 88255274414894044227608610) (lf 6715398561528040243240) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 47834058006599) (lf 1044940127917113380) (lf 47834058006599) (lf 47834058006599)) (node (lf 139104664461525) (lf 846758097833033748) (lf 139104664461525) (lf 139104664461525)) (node (lf 13086818328) (lf 134152767569988) (lf 13086818328) (lf 13086818328)))) (node (node (node (lf 9597689991) (lf 138549404860468) (lf 9597689991) (lf 9597689991)) (node (lf 26941055131661) (lf 1135001672419442732) (lf 26941055131661) (lf 26941055131661)) (node (lf 16577650839) (lf 6051162634893771505672) (lf 16577650839) (lf 16577650839)) (node (lf 1007727) (lf 6936777502612443775012) (lf 1007727) (lf 1007727))) (node (node (lf 5570453523) (lf 1116985074618007576) (lf 5570453523) (lf 5570453523)) (node (lf 133603213598867) (lf 138546787188788) (lf 133603213598867) (lf 133603213598867)) (node (lf 15638241445) (lf 909828288926007304) (lf 15638241445) (lf 15638241445)) (node (lf 3326257) (lf 945847186716393510) (lf 3326257) (lf 3326257))) (node (node (lf 33537319477269) (lf 783712101901647900) (lf 33537319477269) (lf 33537319477269)) (node (lf 7010609527555859234970) (lf 860285394489851912) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16040943791) (lf 828760197366693900) (lf 16040943791) (lf 16040943791)) (node (lf 3178857) (lf 7248314416) (lf 3178857) (lf 3178857))) (node (node (lf 88858040197222780681601030) (lf 9150422822457658785832) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663051) (lf 1098983323848310826) (lf 1663051) (lf 1663051)) (node (lf 16712130743) (lf 9002812830075578630164) (lf 16712130743) (lf 16712130743)) (node (lf 819744752848519196) (lf 909830483788464188) (lf 819744752848519196) (lf 819744752848519196)))) (node (node (node (lf 9740205152083657170948) (lf 116561319460936) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 59926403915789) (lf 9298140892434703007788) (lf 59926403915789) (lf 59926403915789)) (node (lf 137453652033690) (lf 7748299118475156291592) (lf 137453652033690) (lf 137453652033690)) (node (lf 3162371) (lf 7453331372673524531236) (lf 3162371) (lf 3162371))) (node (node (lf 46732801155093) (lf 1116988373152940056) (lf 46732801155093) (lf 46732801155093)) (node (lf 11363464594523139899412) (lf 1117012562409111604) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 16577781927) (lf 1044909887320522760) (lf 16577781927) (lf 16577781927)) (node (lf 3277117) (lf 93465736511530) (lf 3277117) (lf 3277117))) (node (node (lf 86321998758028) (lf 819740901605031964) (lf 86321998758028) (lf 86321998758028)) (node (lf 8389107741) (lf 860290892316508172) (lf 8389107741) (lf 8389107741)) (node (lf 7852679219) (lf 76971988516876) (lf 7852679219) (lf 7852679219)) (node (lf 3277173) (lf 101167015886898) (lf 3277173) (lf 3277173))) (node (node (lf 26940786663461) (lf 954855487496159272) (lf 26940786663461) (lf 26940786663461)) (node (lf 7315628101) (lf 891817741525762098) (lf 7315628101) (lf 7315628101)) (node (lf 16712130793) (lf 891794094777991188) (lf 16712130793) (lf 16712130793)) (node (lf 107213658914856) (lf 9003056046445689634876) (lf 107213658914856) (lf 107213658914856))))) (node (node (node (node (lf 1204363) (lf 94565516730412) (lf 909835982554611782) (lf 1204363)) (node (lf 128105521160329) (lf 9150368781461153497132) (lf 128105521160329) (lf 128105521160329)) (node (lf 8929206032956583854226) (lf 1044940129527726140) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846315707) (lf 1044916484390486036) (lf 16846315707) (lf 16846315707))) (node (node (lf 1155085) (lf 1135023667417153620) (lf 1155085) (lf 1155085)) (node (lf 11142328842320922066958) (lf 1116988373153153070) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 106994141370981130044981282) (lf 747672309497905160) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522841) (lf 1098968476817260580) (lf 3522841) (lf 3522841))) (node (node (lf 12282159239) (lf 1135023662652096536) (lf 12282159239) (lf 12282159239)) (node (lf 7010591510958326464662) (lf 1135023662652096584) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1117020816129425576) (lf 6936642381429482881036) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3539273) (lf 891806191956049962) (lf 3539273) (lf 3539273))) (node (node (lf 270361) (lf 6420241649148895789096) (lf 270361) (lf 270361)) (node (lf 1597507) (lf 105013293449236) (lf 1597507) (lf 1597507)) (node (lf 66528305913909) (lf 738671709997269012) (lf 66528305913909) (lf 66528305913909)) (node (lf 3408255) (lf 891816092660973628) (lf 3408255) (lf 3408255)))) (node (node (node (lf 4630814725) (lf 1135002774548742190) (lf 1044946171472969802) (lf 4630814725)) (node (lf 102815948431499) (lf 9297978762848117375020) (lf 102815948431499) (lf 102815948431499)) (node (lf 134704470319253) (lf 111063493083210) (lf 134704470319253) (lf 134704470319253)) (node (lf 114852675792889672121417788) (lf 765702101170208804) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1171591) (lf 85766739034136) (lf 1171591) (lf 1171591)) (node (lf 11216124826914795126824) (lf 963870381587218484) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1876069) (lf 1044909887320358920) (lf 1876069) (lf 1876069)) (node (lf 3211559) (lf 6936777503711955402790) (lf 3211559) (lf 3211559))) (node (node (lf 6107389979) (lf 6420241642551826022428) (lf 6107389979) (lf 6107389979)) (node (lf 11585104750433446281258) (lf 1135026961187209306) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 68726792478765) (lf 9002758782482003574796) (lf 68726792478765) (lf 68726792478765)) (node (lf 3539287) (lf 12348915760) (lf 3539287) (lf 3539287))) (node (node (lf 95119098552453) (lf 783718701655769128) (lf 95119098552453) (lf 95119098552453)) (node (lf 126458200121538) (lf 105014501277734) (lf 126458200121538) (lf 126458200121538)) (node (lf 1117027414004498644) (lf 81370034864148) (lf 1117027414004498644) (lf 1117027414004498644)) (node (lf 117660831105048) (lf 1098987173078532166) (lf 117660831105048) (lf 117660831105048)))) (node (node (node (lf 11208351879) (lf 981884785264377910) (lf 11208351879) (lf 11208351879)) (node (lf 59926403964965) (lf 1116987273641574444) (lf 59926403964965) (lf 59926403964965)) (node (lf 2040023) (lf 630578719186059272) (lf 2040023) (lf 2040023)) (node (lf 2056431) (lf 801730900873592868) (lf 2056431) (lf 2056431))) (node (node (lf 14161191059) (lf 819749693805658136) (lf 14161191059) (lf 14161191059)) (node (lf 1089973376418857106) (lf 136347495546932) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 7047274567) (lf 1098979473275912200) (lf 7047274567) (lf 7047274567)) (node (lf 3326259) (lf 1098969576328691750) (lf 3326259) (lf 3326259))) (node (node (lf 51131384569869) (lf 9297942725255005323292) (lf 51131384569869) (lf 51131384569869)) (node (lf 9224227823600260169882) (lf 891817738707189768) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 62129722695729) (lf 891813890684928012) (lf 62129722695729) (lf 62129722695729)) (node (lf 3178861) (lf 1044946171204288560) (lf 3178861) (lf 3178861))) (node (node (lf 96218610196615) (lf 963862685005971496) (lf 96218610196615) (lf 96218610196615)) (node (lf 7181393995) (lf 105015977410608) (lf 7181393995) (lf 7181393995)) (node (lf 16577650871) (lf 909828289731313684) (lf 16577650871) (lf 16577650871)) (node (lf 107212853280796) (lf 1098981670956597308) (lf 107212853280796) (lf 107212853280796)))) (node (node (node (lf 1138699) (lf 10939662408) (lf 1138699) (lf 1138699)) (node (lf 95119232770189) (lf 819750793317351470) (lf 95119232770189) (lf 95119232770189)) (node (lf 51133398294557) (lf 9002677715489687502856) (lf 51133398294557) (lf 51133398294557)) (node (lf 3285391) (lf 9002857874867945439268) (lf 3285391) (lf 3285391))) (node (node (lf 117108525670547) (lf 5234917400) (lf 117108525670547) (lf 117108525670547)) (node (lf 1499191) (lf 954863182198407222) (lf 1499191) (lf 1499191)) (node (lf 62129454243913) (lf 891787500258377736) (lf 62129454243913) (lf 62129454243913)) (node (lf 3440961) (lf 846777896424407082) (lf 3440961) (lf 3440961))) (node (node (lf 270363) (lf 9297996768450533867548) (lf 270363) (lf 270363)) (node (lf 139100906021021) (lf 945860934504169484) (lf 139100906021021) (lf 139100906021021)) (node (lf 16577896691) (lf 8560181039900245147660) (lf 16577896691) (lf 16577896691)) (node (lf 3375481) (lf 846774592655032370) (lf 3375481) (lf 3375481))) (node (node (lf 57727649128487) (lf 963862686750916648) (lf 57727649128487) (lf 57727649128487)) (node (lf 12322920488879339946054) (lf 105015306715186) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 136905641238713) (lf 1044916484390289428) (lf 136905641238713) (lf 136905641238713)) (node (lf 107213926858796) (lf 108857825738820) (lf 107213926858796) (lf 107213926858796)))))))
set_option maxRecDepth 524288 in
private def p29251 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x439e1d590e6a19f0e8c867508f89ae423a155c3930555072e0d481ca838b06a40e241c78352071a123c1ad048d092e0d6824a849306b412443e587560f921f1c3ab07c541de0d7907686430e44190432587220c92193c391064d106e1d6841a86bf0e3c1af4359871e0d621abc38f06ad07c60d581f083db06ac0f641f3835607ca126c1ad04990b660d782d885bb06bc16e4421875a10820f5c1ab03d50c7e1c8831e86470e4419142e1835e0b8216dc1af05b50b7e0d782de849f06b412743c587520f121e1c3a907850efe1d483be87830ea41e043e787560f9a1f4c3ab07d1107e1d6841ea0d30eac834515f8752457a896c1ad225945ae26c9100a1af06bc86b50b3872242ca84fc1ab213d1a663c286988d571aac0c55169895a16ea363c7850d8d459e1168ac88e7b1d2c39e46eb8f0a1baa02fc05f033145960a28174a2c707ac0f6800d0942072a8b0c5a51b5b0ecc38887789b4f369c6d644f789ee13bc30242a78cd20a9c0cc515f80ce13e41e2515d818a030c01443b387420eca76bcdbf1e8e05646a84da98c32192220ec3ad0839369e6d38da9086e3b5a6d3c42f0856369a8adc1a9008a44fc8acc4a10391455e0ce8367027605928aac43722a710bc806500f886e10bc8075151829e453e05e81988d531c1c354514d827e184c2038468a297186c1ac47838f0a1e0a8a4c0af02f9451e277851aa08b388c80b842d2089451632e86449dcf0e8401e80fb0d260eca20ec58f083936b66d68ee7085a3b7a20ec0e90839450e1d5853709790d6e1c7835aa28344f489fc05b03e144f627b84f30cd10b2e0d382caa27709bc13c8d26a2730eb406f841ca26f186c1ad5135875a10723adc75b0d131d243445133875213b41e146dd835613bc0f646cf8dba1b3a1aec38f06b944c61c7861b06b944be0a2817aa25b14dc04d824ca25719ac2cd863c855f0e4c15741cd835213640e65129a252351c6a282591ae1351e82982551a8d44a66a08d4b04c63552837c26d20dd449e2628512a24b0aac6c2c5590aae12f26bbc1a5010208da6bacd751b0a35dc1f68d8a9b0b35d46c283eb1af5448e1e684c5076544860d4820d064607ca6c2c3f11aeb36246c283f71ae9447e0258102a23b329c66081ff1a253ace75982011ea9446e1c785810b0a0d7a88cc3f307de405288bc1a5011208da88ac1a90506443a388c7490e21444e26c85ba8d231d24348511180920712887c0490399443630083328d271c4c37c86929a233424688842b19e9189e25184a50c4d41e627c9078a21703e40b247698f221e4c3b451098cde0e62883c0050d61441687586688bf317e43345103811208d236cc78d0db144060d4804b039543fe87f84d1099a407287fce8909923a2a87ec0e9084143ee26b81c8a1f30ea403083c4a1ef01240e450f581220f92879c14702860f92878d081005205040cc50ef8df643b63ce86ce8d471e4c35150eb8c2e185425e50e98a5e156a0e4c1a9039107be0d581eea1cf02441f35079835641e2872c53307ce0f8c010861d0979438e30c864aa1c304f423550df81220fa286ec61d082611da86dc0470d9200a286cc613027e0d0286bc58f01d20b7286ac57f097a174c2df50d385da10dc06980fca1a3131c0dd50cf89ce01541de50cd83f2432e0dc868780e21acc3c78686a193068435887090eae06ec1d9859f0a25431e09790c58e6a1e7434a50c3840e06e2860c20504a606e285fc4a709420f0a85ec49f0ebe1e343a650bb8c6210d42d350b980b2015c85bc34b03311d863be8760a16b18cc2d350b38bbe048c19150b1885e035407e50af81fa1a3e35b87650d1d17c62f88668a15b045c2e581330bda42ae34e874b0f1142a62208106a14f04542e683090bda1ba43ce877ea14b186423b410d89ae071a083c10d0022041a62bcc5704d609a46324c5798ae09c464a50a38a3242862fb8668a1370eac84d509f89de0854188806303e142763648102a13714dc04d83e6a1333e9c1068ed0a12f12f42ad85810cd11b2606d80d903311af636486bc855b0e4c156506d835e41b284ad08103311d667a983f11ea11b1626b84d920351a0e34186c48e2f1d2438b471587e2404a36ec79d0ecd19e633c87148d931e343ab40058f1a1b22001c005000614a411a46db87e23d4a1ddc4df077519f633e87588cff19fc36e46bf8d7e1e3c36d50938f1e1afa848c4d72031423e26a8e8a85530e4c154508d8d7e1e3c365508b8ce217a2844c78d0d79421e0d481cca10b037c21e810aa10702ac0bb5081823a0484014507f823e046c014507d8c3241ee0a38476a0f3019c0f8507781ba0b722e1c07900f600a22dec5c3094a16f283ad0731a8209dc77b507384d609a41298d46a0e3349c72882651c7141be13882571e2141b606e858505b941ae0c6817aa0d3050c0a383e8a0cf419c7e283fb1f59419e1fa83ef1f6941961fd8fd6a0c7063c0bd4d6d9ada35c41fc8ff09adb0fec1fb8d6ca0c30c2c19741b9834206e282fc1ab095a0b4c0f9505d9c920bac7955057a0b2415a82dc0dd005212e416f5059a0b20b9c1788e54a0b339c41718f7ca0af398c7b882eb1f51415602f806303313466106828c98ab011c0854035806a315401680311a31315601a8c67006e315201ac02f006a00ec62b505384f209bc1318d40a0a3098c13782751c71) (q (ReplayFast.packedGroup 6 0x459e060856f019e0a2c146823904322b241b38f3085372be433a8adf15aa15bc8b3829b0739459e05d8af90cea15442b78a330a8e47a42b58afd0ee21d9c39490ed22cd050e0a081430b850a6e05d85510e061c0414d87290eda033420184010ad615b41e583f11979475e33a839c853702ec37d90ed23ae0a6a8fbc0c10ade2154428809f23a647d656491a90472197c154835d03be05248d751f3815643c28e3c22b0276471a8f8c141028600a28e3c36b238d140e2c1913889ff13fc281800aa3df0c5c16e47238e861c8a8f6d07f20d947ae0a080ff02f146e632e864aa2cf155414d91b922cd47a61ba8f4aa3cf037c21e8108a3cb35446a683eb1a9d478e0bd90f31ea1440e33a856f0a8618341b491c30902440a8f0c61b0c95477e1ec91dd8aaa10022c4c5890cd10a6e2aa829aa3b7012c84351cd828a47327a8d1db07f20fcc7a851db9ea60fbc7ae51d98a6a093a881d10302f5475e115828aa3ab1a8c37e9108a3a704ec1b38166a3a30ddc337839aa39f192c30c8af6a39b08e48d391cb8cbe0d728e4c13b238f18341a151c58cde470e1cd863f23831ddc37e465387ae0f6457b8619232915be3298af906c215bc33a82bb056e28cc544838106f602bc1c980c115fa2b2406785430c1a2414035819f22121bfc37e86990eee18fc2408af7028e06640bb810f2381464e39c844a8adf194c57c83610cea464c1c08a330a8e15ba8c9caf90cea0d8457e85430adf15bc8c9856a8adf15bc57c51c181da04aa8dcc61b2371194e57c86531466151c4b8836115be154415d91bf8cea46928dec2a9055e155c12651b988020f5c1ec91a115ed465e0dd8af18d761c4a574c61307b211aa329c36112e2194c56a8af90cea067456f8551232e12242418ae915ee116c30c8af1120a0edc08b83990dfe1c0c39c8729088e0ffc20283d708e5465e1b089710ca62b5457c867506fa2b2409d819d232e0adc54491b923771a8c37e8398a3732414060819d06c205940b380f5013e2ba4067845b00d62bc408b91b7873245c409951b5a0fe0c928cbcadf0aa219d4564813b033a0d848c791a50e061ca4353816502ce0fd41ff83b715e2241407a9196a36702ec20151b18c4a11ea8d7c0ad014e00a28d6c3b70b9e046422542d78c3e052416b835ea357154c15b91a4a35303048d3c2390559194e57c838d15fa25c41c385430cda194c1b08adf0aa21e5c57b862502a2469415b8a89018208e4154835f03ba435c23b51a5a31e468e8bb856a8f2f150c336848d027a182c1ec863f0f2e11aa8d0c15108f11aae35186aa8f3318fc354c6a90f31467e09f86130685467602d81eea33713bc0f75199822e04ca8cbc45b15d146560a38478a3271dcc382918723191e5e37c8796a32305443128478a3131a7c3a3465395f2273c1b082bd231115be2a88ade8ad315bc3298568a31f06748c6c6750735462e06082aca31319d456a916f0ee61c141cd9187833e24128c2c0450395460e2db8644a3031c141cc517f89aa147a8bec76d0ad945ee2a883b7080545e61fa8166a2ef1c143b95175808a44828b9c6a30d2d45c634e870287a70edc1e94469880e11a28b7caf915be142c8b0c5510ad9455615e8af8a29b155414e51418506444289dc2011c9d449638886aca247012c890c4d70395446679f8f3307f63522881c14715ed016602b80590331002e00586aca1cb062c3aa50e1899e4582869c0450389434606182a8a19b03a42c782dea1931ddc32050c18d3204ca85dc4cf21910a9e1c982a6a0b744840f74d47872644923d2c1ab22811e8e01890cc8f4309b46a3479f899242ea3cec1af20b51e4e21a91548f23123c8a6478f87ea44623c6c03322451e1613a913a8efb14b4881476f891e43821ddc3a307751d2e0d090d08e930eac8724745807a434a383c4c721810b260d382c8836b06840da4233834a08ca11bc1a5046d08d60d28234877b0e8c1de41d9834607620edc1a303b5075e0d181d6837706840dd41b7834206da0dec1a103790b3e0d382ce859b069c166440f874e103a235c48f08d5100624984008d031c1c34047058e0e1c12377c7070ddd1b9e38386e68d3f1c1c34f418b8e96062a353c74b0d4d1ca63a587288df31d2c3a2469d8e961a7236bc6f90dad1aee37c86ba8d171be434546df8df21b7a005c74900151cbe3a4872e8edb1dbc3b647278ede1c9a38ec76f0e391cce3c287328dcb1e1437247398f0a1ce238dc7850e351dde3c987908e871e4c3a147318f261cc2379c7930de51b8e3c986e28d9b1e4c36647518f3a1d423a0c79d0e811cd63ce87348e431e7439046f18f3a1bc2374c79d0dd11d963b287768def1d9437b46d58efa1b52369c78f0da51d363c6874c8cef1e3433b472d8f1a1cb232dc7a50cb51e6e3cf865a8eab1e8c32d47538f42196a3a8c79b0cb5127e3a8849e8e9f1d3c24f474d8e9a127a357c755093d1ab63a9849e83171ab40c546818d5e062a005c681001519ee33d800a8cef19dc0054469891e11a2224c4910891111e24884468897124422543ff89260ffa201c493080510461d38410a2b7083c8ad514b871e452a8b6c65f0c9544fe0d5913ea28706b48a15137871e44da887c1a9221d44460d49110a22f14b488b50f3875643ca87ac3ab21e943f62c790fca1bf0eac86f50bf80ba42fa086c1a90219) (ReplayFast.packedGroup 6 0xe3c3338391072609441d184ab0a7207cc00b824687470e3c1c9825104d6097c1248bc280e701cc103927e80e7499c03983a3184e30e661d926707ee30e21d1c3a324ff2eb493ecbb924f70fdc5da5259806649e21d1c3cb00a200c41d18c310d0e0e3c3a581b905d20b8c1288b95182e0e0c13b817316f1140e01883cb00a22f921d1c031079601441d185030f1a2f96389868b00e1140e01883cb00a20e3c2118be50a060fec93c874b03720ba4171825104be2e2c5e4925916dd49e61e580510d0d140e21184df0796014493c8679077a11146258433084a2e7c2818c44a4f3137c1e583910eae144c2f0832f18212f9626f83a3034e0e3c1c8839317ca49dc61f83ef170a49740478251049e06e429284ab09661ac40f986790e9a00641de857d088a44d46225277871e0e4c928c5370136093a5f2c3fb07da2f94047809b16f92f961c78393049e091c29b82510eab06e43598be50cfa0eee2af851080e70e3c1c98c33187a2d2c5dd8c53074200fc1e6807317ae0fec1f68b8718820244928407389be01440d3852904be06e435886b90d6619e43a686890cfa0eec1de857d0af615e403985110a26154490e86710e7a1d5293ac4df07461d34296852907ce30fa939c69101f949c62f0832f17e149be33b86b1037549b625682e0a4d7091c5e2526984922f12933c3910726499627c806703e5498e255801703e549861c7839124bf03a42c782e0a4bb0e3c1c99242a4b7095419b8a48a4b305cc1c15257a22a136432252558b0a0b6a5e0c36715952efe3228384977b2f045de83f7177d494e00f8108a4a314dc127524f87224936301832ea49713542df52498722491e300832ea48b258c1b48972a487023c1235241878e137c893523f95060adc569523d837a16943b286b6a4770e3c1c882db05b2129400881caa4730cb41c886650656181291bc045246b13640e5523387220e4c02d81eaa46318343a84af195e206e2917c4ad07861062916c1ad03560aaa20cc41908b116262c68588959300a48ae8ac88b5f16bc2db8d84a4570ab4157823d03c212f28eec0bb23b948a62e581170895489e0a8862508ed489605e80bf005104e6050813902cd488e09d860d068148862ee8326a43f173c08c8308a43b045c2e58448a43739f467582031e9548660cd8799891a1e627add1e901651bce379879a9eab3d6c1e48f54a42f3db468982031d411e661b58798a42b485490b8e6d04063cf290bc209040e391a90accb519b6081464452138bda19642b2521181ce00a286dc08f035a436a907c08f0165483651e8e4f822a17341844d539aa609dc1388e4e9aa7354c1358d32a417482c6a4826b1a51482e13b82711c8d48266b282691cdd481e7508f6d04d23632902c5071419480e0918458a403172c2f451ff9aea1e3c80383fb2075039e07380e3033147f62a3854314f947ee0cc91f9821e04ca8fbc00f002e01f28fac00d002e02ca8f7c19f23db0dc488451e9871e05140cc51e3828a0d7282fd05f23dd473e7248d4b04ba3bd257ec11915f947368979056a34b051489b45238b0a16fa23fc13d08fe442a290c5210942148a8b9d17302960b628b9d0d722e60b6a8c9c5350499461e079819b02c945ce2c68476863f046c18f516f8552090c83f516785a245728aac14101fe05da86cc2c321b144be06e82d8a2071bbc32d4f5f8842110a6a7c3ad075611d257ec5cf060d2be600c810295ef168407c8e2295bf45cc0b04ad5a3261c923ccc13b0c1a1e640b34ac984760ab2544c67d0e9d28ce0ee82ab0552198c0c98324939f198432549718136092a482c6c90211215602180590051214e34c86ff073921460a3817a909f037408446a9894612cc2df44ff847e13fa329c39b0c7f059c308c6a70e05183e57883b28adf079c27fc2d100510a6e02d802881e32be42b7885510a20a6c8aa82bb056e273c5198a8909fe25c40ce80f089ff03041c980af019e353c11d85c302821b240ba40f195f20a6c15b8a8901820aec5199155139e2b7c56a856f10aa21444b880f123ea25c457c82b71512030415d8a330cea0d9c27f860f15fa15bc8e78ff08c1f0d9c306848d0c7e1aa48fb44ff95f215bc2af854315fa473c325864d1fde197c26a82af03c21462078c2b7151203041c982bb146619d42a8856f10aa2144429884f019e241403586531a9e08ac11c823b1592170c09d836715ee03441cc8189016e02e437f86fb0e021a64378876d02560d0c2b280f10c1e184427f4d4f8552083c1424af789262154428813b06ce0e6438187290316100408783d903322bdc0a7814b0b85194e15b8a89057628cc2b7855f05160a3411c8219043a2b241b38fa48537461c57c867515be15442b7885510a20a6c54483930182194c519854723d215ac57e87730e0a46341b9836512e22b240a2912f0c3606641ad8179014a02ac8f686488ca70a6c54480c115be2be42b78f5f12e202bc8e68ac922062bf48f1817b0ca643cc6a74f5f85362a2457c867515be2b542b79167139e142c8b787730e0a46348e8836715fa2b248d482390ab244c42908151029a2bdc1f283d91ebd459e14d8a8915f219d456f85510ade459c8fc856b234a1dc41b383770d4e2b2457e91f70472120c898815115ed47e62b7854315fa473c8fb86a30dfa46341b391e11591473e2b78483239d))) (q (q (ReplayFast.packedGroup 6 0x19dc042846a97330bd49454b7f885e15d485a4b7b85824a2a5b1c38f072244ba118c1d504621d323b7c1bb03ee2f6a3a5c38f072630d2383c2210a3d0f7e1c78391225e42ec930838f07220f7c5cc8b6b0e9610ac383474b874201cc27081fb072203345a783cd0f1a1c2c33e91270bc20cbc5c84707a4aa2e821efd0bb007e0e8403984e103f649840d187070e961ac435c86b70d221c443b29117086e1e341d983c716f60f7c0668b6287bf1cb406a8575216203ec3a6840f0822169c0cd811707be182c241876f231204ca5bdc72d16fe2d345bd80d50aea017420784450781445e1c78391222e49545c35117807e01cc0fd874b0d721c4488b9163071e0e441c9808f049e12cc16d5163874249845e7842d0f1a03345a95117807e01cc0fd874b00e613841c78391222e0b6a8acc0cd16d1445e2b88585222d1c1e85d803f00e613841c7839107260bd416c82db003e15c42598585049e2f5c88b870717dd445e1d0807303461ac43a6852918a542ee160838f072242ec897928b05ea2e5285dd26118560e9c03984e103f6068c1c7839107260b6489782db003e2e542b884b30076093c3a58bcb0d621d342948c3098732f2c61bc29117c52ef613b81b896bf09ac12f8bc28dbb01c43ad85108d172dbc93b8b7c83db137c2884073977a07b4039452d8bfa146221fc03317ca0eca0f6c39107261b7410a8c0507220e4c36e8215011330341fb8c1080e72ef49338391072601cc61b8c39217607b4128868b03ea08346028b59180e4a341d08b5f09be01445f881a722c619e41de84450112149425584b30e9a07cc2bb857d0032305460582c7887644d2044d267180e2d640288679077a11140d38c0500660e841c8839322b23054044807f002e19dc0f980d7095a302c21f80d31721022600281a7071e0e4c127852d07ce2f1c3a68c090112445c1638676a2b3499c6038b5900a219e41de81a7180a00cc1d0857722b22e443a6852d088a069c5ac9267180e0144602803307420e441c9807f002e007c0f984ad0cee035c605843d2269458e3ab9258a2b315dc0d383a101a610dc1d987090e9a19dc03f852d871e0e4c1278bc70a5a0f9c604468b83560e441c9916283db42ec61c81ed041a30140f6820d03ea30dc9338b5f0d1645640198c0700a201c20f6c391072607ac00681eca2b330dc5ac41ed87220e4c8ac81ec96bf0f1c1e68b5e8d171a2c3ae926724d2498c9205269a4ce0e441c984a103da498e0fa820d24b3304460384df250949061c8839303d600340e450bba176303a91cc38f07220e4c1249263048d30e661c8c2f0996313a85dc1ab07220e4c1069162987313042628c30986f083c919407380e630dc26384c5175930de61784d3176d01ce0398bbc97ef1c9c39d4baf822e48045d3d0ab025d2d861c8832a8eab12cc2dd453b8b0610fe06f843f2269140e0068019021113761c8923880e701cc26e928d0a0614ec5db82eb17f914ee93e928d24ce0e441c982eb007e2fdc5ff83c724b207ac0fa928f037209ac5ec4503975a0bac5fa44dda4ce13746138c2f175a30c426f8b6116ba0f2c103803124d606ea26ec07324ce137461c83a30a762ee428187548b2b1acc33e92408a0700fc1e382070a060ecc2188c4a8a770e8c93d8577071e0e441c9853b03ea081c0f581ed24664a0c00b84ab0a52093c5a944dd80e60e8c1d09267174e2ebc5fb8c3b034200fc9308595186e07d42ba842b03761ac435c86b70e221d943c685a709ba14f43a64ba7878e2e9c930859503ea42ec5dc8c45007e10ac307c60f037542ee2ca81f524c20f1c26f83a1071e0e441c9853b176615d421590bb03e612ac25682e1003e03741278b89174600f40d28529224a0eca85dc3a1071e0e441c980170032016c1708b5109661e3412787091746069493a4595871e0e441c981eb03da0064936453b807e06841e384df074206ec85d86b90d661c4433e83b3248214442ca853b0e9901ce0399281251249a2935c6b30cfa14442af8be2974f499c1c8839317ea2fdc5d38bff007e49640f581f5251e1d2a934d267071e0e441c9928725164a345d38bff007e49ac255925903d607d494781b904a2097c934528f83ea137c359867d0a22157c5ec5259a4d612ac01f838f0726005c02d824f16ae2f14103925904be06e2935c03f071e0e441c981ed03e607d400b805b16ae49640dc825104be49aa946c38f07220e4c16d82d9095a00640f95287871e0e44943528b871e0e449455289871e0e44944928b986649545fa5289a4ce0e3c1c883c7250f2fdc92a8c3ca5030e3c1c88c5124aa2ff2039c073074630ba61ac08f049d0e8e62783f7189101ce039927f07462d745b0d233042630121d1c3a30eab2d9c919821318210e8e1f6875524ee0e8c2948b532466084c5e343a3a50615c42be83a28eab00fc26e926716c230d49409233078e07d43aa43a3874607d4919928687470e8c943c3f716c90e8e01f84dd24ce0e441c9805b03e6128425583a303721ad435987610cfa4a1c2af83f717d14a1e288850f0a9a0f1c2f08629187a30dc21d85b8a50b301c5ed83c707754a0e1f6803f074213740d3838f0d5e1aec94181f50372094412f9281225a2f1c1098b52a5070e441c981eb03da48cc00b84ab07ce2d8226ed26707220e4c26e84df03e6016c5af52818cc2) (ReplayFast.packedGroup 6 0x30cc0ecc3870b660cba0eac03b010a2fd406982e916f22d245e5825f037a1ae434880fd01f6066c35b87650d621b641b085770b4e1e7c3a5415797ea2e54174803b182e055c56581d3899a30c20abcc1717ea2e5406982e90076108c35c869101fa057461640d1a4fe0214039815703a62fd45bc8b95169200ec17480d3179607540ec8c3701a107661d3807281a3034435881bb0932125416586bf03b1034684486d901a1075693f81d516f22d245e5808517ea0ba401d8b4700e6068c1c7839107260c0c6028231169a30cc300882d15020cb4078833d058a07d43398c310bd21334294877f03761d4435884e30e992d3621a8c2c846301cc5bc8b49187107565bc81d5010a2fd41748393150907565a48bcb186e01ca0e9c15724fe02141188b6b169a02145b981d316de034c17484d3007e0e84039838f07220e4c55e8ac5150a0b140e881bb0d621aec0ea41d381a60ba45a68073071e0e441c98abd158a074c5424b4d88662e02118c231169a2e6c2188ba124922e425a6c391086610dc62692471819194e0ce8652846308c45a48bd507ee2f4237ac57705960b342d385a50606472431785ed0f061bd25a4c28124b91d2e166833b23aa059a352c57701a61ac435c86b70db21a443b282cb059a1d1407d85a70b4a0c0c19d819b091a19ac0b385ed0f061a92117c4d3007e01cc0fd91970e95074e11781d28e970e843c680cd169d1b7e17582e91741074e269803f0742068c0e881d324dd08c636f8b9f17fe134c01f82e9046206f437bc25317d908c61d082308dbf1b7c1fb8b9a8af3035c2bc46df84be134c01f83a10af60ba40de823184621ac22bdc3f717f515e62be841082af49fc042815717e6305c5c983a1007e134c17483790d6230842bc83ed183249dc1188bc88af32e4c2198c1c846301cc0d1838f07220e4c55e8ac5150a0b14118437980e606ec0fb8bde82af49fc042819102ae2dcc0ba82e305920de2292c3ed1709075603981a3071e0e4c0ea4379851a0de20eac1d503a61abc33b852500fe093a1bcc38f144a0d9c4a042c984ea2e120abd27f010a1b7c5ca815704a2096c92e8bca82af02145fa82e300e60e3c1c9815717960cdc61b8a8082af034c01d82e30cc249dc3a58c291862149425184b317c60e942668acb0d621ad435d86d90ec20b2431486470a9a055c2af85fd185d0b2603981a30726170461985770c661abc16581d51515055e01d82e3168e133413a8acb0d621adc35a80050db21bdc3b0815717961d2c29284ab17c615342af8519185d055e0698073066e14a41198237059a0de4164854d05320a5c04385790af619d40ab830121c9002600482cc959701cc0dd81bd03ee094412d925d17851c4e1488b8c8dbf0e3c36f8acb171e0b8c56283370e252b2e1c7819105de2b141b3817912d11b7e1c886df171e10dc600924717e11b7e36f8713085a10dc2198b4907da314c6088c4517aa160c3008acb0e952d265e892770e96310460484a309662d1630085be9597128c2df472f8c0216f2389cb8b0df349dc5cb83ed173d1b7e1718337071e0ebc56146ad8e0a1e2a24ec2cd0dbe1aba232c3771491103e1d986830e2503460ec849d05950216042840f0df22db49308bb3175a0e3c1c8839305b244bc16d80d1003e2e242568571096612942c2824f17762e8c2328bb50c622ee22d1c6610c8911962168bb90a5211941d0807303461de435685a309c2178428c8bb688cb10b4397841108ca0fb486f8bb08df3103c930807303460e3c1c8839316c62e6437c82d905b648ec00f85710966093c5658b7b1742311c5eb83a1085a14a460a821904362da45a28c5095970e3c1c882d905b612942598393003e093c91d86f917322d8c039866115962dac5c88b8b222a086c3238b93171a2e7431982910abe2ad2565c38f07220b6416d84a509660e4c00f824f0ae2034491d86f91732103c93080730cc22b2c5bc8bcb222a191c60b8b4d17c52b2e0398661072610dc5a491150c8e2b2c5f38c1b179e2d3614882f30c662a2a5a4c3a100e6068c5ba8b6f0432086c2948b4d168a2e0a565c437074201cc0d186610c8e2b2c6018bc90432086c2948b5b183e2d163c684e122492b2e21b803d071e0bcc3198b7f15961de41b392728df32e646298b6318622e7c5c284370df23042383c27f24b91be61d08073071e0e4416d923b096607d410c821b0e962d9c6278bed17aa013c3c684e105221c24235d08903b5103e20784cf099230c2207c38f07222dec265925518a50216160808509a6134494543df871e0e140578386810b11ac5b183df0df200fc9308391216a2d243838b45086e02149268c42810b0bd40dd86b10e5a035404285750922103a5a2cb99072249346284707807e06c403981cf181e2d146058b59085a0214027843f182a0f2426a8c070bfa13b43834b49a16a00fc930838f07222d245a28c0b010a495460a4b49807e49845cc8c351692310c628808585ea02140dd50b5973a493c5c84c35843e30ae1c8860306612e661c7839124a91be603981f703ea0e441958bda88d72d8c1ef9261058201cc5a38c2b172a00ec5cc8b7b010a06ec1d3c1f717c502162ba842f01aa0e9c03981a30d621ae435b872d0d221d942078411216203ec2d285a70b96045c3058485027a066c33585ed215a1e2402786f90316)) (q (ReplayFast.packedGroup 6 0x128c2508c9500b60de488b82bd224d458e8698cea97f7034c5fd515993660ddc494512f86e228c2893ca7b06d229125f2c04f17c9449615181ef002e092a88bc65f06b20d6c1518097049543f61518248a1cb1294250830b06f200641704ac9a45a2b2286ccd85245515be0d7856e877713041dd505f80c6417a6a9cd53240d430e33a91aa95ef122c57b47a5a4661e925dec037177942ee05d91de95d304fc5744fd784ca3f5a626c11f189930261b98c0896f700c45bd44198bb2106285cc36b24451e360ce91d08efb0e843c641a5834a1df210ec045043942d615882b50fdd42be1c28fe5871a05141af4cd999b20fdc6694fd7810214a411a4057811e0a0402b805b21723e668de824682171b240854f91808604227a8c4e909d619a2773c5cd060d375611084d7044d3736047808b0559087610e90fa990f12bc253851898d701941e04c67803204749174c5389e20f0a628c061033131360f18324988f02fc0cc4c45886210dc70f4c4389c2076a620cc4105d60ba47064c419b9a0bd47c84c3998723e6417a8dd498730bac1748e26986f08748ba44dda2d6440426b84dc986b01cc0fc81f716a930ce2c482de8f7f067c09747bd8f7a1efc25e4c1b98360fdc1f68fe498373f641f88fd69327231c07b899298330b0c17d45458a8a19b42b54c098576463a603c08f0499300632f864497ff06748e94bfb8aee0b2a5fcc5850b752fce01d90af03752f9e90e9201179f1cd43bf4bbb89b208340e54b4589b22d122d2c42f0b492ede0228b62976b00f41d987090db2034c1658e4f1dcd2ece109913e97634224342460f807e183a35ec04f0a261af40ed4ba382e6040a5d0c1a504aa0a443be4b9f811e092a5cec30b05b52e6e2af833705222a525cbc12f172b45c41cc4b939512143a5c7c59f1669074e14881d2971b007c08547a3809e1e8a5c5c0dd02052e2601b84c704d208140dc4b7f89c2013c10081da96f7131c8614b6b8086084c5b1c05b00f92d7e06e82de969b01148434b4b85061dba5a1cb35056e2ab2565c0dd12c70d7c1c340b98b0a0b7a05bc0b7017219da416c7830bd91e7e8e0863a8edf1364887474d8702192a3a5c71307391bce30986f321b11cb633a83968e2745f438046f9a38218f237bc29103b51bd606e911e8dbf0eb487e46c180ba0f0235fc5cb022e19cc1ce86ff0d321ce43c1813308960f2c2f646ab8c4a05441ae460b8cde182c8e146a59ea24792348c1ab0352088a163c0e7058d0eee10483ba8d1f01540ed468da44e11dc0a383868d171a2c17582ed18cd1a2e63582f5190d19ee19a83868c5f1cb4346457b8c3211ca2bcc53707d1126637486fb07310e9e29482651aed0de618581f0865b424c33d42c98a862c6a162c09901360d72118c5df2405076625184a10786075600b83e683a7076c15f86d50d81068e023810b02af007c05940fd83ee06e207dd24916e9034693f808501a2108c0ab803f09a603ec0ea81a316e62dac5bb82c905d2034c0de86b90d2203f40ae8b80834707640d182e305d22e4a0d1c1d909a600fc21181d317260de406986b10d721cb434880fd084610ec60d81a31839074e0ec84d3007e108c1c88acb0d621ae439686910462034c07e924703a508c6039838f072608c20ecc4d3007e2e3c5f982ef15961ae4348849905890756269803f08460e9c0ec81d517e6300456586b70eca15e45f9842307220da4196457997e60e3c0c8857902f2258a2bccb8f093305745fd432da4e216a20eac4d3007e108c0ea8ba1184a034c56586b90d2203f40ae8c4c83ab01cc1c7839303aa2e4c118c6f917160cdc3898a8083ab15dc269803f072207541bc86b70eca16942f0832f18050756069857709a600fc0ea8aca83b30e9c269803f16e62dac5bb82c9170e034c0de857703ab1ac435c86b70db21a443b282cd0e8a0dac2d340fb82ae034493f808501f607541d3836109a600fc211822f17e230440398b91093230520eac32d03b208bc0ea8230858b108c07e80d508762fe2117c4d3007e1dbc03941d581a600fc21186b10d721cb434880fd03a7108c21d8c0b181a068e241857881f749fc0ab84d3007e0344211808501f62dcc5b580d305d2068c5c381d30d1e07520d1c2e906c2134c01f8073170a12640de825f07da1a2a07dd27f02ae034404280fa82731ab42f440fb9692134c01f83a1084601cc0d182c5074e03ec5c78b4317162e7c5d0825f0a5215dc0de822f0d621adc3a6876509ca138c2d385a50c5618bc3a881278efe17b207dc2c5074e2d241b084d3007e0e842118073034608c4069857b17ae2d2c629825f037a1ac435c869101fa03ec0cd83f722b2013c09386770106021c35581388af7134c01f85770af61a940de86b90d6e1a443b287450b4e123462546a596921bdc5ea457b96920d84269803f00e612645af81bc893315dc06983a103461ac435c86b70db21a443b287450b4e14f43a684e10d4a1bd21d3c6df171e0bd460042c5858a0cb61968b9f05d22ffa196c1d905d215ea162c4d3007e075435c869103b2074c06982318af62ffa0eccb9b07ee2e7a0eac38f072206f40dd825103ea0e142d9832c83a7108c1c7839101fa05540ec415781a2108c93f8085071e0e445fa8b79172a00ec17480d3180a055c5a48bcb03a630c412f81bd0d721a4407e815503aa) (ReplayFast.packedGroup 6 0x3b7e6ac8eea9d9b0d740c782a89b63283c1b88a209727197c323829b059a1c2c14d82cd17262e747504d6b8eda15925cec6030a412e4e32f864709ae46248278e2505e6479451842cd9fea135c73e429b859a0a6c5c9826f173a13647314b9d85360b345c9865f0c8e2e7412c826f04e2128c6ad8eff011e092c15180cd1ba9308e2a58afa973b0964137855f1dfe449476181ff18452e4e2af84fd094635ac26c8e631cca36c41118f8714622e4c151824b0136023c5ce4ec18b62470a6d8c4d91cc626bc0ff8e2d224a3e1c5c98a309ad7157c27e865f0cc6191c3028a7b14f235ac31991c91ce135ae2af8d39946233b62cd8fa893471434529429b859a0a6c26c8e6e85370a6c166865f0c8e1c2c7d3453d85622aca162c2bb14110a6e1668e6f0946197c26c864705363e9c8e48a49058a14f46ea8fb51f8a03341f78d648a7b197c3238a49056e14f41b88cec8a7b197c51a8a0f06ee0a8c8f18940853713f433184d90c0a197c3238fa70a7a0a6c4d18d31935e26c428389a499db0dbc51089510546478a5afc2a30ab52926881837106c629224d1c1ff1d8d0a6e26c8fa70cbe191c253912506ba05340a4919704123374022829a8a7b449c15e83bb93660da44d142cd89fa128c1668b5f077609bc12c853d23563b7c71e453d96be0b341dd826f04e2128c10681c30a7a0b146ac85979ad60fb46b4453d84b209bc13884a30a7a36c41f68d6b180e3c2a29ecf09180e35a21ddc55f09fa128c1dd853d19da34e48e185b11f2a08942cb82c5173a3a0c1fa8d2c973b0fec1f68d309727197c8f18a8986de25322cbc65f00823b04047824b01660a940a291e9065e0c341ad453d89463e1c69c43bb8abe206c40f81f5094612fc32f84d9041a08648e48647146229ec29e859707760b1425f855f103e206c32f864714f614f42cb8db10775165e7ef8ecb0b2e166c2708b92877714f41f68ecd19ca3fac27083cd0b2e2a241dd4b5f859a13f42518b5f173a136473e91ab04aa390c76fc08f04960a8c663c0cd04492e765af82cd09fa197c32384db03ea128c106821903862e741628d59193a09b48e88d3d1af631941598bb0993b331c7ee4b9d843208340fa84a3173a09b412a91d1056632746038d3d1af62ec46324c9d9d563c645d88cb2973b07d42518fdd213233ac76f8c9d1e212d7e16684fd09462d7c7448b9d1f2a08941628e99208201046ac4f95894a128c250865f222e0c2c16e8019029207cc151835c973b2d7c74484fd173a08946d88f951d3141061f78d349f2b0fbc0668d34973b39f425284a30cbe43f47218b9d1cbe192c881837124b53e1e5188363148936ae15b893e96bf070c26c820d043243946d58b5f1ab23c9e25184a11dfb156c775c0c1019d363e0c780ce9ab31294251865f1d82023c12580b3054a05148be4ba18b4210fa5afc65f0c8e12948818db11dd63bf45d08d5907de407417382f31f0e2d7c7004d599b1e0b9c1798d5916be348277ecd1705ce0bcc6668b5f18f936c625184a1225a156c86883e6974312942518c0721ce3bac5d08f2705ce0bcc77e8b5f1b612e861488ba1211a2dfa775d04105ce0bcc7ca8b5f1c2936ae32f8647094a128c7788edd1b560b14772cee507d63baa8bec35b22eb47a4186916381c20b72760c35d23c605340594daba2060b9c1798ec116be36aa881ca3506d22892872c21903ea3f7484c8ceb094632747888edf058a3fa41f78d71011e092c1478bb09dbf301c8968cc79ae20fbc7f44c9d85222ec2166c2cd193a157c66381ff1dbe09bc12c8e2f224a38f276fcd3f094628c41b18a4523a638c41f682c51c6534fe2518d399ce60fec1f68d2b21ce39da676c4fd09b5331e25189af235609bc12c8e731c7a0fb460382c51ced32761668c9d1cfa197c0ff82091c6e4494721825522e932761668e7d094632748d582551c8644940478e3704960a3c74480cd192a2ec601983cd009e2dfc5d88070993b197c3258c9c858b197c16283e6993b0b348ef8e7c8e1f308c4d742cd8cbe136432382cd0abe1c3c13791df14f6449c0ff863323a63b7c1fd91111a7d1c3e166855f0cbe1364323870f04e2308c0ff8209198e32740668d38998f449488891289847152c505470f8abe128c4d781ff04121c3c76583ed07f63b348738d388e1f462426c91d321ca0714518804519da31bc1768cc6859b197c26c864722fa0b34385c2bb23a10b368c484d9097e3f747fc8df3220600f421b83b30e121c2c844867d22c60b3476884e1233a0acc28842cd9fba46246f9803d097e13647fc843707661c3c3b287090db2308c2a781cf23a643947c0857705da034c166517d8cbe1364323918922fa477c0ff9203224e474c7788dab05e628c2901d17d0cbe136432391e5857a477e4d983711341465e4d98369134605148ac517d9fba440c8b189a4a2070f341e3919719d52ed602e83c28bcb168451842cda1c20b3416585a70bca17345da860d220545d68ba917d0b62191a8eac3751415474e25284a30cbe449488b835d0616039416e51638412458a8e8c37506da2bea8e4c65f09b2191c8e1d12f14f546ae8d5826f04da34d28d5cd2b04e239f28cecb7f188633ac02a9197a17e3f8a892c4a3094244928c4c04b038945f625184a1192a016c8ce83790546445c72f8e43066e29142848a46a2eb)))) (q (q (q (ReplayFast.packedGroup 6 0x67c1cc86ff1dde430268bc3fb18c51b1606e803913460714106821903861b142f08d16a09f023c15446c5838a070c10c820d0ac20d84251904f20ee0ca436288df056e3f7e46d80c11f2a238c7ef8c071e4d3f7e1b0834b1fbe067445d837f0a8623b27efc66707321bfc39c845f03322384473810f1fbd41de15b8a1f1eb728fc77546c5843208340fa83610652067c1cc86ff0d321bac777812f0d8a3c9a777c117022a117c51d46c581ee1b14176846108be28e457e8a628d8b135c26c84a3097e128433386c51dde0324027843f07923d6c819504f81e20ca451188dd022a067c1cc8a290dfe1ce422f8a27145a3f7e2e78e25876e112a4cfc2b7057a267a4d0c2bd1341268e01c80dd06c2157c71289a311d213642af84d70cc6181453c8a311fbe157c32f86630ce6067c1cc86ff0dca1e0c2078cdf05f2083c1608321147a17342f4503b8266043c08a8325147940760e781dd24193f7e0358dd5039e157c7ef88e89fcf04bc0c281609fbf197c339819f07321bfc37286eb0f06393c51e840f05f20b0490090b314d9268e26b84d90cc6181453c89a3135d3bf68fc83229c4b00e42af80dd06c228c40e282191c4a070c1068d178946128468b8efc9c4b0ca451e88e9033e0454230845f1c4a299c536813301ee173c34a86970e6a1b8c22482fd0856109c67a4e25822a118422f8a5314ce29b41e580f70b9e431c225403989ae037401c8fcf038a086479384d70432344c10681c303ea13648278e2521213de632f840e9c4b3bb402784a3097e128433380c90eb6389421b843f079240c47adc3c30ab63bc600b80651cd33e5485b91bc9ad70dfc059475b8cce05cc84e429b9ad61e1a0e2c1c522220114793403980720a6c3ad8e6914a51d6e7da8cdd079a294a14dc03909b2128414d82190eb63c9a763c193019d3a7e1e583cd20051d6e06e80390942136414d81c3041a1d6c68bc4a3094229de51f855a8eb7128426c829b038608340fa85e10192129c25184bf0942199c2ad828f1f2a0afc603808f06961b5c0cc875d2102143c27084df077e3b8235ec75b00e1103e2cd840e853728c48c489af038a07fc104800d008a345c653829b18f9103e3228a7a8073135c26c80dd097e198c35e860514ee01140e281f5041e34fc74f8507217e033415b8fbd1aca3ed47e98ec700aa00e42cf840f18853a7e52a8e699f6a0f1c85f8fbc94ef198c26b84d90c0a29dc33184d709b2181425291411baa39a428382a71d0b0adc50a42a78cbe0a9a734c65f056e287c153c1dd0c8a0a9a3c9c2bd13610a9e151865f0cc60e141c681450f260a9a69fc0f10a0e289a35ec6bd1a7d29de7758a769a7f0b3410c8f268d7b0b340e1820d0d7a28fc53bc2b7143e141c50a4a3f894e128c7ca80c1180e023c05991e920fe0cba35ec4a309421af42ad4793a2c60d7a35ec0dd059a0ca40e1820d03ea158c251828f0d7a3e540608c07011e0d2c26c8361094e128c32f8c01071a298451f88ed022a067c8f490e70732420423c86ff14e229dc34c86eb0b9e0f6409983091762402a35ec4bf09b20b340fa820d0432178414786bd0386129c25284a30cce197c3148385071a05cc0a280c1014a0664873908108f21e4c69cc0e708411e4e22187930b42299469c8a588f2728ac24387931c4134e62408ccd87b240ea35ed01d1de2345c27083cd0d790b3688881c5008a0b322f2c20922390b3615b82bd1dd6267a14dc2ed06f2333206ec29b059a179406e826f1cc609bc69f40dd85360b342f280dd0bca128c73283fb07da34a48738e6881bb197c33184d909ae191c30280dd14f629e469c86331fa134e626c8d3881bb136426b84a70cbe34fc2a18db1056e28d45248fd114420dbc17982e712a237947bc91e301ba0a8c12185c31ba934fe26b8fa4972703dc4a445e58bca135426c8e8709462e4c1fd8d329727439c1f68e968bcb197c32385e51a7e09bc5c98a7b0c6e18cc74f4b938cbe191c2f28d3f172609bc7ad8633056e288406084db043e3a140674f878b9a17b2742c4a321ce3a0e7c38e8507e23a0a7c3c3ed07ee3a527adc561172609bc2a78ea3211e087c28b8c971eb629f452b83c90bde1e24530872907da0ffa7adc6371d3d2e4e13791c304de2e4a69fc5e51a7d3c2e899800d00ca3d6a76fc05d226536c615e89b28bcb197c32384d71e16070c2f2827104de09646b78f871e1d179632f86470bca47242f28f0b038608646d845e589ae3fdc76f8a7b146217942cd8a6708c229e276fc4d71fb63c2c10681c3056e150c5108f951dbe3e1e2518d59180d3c2e26b8f0b04e209bc8888d6e9e17135c2518f0b23be0af48e14f0b9fb60fb47f390e71dbf0fec6b74b93857a1c2e2a189b2859b0a6c38582cd1cde135c7e7470b89aa136475042cd85360b3432f86470e162e4a766c67120ed2e4e14d82cd17263e1c752865f0c8e3b347ef8a7a9d9b0a6c166865f0c8e2e4c7c38ea51d42087c25282150cce0adc76690d1054a439476f8a3506de0bcc17389511b3e3c2c72f4edf86e20ddc76f8eeb01562502872c65f0c8e2922868c4a30942156a83bc5cd208315942f68feb8f061daa7efc6351d393b367ef91e31d9a24fc1bb8a209fbf3e54510836914253e5606082a89f0f197c323870b0432070c8e48db194920adc76f8db09e17051483b830d0331) (ReplayFast.packedGroup 6 0x399464483cd1cd90b1615c82c4995315cc12c8f0319520f3478045739f9e33741e68fb48a23386c69a41c38386466401c81c3217a431c1098e5b1c6e354c03c81f5097e42fc2b9919d0a21248649083b71231310e0cf91b68a23138428882b10eae314c844910300aa310a72dc0cd0385366e7498d9b05da396a6b5c361122a067c09986990dfe44246b58b269c7f38fc7444e419c820964748516fa2de3a228ced1031aa60f1c8ce916f84e234b28b3c9c5119e03cc49750c7a18e0cca881cd2f21f309c474850c78386180485e84da9c6f38dc1388d22a17b08648694e3f84b238fa827c2bb209d26fe15d89bea04f0aec81341c38386128c7939091a1ce3a0a827c2b115393a760a8835e9d33152c5934e839d063a6474483eb1d3926fe15c82b1137d40ee03381ee990332040ff8c92a04f0ae44f14d359c86095c69a4efd8186413a641cc9504b2320a70dc27104b2349264bc68b192d1266339819f093134560cf882c960f045c08a8b06971f166c5c749a3831e268c1544d019a0234541e38cfa9b4f019422a83c48dcf1b9c32d4d11868e0b7a0e1c57301ba135c26c803906c2129425184bf0942199c32f8f270ab6439c024914101920a9c1478f950386178c8cb81f50332301c04785e108be118408780b30eb60dfc23c841b1c36409c68889271236121c77e4d119b4e344459a8b29165e152c1db902c9a2303dc6888e090796387a6d3c19f1b4e2cd42408b309b4f03dc6d3812f059a138434b850f0dc61d5c17e908908622dfc638502795f62b745778af515ce152c1db8407204d386e48a8ad316362c845938b2301ee152c2038e1a9eb73d6c0c9916e9eb7199c331819922ce0c9a77ec5a120893bc6462892715ee246a734c2b1150d178e2f18baa8c571a6437587830c552eae33383c521f23bc2315cee7025e0bb42f445e38cce11546298017018a39a20e1c1c3041a3d6a2b9c2bb0071103e1d79002859b37fc6228e26853f0edc1ec85472045071607b859f05f900e606e8039038a0b345299091081e01ac1b08663218e29e414f821711d219cc0cf83990dfe1a6481d429f881e42448638a7900d6088c02d88e9039e19cc40d881f06c212fc250854f0cc6067c1cc8e6f175639b437f86fb0a021a6437286eb21da04cc80e8189143a07cc14f8efd0a52440c73885e30ea218ac2b990bd0a99431e33185170c0a16d453383af1cc942462079091218d440e16083610b260be451850c794f226bc52985210a1a39b2848d0c714ba294c76f90911ccd431e1b086630c0a28c486388e8881f1284207822114a6470c87e440f935e294c474806f19110b360e2803901ba0b342079102a18319ac2cd85e8881f0d848608a79042601ac47486730cbe198c0cf83990dfe1a643728133021e045451e832714620b0417c8593081d430610f90c0a207071406e8039173a0ccc1b090c191d228c486384da859b071406e8361218228c488184fd09aa145c53c88e90ce6067c1cc86ff0f060b32881c0392182089486784a309420cbc0ee855aa18f164c2d885b514f6299c8f780f70dfe1b9417e50c18666180c0e28039135e23a419582b5143a2974529806f192607fc64081e718a6323c848c3b708be29b20e2c03901ba071486383612122145c8815091a1820ef415e9090a1fb399487e8c88a33b47447505199843e2e728c1c00d232d423684681daa19f180426d46c38a86295a0e2c1c501ba128c2508b9d0ab6085428b821f09aa197c3614a3f8cbe0adc50a86c39dd628fc0558645071919e68c189a8838b037401c81c50cf23a840668d3307f63a1a33cc0dd0072071433c821306c2157c71b90bf1d22467436147178d922152361c0550ac607d403588e1056e067c62183990d861bfc38b86992332433a8e8ce91233b0f1c74441c5a33a07128e4c3c91d0d46762af919d1d0d470e03383c2a33b157c1fb8e9aa32f02340b880b28cf3443426d43bd857a26920e2cea1192a158c1049197044a073c64a8ea106c2128c25f84a10ab607740ef8c531d2207140288a37065e137c2f0851311c21d5c0cf867907320ef437f86eb243d465e7508c950412269488ec3cd1d11071675081c51929445e15b88daa20739bc73291170ac239941108c89223a440c868517d80a210fa881c1cf09fa440c7e8c5cd1fa217b288ecc890442295487283c903be44cc73351179cde03341fd8d2889331264727510383ba077c8998a3721fb0f2473350e5856e287a863ce6f0abe39b2860ce6f0abe148473646c5857a269c36289a4a12339941d7846113513f463bf878b0dd21c14184818107311e1e2f6871d0f0d268e1a5809723791b161db89aa838b0f2c74840398072268c26b84d90cc628c40e2860514f23de47e841c5807203744d184d906c2071436288e8905b0e6441686fe8d8b29e41b08673033e0e6437f878314620b367bc85ee838b28c426b81c5065228f4474811508c2117c5338a6d01ee173c3df86950d2e1cd4371844905fa109c215901280731b1401c89a309ae136406e82cd21223f7e7ef8fb2a123128c250855b094a03341538dd4a0ef0af44644fdf87f6358a68bc66705ba0b6c1a38a7781c2066246fc54314691b1606e8039134607140e18219041a135c25184a10d8a33dc46f85e114ee345a46fc56106c2128c83b8329056e423c7ef88dea11f)) (q (ReplayFast.packedGroup 6 0x142938fad034a3c02293c3c91a1e149c0d28fb88d170f247de452787da3c6a1d2ca3f094600e40bf90e70192291410a84d503ea068425f828f1f2a3bf4603868b1cb63c2c6508c9f19e233ec67783a50a4e1a3c27390890d061abc35885770372332401583451ab1328601f81b90d624224748868f07da3282748c3ed19f9396e251817f042a3e546038efd051e439c06481f5007212fc01881b90d6242247858ea11cb61a3c7484ea187920fb41fb901e9d270f3c3df871f8d3e1c7a748ced507e23b6272dcfff07e23fea720c1510292107a345c4a3148a08547ca8c0704563bf414780c903ea12fc3458ca719f200fc0dc86b121121a3c7858cfe8d17128c7ca8c071dfa0a3c87380c9097e00c40dc86b121123c2c3458d0f0d1e400a687c3c920460fac8164a3f807205fc52282150a2e135425190e7007212fc32f8d0f0a86295c51f86469a1f39046838cf907d6343a720c7a31dca3b72522c2b7036208940fa84a30942470c8738e41173e2854522855f1cb634141f68cf69cb712fc0188e909c83128c87384a12386073c25f82a31c82157c73680311cb63a460dc86b1000a3a4478e83c91e2d3a460d290211d130f248044e6d996234140d280050d6206e401f8cf69cb700c40dc86b10d720014344807100a23c740d290209c83128c87384bf1cb639046538d07034a001435881b9007e33e272dc4a321ce291625f8a4519fe344c1e38cf8948b00c40dc86b1000a396c0d28a449cb740fc1e590229c8300c40dc86b10d720014344807100a23c7c0d290229b6300c493c8b7a9b1304cc85585e88eaf1d5c844868e9a6b048c1924d1189be143a672c671214d11ae23586b099b336346bd83c71b01333e2cc85ee999b363463283cb1b0132a61f58f22994f32cc1518ca68ec723847278a368ebf344c80c83c920611aee32f837f0c95000e3af8763000a1aec00181b8860b0a8c1824bff9e4a32cc1e68f188d1f139c3474bab83ba0cba38bcd750f1e40fc33cd00907ee40e20e1c0e51a2105fe0bf80390cbe19e4135907304d2070c4df9125134634f484d81f71b120aec4f683d908f2281233cc17f007219e44d782050406294c47483d50ce619bc53c8a7b0b6230021eac19f07aa299c230845b14f242b453643d5833e0ebc1ea871f0e0a1a7c1cc813106c203b407a817d129919e615e86788d8b0ccc7d94679807206c40bf8f2720ee0ef485f806b134e128c2a787170d8a19e4200c19f0cea1002362c19f077a01ac4d386750a9e1b141b084018732310c37f87030e02062438d87290eda0f5420083ed0ac91b164d3865f10a20f8c4d683d90d8a150c6d846c5a04640fc362845f0a411c5e2af85070f2611844d483af03ce3ed233cc67912511a764df899f135d19e61b789a083cf180c867417f82fe0ae40bf89bf0072094c13582670946197c34e8bff13da439c0f38939019a278c33c89a308f22eac50241e78cbe1c5c0f38171141611e450284811f952ffe15d817e9757120c666468b9dba1a2c6534a459e3e0f2c792469d8946197c7888c07057627b48738fe907b24684502468b87923b8233cc4a1224a0c168e18cb31e320f2478f41a383621a2c63f82e9199d05fe01c817f0406068c18280cd19b10c160668cdc83cf030425384a10cce0294055817106fe06640f38678834705fc0d182b5143a32a432f864b034605fc15a8a1d018200e40fb809f0cce197c53d869d129a06741bb91090dfe1c0c37586a7091a2ffc0b38a45030a04dc1ad819905820c341828a3c8d3b068c0bf8039040606c425190e70156033434e8d59224d1a7690d8ce507e2339a0d1c2bd02ff26bc34e899f175634d44d0892902fe197c32285b71352068c07c8de29a6b030425386670cbe0294055864b0c8a05c42db85b1033242042314bab935e1a744d384a30cbe26cc5d5892922b234d41c490e70f2e46844d64d35935e12342a18ff0975726cc4cf80c1094e128433380a50156079c2a18e5b1f4e05c40cc8d3521022eac7204e5b933e030425384a1077647a484083bf1c831b147de46799a6a46f20bfc65f091219e20b4c16902fe05aa71fc03b03711a764d7899f0d3a32a638b838d180216c419947178182129c38b469d8d3a26bc33a899f013e00e4253865f195224a40ce836f07321c0c37e86a70eee38fc6d8c64b1b6138fe2a1848d0c820bd40b54ca981821c5e05280ab03ce0caa34ec9a1135d079e333907f23d206648de814103ce00a20c0c5931ef104d62f787890d3a04c609a81810261178e0c28164854f118408341c384ce09ac1348d7081bb0f0c06282a880af019c629403980ae0a9c0e1803901ba38fc65484d9041e032c25184a10ab6178c25389a30cce30041c6838502ee090c38b4e3f819a0a9a71bc2591c75386e0a485c280af0a9c0e1803900ae434c654405781ba00e40e182a7228201043338e6f04b238ec02b807c9acf19cc62142a7854e3c9a2f1c5e31aca095c7824d439ace09c47e94ca9a41639ba2f1c27104b2350a153c1c3007203742f182a709ae128c84842a7845213646ea84a509460a9c8278b9f195134d603181f09907320c66d81ff1935320e10481fd1d89178e01c81c301ba34d426b9027137e128464185e321f9320e25091252386320c71f83c91c8134d606e80390386450469a9026992b3a8488e8c949a6b) (ReplayFast.packedGroup 6 0x396e2cc859b120138fe71f8aab0b4316840784e3f8b3616645424e35839e088a19fc60d067d366e1ba91089aef1e0c3bb8ca78b36329a56ac3b70b9e2b52398c487075e03dc2d08731025d35ae15c82b11375358e5268a2701ee267c8f74ca5840a07dc6524401944e19ac8f783710b3610026acd1c3176a089269fc663238607cc03184588e6708240fe82031c6910e68f785a101ee121c1d786ff0e6610e20d2c66b0b320692688c3612301144683985109a1f1a641b086ff07311cc621c87310d2d341e5d385e89a07123c3794cf18b9a1bca677c0f301ee256266bc123064d325e08c844898733bf48de4c139872304c4b74c3981e603d45734c1381ee26425c9cc1317262502609c0f301ea28aa4b0c96101ea2af246dcc3911b6304c75141a38346325a664c1170ec5329e31d86550bd132862838ecc988315947f585ee98270bb417a8e5c947728e422d8a3a959b2b34567896515a211f407a83d91c21264e079899287ab01ac06683d495ab2b542014bbd88fa0f648034bab8ca238925cac11714b643140994adf81ee28c20c1c115076e173c225873b0e7e1c9c34f917b030604ca52dc11712e1291e743820319ed29160c68326947f04547734a15931e0edc4cb476381e61d8a4cfd1710f7d25c61db85cb089523ae3bb878091b730e46ce47879882366a3b1c19b15be04ba3aec3b71bed1d5e33890408ea70ebc24480f51bf91c7e11281dd065e08a20c4c18908051b562838ce48d3b1a744df899f056a287219cc3cd07963a020f6ce8514a5079e46d82b711d105fe15d82b111e904d64d18198807312a486880c1051e1d4c36a8039026a09a4129826b02fe07d425f84a10672087c1098bb51f2a079c38f8d3d1b1a36043ab81ec8e3f01ec03584a9094e128c333865f011e301c2e181490332043c0708d6b06b5079e25090d1095200e40bf813504d6094c13486d50ea60ce45da821f19b2084c7ca807b036212a425384a3011e301c2e181491eb6079c197433983ea06c425f8339044a073c0ef82a3194e314c792871f00623c7c3adc0510d7a07b219cc0c1019e085428b84d506720cba38fc4a119663c941e5871e8ea712a401c813504d2094c135817f21a206c43a9822105463c123a9c0cd1ac91c7e8e18f1e8dab0aec09a46b58d920492320c0470eb50ce60608f950952129c251865f1dfa301c0db818d20fe0c34055835b18020e320dbc6670cc60c9c1a88198834b121c3204135895200e40d8817f034a01ac19c88e9026a087c0db8329147a045426d85b11d8229ec3378c428b6b067c079836f172a04c20dbc339026a29e41978339095205fc0d288e9026a19cc0cf821303ea00e425184bf0942198c51881810ab62ed41478f95057e1ad43698a6d0d6638fc5d74135867206dc09a8a78836f0ce4254817f034a23a403586630a2e18142da85b11462299c53d80f723de45c40984135867212a40bf81a511d201ac0fa8039036212fc33990d1051e0afc36986b3036e06e40c0803b026204d434a84fd0dd2407411143d381ca066219cc1a5095205fc01c833907a60adc33a8a1504263e540d881e709422ed43318a55065e23840cf806b0d6a289c527811718860bc41778bae87a712a419c80390362079c1e94401a1921bf21e9c4a902fe069419c867504261284200911711d6238c7ca8bb50a0e01ac331832f0d6a239c2e5878707a51006254803902fe069419c90d1065e12845da82131f2a01ac33186b50cea10042838d3f14de045c621837106de0d8c53e894f0d76291a200c19f0cea1b542008a5f14de045c1e9871f0265100633a840105e20bbc09a44018cea067c8568a5b0a9e100236ac0f1215a28b235ac2130952129c1188123064e03a486682430b850ce6254817f034a01ac01c81b10cc60ce428b8605044616c43ae88e1144e295c15b867506e228540ee908e8a573f7c7e74339895205fc0d281f5007206c42a786b50446073c3ae88e114aa067c15b8675019a285436a82a303ba157c51b87631826359478285cd0dd21bac5c486fb0ea61ac41cc852b067200146bb475d895205fc01c81b10d6a088c0d281f50946128406690bf0ab60a3c36a86d78abe3ef41e38fb48dab128c25f8fcf1ac62ef435880051fae0fd47818fc3054625c235ac4a902fe069410b90d11f2a033431bd09b074b0e947d68fb507e23ec21d2c3a520ce3592293c6370c663f321d2c3fb1ae90c162a18a70834b12a40bf81f5007206c425184bf094206941d283050bc2145c1128f270ab6439c8e1828f05460afc73686d10dae00143ae8d11147d0c160d28a79074a0c14254817f03ea00e40d884a3097e12842ad828f057e1b4c35981b70372060401f852717560892293c4d519f50e960d284a902fe07d401c84a3097e128401881b90d6a1b5415f828f0ab50c160d284a902fe07d401c84bf21a20a3c15f86d30d6606e4018803f19a506960d284a921a203041d280ce834b12a40bf81f5007206c425184bf0452088427e8517039e069452a82b70cea28540ee8a37060a334c66e83fb07da316c8738cd6860b00c40dc86b90d12429c03b41a59e4e12842548039036205fc11091c303ea128c25f90e721a20a3c151852719a60a3c25084bf007e06e43588005148a0c140d28d06948b0fb41fb8d02947f32bc0d28cfc8a4f07d401881b90d62))) (q (q (ReplayFast.packedGroup 6 0xc1436b83af104a300422f86010bfa1c9c3cd881f076e1b04801855f2001209605b8e85060a36ac08387528daf02dc1828e850dae150c411c3af090e4052407c80f008e01ec0674821896a156a40fc229221e421c8ed8d8f2105206e33380cf015605c405290948da302dc3688811895a12cc2ad47cf808e040a368c0b70da2439422d8e850a0e1c9c33881270f370adc50b4797835606bc19047578a622e7a3a7c65f0c8d178e2f1812e8e771d0c3cd4727856e286a36bc2b714411b4605b830521ca00e42df80ef0b3e02dc87280391d0a141c1d7901b089313a428c43d580621a1c5bd4305856e2862077c2b7141d02de01c828f07aa07d418282bf0da602dc230881d104236142b88a5d0a9e29e452985af14f619ac22d8a6d11d20edc40f881b14b6049c39d85050a021c9c3a783db07fd02de1ea81f5060a0a3c15f86d1007220744108d8514ba15642a786630892117c53683bf11d2299c52983b7103e206c08b819f0dae28f42e78ee10e761cfc393869f02661efc03680ef016e100a36bca6703ba0ca4408832114620b5407b8f911bb91126231830511d20c1453c83d50072155c2ac86630a321fc451e86d7033e112236bc67314f111262e68115060a299c7488a30881f19ac2cc85e8860b0c1423083050072103c224469b802a008c05944498aae156432f845f11c61e4c47088e5077e239c1db83af089216ac3224449947623b2207c65101820c142ab85590072199c32f845f077e1d5c20784490f2e19142d582c71daa1b5c34d84bd20fa03dc1db8015004e2064084847d1c111e5e2ac845f077e194406087970aae156436b869b097a0edc00a87cf101e03d41d78df68893117c40a87971b09103e01c83d5060a117c3ab89a1022e15641df840f14c229ac51a83b701ee0ebc4118e92881f15642ab8651022e28dc20783b714b22094514440f8892209446f840e889328ac2a191ef1f7a1bfc1948601089228e251dc543200528de34d84bd1daa20a40cf87309343298c5388a2d104b067c07b91ef0dfe1a64098812f00d62044777480f8cce042a3abc45f149e19444058d850eae295c3cbc5ab18011d5e08b8d628803379c2af8de4860b156401c83d50a3219442008757060a238428387af11c616bc476845b0a860efc67888e68eaf155c2ac865f14aa297c412871d0b5e29f48fe875708b60efc53783b7205a120453a8413882641ea3abca7d129e0ddc3cb848d148229d2182c4230ab214643288671146e141c22d880f0ce2141c2a78a3b0eae07747ca909b060a40fc82489a107e603346c64a378ce2156428c86511016067c6c285af14ae116c5278117149628dc76c86ff23da289a525c9a1144e01ac1b88d66948343747f88151071110062008a5514d200e42ac85570e3a146432f83af1e16157c2319015091211f44a78a75082a41ea200c5590072146420088e10aae141c78588e48803156401c83d50a32155c32f854f0cc63b9420085071e16141c3388a59033e049c53187f1147232844d985430f1629ac3828edd073110062ab86710ab21464328865f0a9e198c4058a4b149a3614249840114ae118c32586450d761fc41b08583144e41ec5204401890e150c2004ee580720f542ab85590a32198c77285071e023c2e1d7901920260ff41f88d7921ce4022781d0ab0f7d3c06283867114b225240938a630fe228e408a89ad14553b9601c83d50aae156428c86631dca3bf63f884629dcb3b945264d0f9a1e191a2d7c5af1801203e60085af101e049c40a4a3b8a0e19c451d87578b96049c3ab854314c128ee51d830519413b96338810717263b9c7728a269dcf141c1d78dfe9dcb28dc4a281150b9a066c7484ee182323892093c12714b53b761b0864a935b067c4d64ed98f0611242c992009dab1ffc3fe84bc9d2303dc2cf8d06902303040ee8329102208824d9c5071f0d200e1d683a9102a08c440147f183ba26840918bb5064e1fc411849ad81e60dbc5cb49a18182077440882249047157c8014811a21e033a3f8c1af075a163c25e47938f5a1ebc25e471d9046209425e46d7901a203c25e469b9022204c25e43d580720ef436b88e914ba26bc037819f07aa117c536811702661a6c38e879308c2299a3c9c3b7075e0f421eac8e9135e067c0378a5d14f23b343398b9514da116c53385590a3a23a44d7806f075e0f5467b46d7857a41dc2ac879308be0efc4d58461007215641de851d1352045c3f886d713591fc60cf86750cbe18044d080f7025e1a6437f839923da0d8432489b28f2719d483b83bd0f263b343f8845b1d211fc63c983bd1d9a00e42ac851d135226b419887f108c526b61d78fb28fe326a41de8ecd00721fc42ac851d0cc6048c76a8459082a26b41d7847d20253b562ab85590cc6015c1e18f95064e005c169824c8893173c08c865f0cc61ce43758448877b0ef45294e8fa3923a3a748c9ab1d22049e2e58735024d3b36283850d135d19460d681ab1f2917be5c988dd11ca03e445d444988922bf420282c10b2111ee23d8a728bd717bc32885ea8fe31fbc3f88d849d8b172c2f64cfd99fa40841e68ffa99e30edc8184a518b3218f2373c5cd0dcd290651b8a4119e22942760c65522553a86049824a8e472ba439190ba9d23269c4d88a5b13553a0607b89329cdb03dc07a89529cbb02ec56ac11915a9) (ReplayFast.packedGroup 6 0x5aa458c28b06b6093a457c4f30449226654f82b7164918ae5998af716810b1632f854f0d06192c31582b7058a1cfc60d462b95a62a1c56e80bb0c55225e4ae82b713350b1615b82c49077199c32f8f510892128c2ad482395f60ddc4b74821827a04ec588481b9d860a4477f480f86e233b23f8c19d06de23b430881608c7f06741b7863f11d91f0e333866300d211641d692108ef72a2c8d98ae08e7f1aec4a9837715151cae395896f06ce2b1a395c36f06c625f2379c4af10411aee35d82b706de0dc44af46bb86de0dc44ce46af8cce197c22346838a5e0f9a315cadd15de2b5456045e3a02e412c1e3902e8b5f141c686902b0792404a152c7df06de210a045c08d0116066209ac66705460a9409a41818cce060475090b6889703941a382d880c301841e141898b960edc0c4844a8ae314c4125454185862bf2282c0cf01821a72280c0970331111e89e81f2882b13a42798226882709ac78841a582da02ca069c0b701a606940bf44058a5e439a0d2c0b7056206921e8cad115b6049c57641a58e56034c01c86670cbe198c559883910760694339819f0c9630045528a9d06c20e6437f873914b62abc22d85bf095a12cc84b41a581a61cac55980b7156a152c0cf83751b361bfc37e87390eee0694554845b153a2abc52d8aa4860f043c19342c594fe328454141818a620922069c0b70072197c2a780d30e561f143e189251232361424982b90ce623540c085af1236141448585cd058a231435d864b08c624341b0841512061bcc49142c58ce60dcc0ce83990dfe1e0c2f4859f1205060648a87c30f8a36142ac865f124e060422d8921077e152c816848d09022314209892283032454411891a81a7197c39580d30ca20b142d788af0302192c0cf86731a221cfa162c03901a619443958557016e0c1c20282c516662c946c283af07a230042c1907d16562cf41f18bbc87a32c9459980c11336203c3a943078e5600e422480d30ca203042ab8559016e197c331867307a2140425c84470a0a0c1c325846310360cbc03d80cd210e11fa282c4490aae15643318efc860f0c1c4bb8c1311c10c1e3398306888f18a458d844706da2b9a223cb290ae219cc0cf828f07321bfc39c878314b62cbc3f88b050b9a045424c84471f0e17a46b385050b4e2dfc341877a8a0316fc60043d185720f4481389f71b0a0ebc1838939180244342c18fb120fa11f4502430786e603d424485e281a71cac2ac80b70072197c32880d3080a2cac5a08d85164a0c1c22d8b39077e152c1db902d091a12044cd841316790c1e59288231665034e05b872b033e156433980d3060e2cb4593845b077e2cec52d83b7172a049c39f83cd0e0a0e641379002860f116c1ba819f22121bf43bb86ff0f061ce433983070a02172c08b844b0bda0f2c621450186ea067c88486fd0eee1bfc3c186730a96329c57743078f06152c6538ad2830322044468a5b08b6228a069c039016e1cac15c84490ce6067c32885570ab2198c52f80d303022cd45938d85075e3c2c28285710a020c1c58487f115f6293c59d4307916222cc339828f022a0c1c13785410932310c357868316fd0c1e32f8fb50c5640547ca848908fa426c4ce9195167d034e339819f06ea442437f86fd0f061ddc0698599081e1954243863c81a70dd40cf91090dfa1ddc37f87830dd61ce434c86fb0ce619442ab85590a9e198c58d889b11322ca444b8a5b1b0a124c2a58b2f0ae2329c3f88b050b9a04547c383070ea248c43df85010a0a034a52fc19f141627dc8ea91090dfa1ddc38781a49047152c4114a4f822e172c7484a4b8b96045c5d385ec948346741348cd88dcf2c5c5868b271606124c3068c190cd61b9a51bcac112de2bec573866b146d28ee55d8127157d28de0cd80f50b321c9a50dc0f513911fde08b8d668e570aec05b462b839e0a8c106862b09311b46368826f04aa3c12368ceff04b23e9a315c26f04ce0954721460984b238f224ed06f225111fe905920881a7034c304849c88f709bc1338e6e888f04542e6862a880b0aec45743d185760ae43fb4181857622d2096c36f08fd02de0c084610da202dc50e81810a9e04b451e8a5314ba02ec22f8ad514d904b636888e90da2060453380b708be29b4529819f143a153c52e840500d60edc08b91b30e4a1a6438d8739025a0f442168446880b1b440c08a67016e1a74194845f14da294c52e83b7143a02ec3318c4d18a6045c0cf865f0a9e286c27490e923661244392872b0e721a042238137080a101c23d4a1b8da2294c66a8fbb079a3eaa50bc4e90a39268600d83c291db06741b7839891cf06ac0d482208303060436888e8903f03cc078418183021b4453c418191ce116c3688a6d14a628c43398a5d0302207a473c6d1016e00e4533865f1462238c53d8645102216fa471c19f0ce647b4243837102721bf432a877722551cee079836f0bc5184e2498ae90c261cea2f1c19b0bc60e62470c19f0ce6197c08a87270f7e164c687482581ea067c1bb848b2212178e37f87030d321a9c2f1481fa4022f3c52d479b88b629b2393c1150b9a341a0b2c16502c20fcc8ee4415882a41f236bc5bb20ad0ee60a6824a801701441dc800a827347bc2cd8138825701ac09546d1816e1b4488b429b8ce2166c2a1829b0bcd1b463688461016e1b44742869d0072)) (q (ReplayFast.packedGroup 6 0x257c04e86f30286199c11fc0cb0331071632f874c82cb043c078812100d619d415b8c4306e22ada04ec401115e43443798811024220ec069895f00f6197c2a7866302ca027411f81c514e2245447a8919123a20b437f87030dca1ca4249821911fe242c160916d06fa14ac48682db23660f1c1618f72858308640d885bb124e166c17c880f05820e1c13e896b06bd124e03d8289051a22c438b41c58802071411fc36122da1aea0e2c121123a01ec4578401013a059403586631ace20b408a86ff0d321b9411f81b111fe2b0458381c508b62c1211fc8af024201ec069828d116223e204ec1650de6034c4af806b0a9e043c0c681930e7e245446288f51246246448e882d092602ec381818b0e5204ec8ee91b3121a0f5c4909081047e027239fc73f22da20861b08d668e7f1aec6b3416580d6034c162889701e220845958ab303360dbc2da81310cde1a5434b8b410e421a8c8b6837d02ca04ec58947178cce18fc461914e880322bc39f916d06c204844ae86711076034c2a7891d105a1c043b684010dc2141c2b28fdf0c83086441d828921361c5a200c73f22da0d844ae8121123a20b437f8699056e034c1be8671107601ec035866311f2086410780cb0c821004621810f022a0c9453f80f312a923e6457812100d6034c33382890c7e230c05e91fa8e7f1cfc4ae88af0de60484069895f00f601ac333865f12c20e1c45881b104fa032c4b5835f03320b04338891d105a0adc37f86e512ce29c447c859b05f125ae0a68e1a92cf043c621495d824201ac162889712ba03c2458c6f312be198c1448531047e0d144588213065e41fc1934961851a30dc10c8fa70abe3e924aec6750b69249633a8398924729c41b788c491ff0864107832491ef0c8c10983269187025c31f48b19076156c2798222915f0334090482d8ce60e62411c5070ce23102410c0f1058a03cc44b47c39d4a367c1768e5e8d771aec411473f856e1cfa3c0c673105901a605f80688ef701443b1c03121951b9e3398d148dc7018c35746418cce427231fc531049d112626a8448882b02bc06743d189e20efa1a0c0bf023e01a2162c3d11249006e00d8017001a078c83f80688243034c33386f31076048416288af044a08a425b85310512032407391af03c60cba162c12110761bcc40880d30cce197c33181a9037e07041a080af014e032488a827f210a1a0c073864b235e444c20a842108f21aac0c68a6f219a01a44be81e30c7e0b14078463f8d7611ca315c2e51ef911ce7d48dd905da3dc220ac34101a606a437981210cce032407391af0cbe070488a864b037e02bc84280a7013e20ec408845b2102113420f81990f86293c0a88137039e078c20a80f114e248fc51b84010daa258220ac8110cbe192c889841511fe225c23986750fe11056408865f0c96444c41d854f0d7642647d2855f08290d0606981bf0352048441d86f30cc6033c0c980bf244a03a44be834088e718ac4cd4415971e3bc46098e0d0dce389c1e58c7e8683199c331841520b6089a090c77b1076034c333865f024222bc1128229095614c42978289050e11cc04f80af015a029c06483610c8229f423184430b260cbc8308311033204dc1a080f1112e18fc1e88763022e257231fcb39199224921e8c2b711ed0d0631f834114e21b8c338923f0a0e0f444b5812712cd0f4633885070b5e120c1e846e395ba2bbc5698af512de0edc1ec8483203d0d061a086710dc61fc445985070b5e384c1f58dfe86830d043718781132e19cc0cf8bae8f03066c0b086a30dfa19cc47646e385d23a0a31fc6e30f0218fc91f478195ba2bbc5698af512de0edc2418f8c8dc71b8c3c086710c7e29d4459478190421e044c348218ec603cc08b8dd11ba6373c2338b368f03263c50a899907b23e2a371c3410c7e1b8615b88f08c7f141c7c78f850792332a1a0c8c5124619cc241863e82431dec37980d30cc606a41a0846308b2064c08e8121235e033a1a0c0d3037e20441a086670cbe192c88984430dc202bc064909c8dc3197c6c780cf0516418c05e85310dea22c21a0c45b036206a4379881101a6197c1b0828304fa363c0678477032648948aa89930b2642a488980eb06fa0b0437180f1112e208417c86e10dca1bc437f88ed0c9e19d41a08b128dc719cc371819f07321bfc372878305f248042f5923f0a0e2bba371ca710ce60be437286e30dfe1e0447692011185264e32f844318022b2a3bdc83b1022034c32f854f0cc60ed42788c531b4e0efc8e180610ab643a46ac800d0032116c11380cf094611cc0d89115168a0424057864712fa0b043bd86bb0e7e48fc15b890312de1d4c573477b950623fc3bd891d833a067c46282b7117923fe0788897132603e448e477b8ce60e6437f87030dca1e0c39488ff18260adc6778acd0ef62a142838cce91ff2a7c47f91b311dd2a7e17c859f1cb6247a541cdeb1bda0fac6f74a7d8462198c22c8d3f044a112464384a9210129d607987f094e3240c15b88ee94df198c62980670032089c16f897c94c3045c08a8b0092ff0d8c1b7837112fd297e7d08fa707da3e72527c1a9065e083409187c2933b045c4d6497d865e083419349778382136a4afc1ad03520a22457c55b107622ba4aec2b7156123863398675164922ce4c382b712ad184658d82b7153105ae1b788ed0c22) (ReplayFast.packedGroup 6 0x19841c78b99177d332e1c9838f142619841b08369066e28845fa8b990c8d332600f800f020508d65e58073161207dc11a4cbf87ea2de2584c07305222f2a2aac5fd22fd126e3648f90892f155472e44959612346c0ae8d4a882319bc88486ff1aee1bf206ac0d5085e15d42084081810208d624d8497092a423411a449b837211ac358849b000a08d2235c46b03711d0e0a381788e6f1d0c39b4cbb872615643344cad815e05ea0a7c4ed077d052e0a7814a9747135428c463d8c7a47044164b1f82a218941ad42c985922c7a0a5c14b005118860a891b08c3b187431084bc93271344213863505e2264a5c6c00f171915f60238ba2859715f416540fd89a603f2653c02d00e1329631984c90a9915e61c885d70cd113e604d857880cf019c27c4ca18baa1812649d05503e5320664082f505d6372a647cf151e2e0f2c6564339991e0ce474744f989f20f0a0ded1070379323e6498c8d078e323a64cc34d232532066cc82ed1cb1318663082aa8a3f12ac251851e98ff162416d45a189a248f22cfc5a1113e22dc2cf88588b43168444e859b1091319e7108e0107d638522d0c5990b41318e84d8c6307cd25b6246848112d9161e2c585870cd1318e06182ac98c3030c1264c418436043260cc4ef03e115fe2c0857f0cd12ec62dd8ba788c217025cac61b06bd2e3e05d914c8ba7174c2e884bc96ff45c48eb40778cb215b203ac177013e0342000c077000201d25bdc55116192cb659689dc96bf0efc1e88b4189ea19a259fcf510a312ce659c8520967b3cec79f86311e8114ee83e86190a76191259dd15f07a20aba576d22d0052457402d82ae92332bb480782cc8ee3141c4e646cf8aa60a743678671123106262a886710a0e15b43b587710e720622475c8eb0c750626394818896730884277851894872ce4515836314852ce61b6836515892bb6576901a934312c44d0480b86da0dd456b48099012202c0144b37895a0182570cae11ea63dac21b8dbe96673d4c1e68cbc965b27e428389f696573d4c7b1842d1b7d2ca61b8866f0df247ba58bc53307c52c4e15e916096233ccc79d83f71e7d2c3633a91a3072d137e10a8b9c898301442af84c10412137c1e586dc925724ac15b893889d313a42964b0982b6057c6db4b07856e2702582c0e120bd09e6288827895b714c456d4b018c3211e257ec555236517662ec8c6695ef177c69a441989f240ea08ec11d08312bd61bf91a495973cf479983c71e692486008801900f90996132892084f341c4565907504ba355213ac0cd05190996132827904c609d4692426584ca34ac12f8d4484cb09dc1324a9d833e159a4bec97d057a0ad454e4aeda08e10b471345a9899e00f421b8dad0b512b865708dc5086236e2570c43508663d62399c2b5057a2aa22b3c56723ad07ee39981fa95bb235415b88ca93a726dc15b89d294ff29fc8eb4adb89e62d7a56accb51e7a08047574ad1875e141c1ec9008959b131c1e580510d0d2b2e838825f20e92b1e563921684cb099413c8e3c958f33041038e508acf45dc2b34abb934a0dcc4974ab794fe463255acf3d1e660f3465a4ab180de04ca557cc61078e318a552c3cd079240ca54fc50d0a162cca35fc19f0d7d2a0e2838671024d29fe8bb88fe94fb06b40d4828694eb0a4450a47338e6632946404a71937a0adc4fb4a6f899e3a8a527cddb1bd210ac6f04a3789a2134c7ac4a1584022ec24ddc9bb086e10b47e449bb9f6e10bc7d74999933231c463b842b18fd26664cc8437085a342a4ccccfb085e33ca0fdc999197e07ec6424999933244ec7154999840e07e475b49979b7a36fc1f58db882af00440ab41fb840e07ec64c49938aea169a4c7c98f197e32ec1e38cb8931f3d541e583cd1e9d25f64dd82b713c525be15185708d0f00c434381ba892706bc24949679a5a0f2469744018b1e1002265c4cb21fd25767998f35079232d2491c95d1245258628880b692bb414477b825b1ca1255677a82651e95249e13090531ded248e77a8f4b04be3922389c6750e26463a490cd711e22097473e46ad8ce61ab41ce491d8026008405949198a0e15b2486c19f033a22fa485ce19085637f2036c06d026523fe33a856a91f30f246bf45678cea159a463d17723190ee68a583b9226d230e11d80a7051122c633a8c42915f08e41be8286912f027c14241658cbe05240b2835e9043067c0ce88c68e7f1cfc8f6480f8a5e0f8a3c7cd7523fe1e3c1fe83f920151d362cd91ef0d5b1ab42f5473f8d5a430238bc1ad03520a12379c6f1238d05ae079816a8dc71a8c37e91ee8dc308a418882248d77204486885be8c833b04860452b9bb23dc41748e6289270594014405f8cce1b8c02f81f2880303a420f43d7833603cc7f342c58b9a1e02160c3c70f0d07161fc8d8682cb199c090c0e107a5027606988af12be048403c8667013a059416087c514e20b1448a8143038a314c40890d1124e16ec2cd80cb033241ac1bd890d07ae048c4908d83200a0fec81a43d7865e242c68b82c31ef90b06090816501a622bc04e895f00d6199c32f81c50de6050c160823f021e208483542c181e22acc5958b4123de1c0c39491dd21760f5c23c8b3c82cb034c45781211076059416286e10a0e19042954165824222bc069809d058207140b2806b021e19c4835836118850b0609080d3115e))))) (q (q (q (ReplayFast.packedGroup 6 0xb3c25c84a70b760bec16781850972129c2dd83ab0cd6166c1e985cb240204e43c5870511da1eac24fc0af0f1d0f4e25c84a7096a12bc1e9845b0f790f4e1b8859b0cd60eb409c8343033e19543ec863d1782110c07684810e4d0b3e3d984b9094e16ec22d82cf0d2a1cd41e941858972129c2dd871d030a1ecc0cf8d9b0dfe1a64167c3ad0886116c07682cf1095061638e8c37094e005484384b90b76061417dc7c723de1bfc34c82fa8687009c00a83ad02aa040c22142fb875a110c22d80ed114a0b3e08b87be830b19bc0c282cf21821e2c382839705761f12167c4b9094e12d425783a9075a172c2e687bd04621ed20c2c59b0cde0e7c1d691ef033e04e437f86fb082219542e385c90b9a1a6437286f10a7e132c22180ed0f7e0bf417d81850222068412f849f068619fc167471d8cde12e425384b5095e1ffc3d7871d100604e261bc37106ea1ffa1b5c0c106d530c61d483ab19f930be1d5869b8d361e3a42dc3a9075a216c11888889007172c2e688028fc70ea41d68117022a1f8a430c5cd0fc51f661d483ad0b9617343ec472787520eb45d78727114208c44304c2d9e663cdc1f68f3e95fb0edc57e456d8cea0adc2b646e386ee1b8c8c34c298bae0c825dfc14506ad04ce5df8132810300dc04048a7842207c2432c2eb21c110fe267843e8fc7219411888a68de71bcc17147d98fb208c43f1457b87560eb42bd4c27831a05e2217c3ad184e40342178dfc984f0ea41d68c27078e40942168e08984f410c2168e1e977b0eb463b8d09086633ca445c3ad075e305c5de888b111211f4203900c977b0ebc1d583b7177a228260bc3a9075a3ffc7fe84291bed2fd6013801507560eb4439887d08fa0f6481b9007085a04247084bc1828e353a5bcc48708fa22b2583d01319ea28fe1e58ffe93a71f844dbc9b7138f0eac3c749b7936e051443580af1136204c2a3836505763d2a42ec85d0462224a4dbc027002a04240bc497f8172433407290a4876b162c20d413394b625fc5e0405d8266017403383b4936b37cc73e82f51ff1232e46582f105c5232e4658da105ce364a465c2e505e63982236c66908da0a521dacc53124d0a562c3841e8267017403e804512422e9420c806b076a232c5bc86c107860ccc2568af715ba2c1c4e981150b9a067c3398c430266362434a85930dd21c8416e8e4f20b20a4c14a8403138d232e5d2841900d62de44e088cb0ce6067c360833315ee26dc2e681151b1204cc62186950dd228fc17389b496f3017403e804517ea2de2602cc4f07f62e0a583cb0714112fd65d2852087df0fec1f78c3e974b117c3604b998a6a0d341274b7988322de45cc805d078612ac8fb83e696f310640668b7907de2e925bccbf503ee2de25facd3b040a348a180cc810601240e481869c95e3134c578490381a6249a462cc13118a03e44814be38d062f8a3aac4a30ea92f8e84d82aa979716ac2d884bc95e300fc57883b2977f0ddc52d4bad843248da559c2b515652e965d28e3103fe3a1a5d2c20503ee3b6a5cccb99040a07dc7714b999d2e07fc71946cb89661b2a5bcc1ff1a652d7605e83e696a33734059423784fe2e7a004c337001208da5a3c291161b0cdc509460f89a6183a493c0c1055d1e861b091290f42249a3c2c3610f0a099c8d547858f0a39441398d549613177c66b46d39e5e0ba46e2430186023a2a365c23d1a8d0afe36586d3057d025604a83e4952b12b42528518951f010c5b146f385d60bc417a8dc885c70b8c17482ef1f050b8e6fa82e31bad0dae0ee82ae82cf12340b386a10de60a1a0b3c13b06d6059a543c4a309661702537c2071b61296e4bf9244949f1c1c06842e18b120b824ddd09b0f1d26e62a38b0c8ca7028c32949538a8e3d82429c36f01e101de33886ff0e021e0c3b680770bd91a0608a86808db701cc5a881fd17491ad60c6835a8cb719bc09e84850ca515861f686da8a9b0bb47294501898a0f3421f44e5894212b42e04093848e024c28041f983f232d2271c9bb149d04c6098846b833e214a1e9c84301e2211452d884a8597035c165433d8a2a145c25e432d8d6a0662191c4b109521462180c1b119023e241748e02846b131453742338956128c28c41db8722046c1e981d78bae0c8a0dcc673022e3c0c7624087865a076a041c3910726283c1618a10800701cc1c7839317c62e645df8bcb1612309c5bc808517ea2a1c6148b5d03fa000c1418c17066e26e410d8c0480072f8c0398a8718522d740fe804f184e02145fa8b7918622efc5e5852916122e641288b47071e0e4c5d680d1050e1334001803102e608d40dc846b070e021c04186b109ca138c31480052112153411981d70ac20cf418082c30cb6254c0ce8680950f309c0428bf517c62efc5848c31071e0e441c98c2f0abe2a5454782c3150d30a66148be3177e2c241c78393180a087c4dc8bbf184e02145fa8be316120e441c989b7058626d2614cbe300e607dc0ff8c2c984f2efc5cc8be300e6027c1448c2703fa07fc6148b5c984f027c0cb80cf177e2f2c6188be316123f5c365909300e61a3c61386d31732094476f8c2f0abe0afa616cbad185330dc6174bbf98620e4c1c7925118520fc46164b9998620e3c5cc912d24ba32fc6144b9998622f8c5e58b0904b2332c60b8391072628441c78a1317322fd41618a0e9733) (q (ReplayFast.packedGroup 6 0x1ec2248c839094e1f44257837d105e04ec24a86750f62124404f895e895f129c3e881af035a452c417813b1072125433a81a9050a027c3d88491833a12448dd8160894f0e0453e4495835e06b41b0914b092a20ba24fc0af0e2d12561b1882a892303cc41542e3835e06a41718e7e827f054409f44678cde0ae41cb4403876e1c8439a84030cb23892205d09b1f291026168835e880f13bc10b913e87bb11348af43db8a6a2e7a1e9c55100a90ec67628bcf24510eb62f9866883a709640e943ab886610b47e343a98cde1be41cb439f85d616821c5c4951dad04fe0d781ad0c4a0d7a082c10506e20dbc4ca410595d60ddc4b440558cea1d2a013c02719c20f2c7ed402787920f1c674401583be01a2005c00b0f6604fc02a8027002a117c230838b020a2f04084888a87170154230800b10910416013805508c20054082800b0faa1d4c09f429f833e2dfc3df413f8016210a011c4cf076500762a38ab680170054013805500161184084845f08ce0ea41d5801d0046222c44a8887053e224a011c4a70016094425a8015210e12e4013802307560eb43108bc10af60b7c1c5824d016617044658264803b119c0058015004e04241d587b710ee03dc2a38c6680170f4c00a805508c2009c084845f003a008c0058809102a204c3d780f7027e101c40c8bc1185d002e1d5849f001504fe1d483ad177a381c1e48dfa8017005402a8461004e042422f839f07520eb409f887b0f4e1edc43b87df10e603dc244849118f237f470c8e0907ba0f6c01983b108161024005413f802a015423080270212117c09f84af0f7504fe00a805508c2009c084845f0972129c1d6888b0af6353c2e0818f09c626643018919079604fa257c3a90756221c44987e1076e03cc7048e0507d637da248c05507560eb47078df91bbe10ac3008e16891f0f2c7d5446791020154013801508be11844518109113622341db83af182d0b0618082c111b511161408c98885f33541e38cda881b0f241e68fba87c3173c23343d984fe08a209fc05508c2009c00a8415020a04fc60b43d3819a271a167c1f91d5d07161e68f1c830b175c192413f87520eb409f84310856409209fc3a9075a40a4212902e80ab06144468185075a0eac02a886f0c4222a409f81c511010a967b485611eb9061609f8055054a061425c84a707560eb416785b907a618844388599090e0f621e9c4b9094e06142dc813f054a2de41e9859907b3150c82643d3915a22440e28884859f01542bd82cf10da04fc02a82a50756321c4338ad110d10b3e30d82cf030a12e425383d2859f0eac1be837f0d3504fe02a82a5030a21ac09f889f113619c41ec87e123c20df416782bb10250f661bf89b6859f0eb41d58621112a0df44098293827a120c1b98652827f12e425381850c5216e41d683ab00aa21ac31088950902167c1674055830a0a4c1ec80550a86226a02ac29307b2061409f87e117822254240842f054a19ac30680550b3e18e43ca87830bd10f661498487054a166425c84a7030a01542dc82cf875640f480b83ed20990a4e02a813f0fda2f0402a8185113e0a94456847d115a19cc1678891095e22d209fc36702aa04fc02a867a827f0eac043cc1b00db3fa47ee83eb1fe101562bd849100aa120c03682a5030a321c439888d110e141c1d7901280db124402a8483030a0f6464383a90756401c80f9039078e2fd443b40558922061402a847d13a61f841c0888707b2204c1d5889b0576254a02ac491066a01540c284b9004e129c00a83ab0fc2274c1c085bf05be421c424888707b23e4c81e82eb1d290156248813f00aa1d1c3c58ae90f220a94339818517ea216c4d9888c80ab1a7c38286ef054a19cc2478185073e0ea41d583ad08c611141188bf5075e0714803900d1ffe3ec43d487b910b60f842068331033e393c08a868103ea0e74273805500da0a4c043442f854a06141d483ad085d12be2a88612892312444548185112a0a941d58c8710fa0ebc2838715201112464548185112a0a94643887d075e141c80c4467880e325a217c5cb0b9a21721e9c5bf0c8d0a960c2889d0972129c4418c87054a16e445b83d311562f043f4848b004e00541d485e3020a10ba1e9c185110622740e2888e854b223c2bd88ab1106061444e81c5875611f41ec83af200d06160e281850af622ac1d483ab08b6321c441888f114a0f641db8ffb1862407c06683f91af90716152818508b621ec2bd88a11146321c28383d30756033444483d92072071480443d3830a116c43d8c870af622841d5888907b230c47448d04854b0a943d98843109a2a0c4224343815e3baa152c2a5030a1edc2bd87c107520eac3dc83b707b23fec80f83f720450bee15d898e854b067c33981170b9612440c283ad190e15ec1528593088603b45cb87bf03720d841b186950d32192437f86070c360e743a8855d10dd0a96339899d033e045c2e583a907562f9c9008baf1b121e243c580ed00d61cf4382922907320d841b6836305f61f9c15287e5079616bc1e4846720110bee0bc81452292201a167c3a9075a172c4304185830a0b3c4148859116e1f243f184b9094e16ec1d686730686067c3f6844301da2e5c1b0836310e2051465642cf830a216445b87c90fc612e425385bb075a19cc0cf836d172e03b4221425f9de6391c12f8f3e830b) (ReplayFast.packedGroup 6 0x37ea212c425084e380a37cc90b1c451b0e37c86c314a51be62a38e988ddf0f9c1f2853308ed1b6e0cc856f21391b5e3358a508d9706741b391bb22ad0b8e0ce836f05c600da34fc5871a7105b60b6909c8d3701941e14681895a129428e451b894a146a33fc27f222116fe25685be8cb707fc32d467b8abe1caa32dc3cd17ca1df212bc2910abe095a329c00d15f118f627788a68c4313bc28e461d8a0e142c49d44c9833e188215fc38f0c36104a004c4d7057d00162bb84c90c6614a42d38775000a1b64004461382c206bc0d481ab0c2618741488e2d1d920bac75e463987fa3d5a316c2f51b8d188608b8b968c3b06bc0d481ad1df238ec1758f068c2706bc0d4860b9e82391c1758f288c1337146d982eb1b21181e1f3878e8be305cc3c74075832201d2032c06518a117a60a88625244e10741ad45e3813614dc12545d387d214cc325401d8aa20aec00e45c99cfe0bb472b42bf8436440212bc257057e3f5a1a7c34f070d06963398fd0811b02340d245c78cc618122e1c0f7022e267c1ca45af89de06ac26a85f10afe14d41d3441389e22d021f0c41307c1002e0058bca8b43002c365433d80160cf22cfc00b0c39052e005814a8b33002c576457b801647ca2b7c00b23e115b600585d28acf002c8da44938016124a27fc00b09fd1586005896a8287002c0a1401b8016006a2a6c00b159113ce005922489d3002c86c44e78016436a265c00b1b0912f6005856e8977002c42a44b7801646ba254c00b1a8d127e0059104892b002c878448580164352233c00b21d5111600590968813002c83f43d5801642021d4c00b0b8500a60058028874f002c25e439f85460a244b0439784d209ac6bd433b8a9a391219ac03b0aee0e7a183d0a5070d0c0e0c88668858f0dd4233401580f20052158c5530ad907e61b088ca83ef07dc0fc42998c32191207ec03f01f90a5e26a84e8830319cc4ce4135826a060212dc149081108d661a86da845b134c11a41d1811e11120dec00b051e05848ae416b833e05aa0c0c531030104e633781388317081c1ea412d8b060b1a08ac2071599017e279805e806f067409640258ce63e1a010c115004a127c40e818b006e008425b83e718363d2a0c5c2b702c104fe0bd90690f1d00de09f81af035a00dc8a58a7d100a0db442041679a82096c693413f835206b41b28363050e1ff2012c167035e1f4c0d6803722961f6c0c58025027e05841168a7d0f9904fe0d781a9035a3bec09f8e3c831706bc0d680372296059c3ed83630fa5009601280130205059e53e8167101a06bc0d68037229620140b090e3102e120c3914167835e06b401b914b0996247424a413f85d236ba095c2b102c100de01b811582c206a40d682b1124500de0d781ad14fa209c01b84e706ee0d5c0a287cc806f00dc53e882703a2045425d84a90ffa16ec0de8166822b06a40d5832910021ff43d6811506e206f48f7819f027e062c0b386ff05d217fc34c812b0449074653e88270cde00dc0b081af03561a4427e87ad033e0a5c6148801103a154c15b91d703a2159c7578bdd1e521bec31683030ea10a5e53e87fd097606bc0d484a90dad062e0b081a9035606b40c58e4883a305840d581ad10363cc20b3c161035606b40b341bd827e05840d781a9035606b482e82eb031738f41488e2e82cf3d3476982911e2504fe0b081af035606b477d8f2b05223afa01bc1a9035a0a1c0b08167056a00dc25d84a9096e12c4413880509ce19bc5f083970e061bec09f819f0f25059e01b87f90fde1fd438b809f035202bc3e5819d02cd04fe0b081af035606b47588ef51e56074414c829706762004918818b0b8a0c1a01bc0370ff2158443181af035a0d5c0a287eb02c2074415a81ab1d620dbc42b4037835e06b41ab8145006e04fc1b887d2827f0ddc01bc161027e00dc0e88a7d0fdd04fe0d781ad06ae05142b0813f02c206a4400885f0fe61f5c15a88970cb500de0d581a9066a04fc0d781ad06b2181c1ab81451d523afc717828702c242d440b87cd090a067432d83a90c1600dc17584d1037a0e9a2b0c1af035606b41ac83570cba29122aecb95070514fe2a88a7e89cf0da440244cb89961f341b3880489970d941b987da89732c2423144b588c20cca257c1a9095206ac258851d0923180c11044138e6e1e420b0c651092205843fd88390a8e0aec20981af035224740b98dc31ca23cb4174882a892305843fd81a9035a09e2209c49102c21fec0d481ad124612bc1298412895f06a40d684a78c1239f224ac1a9035a12542538d2b04ae38f2253c25304d2351224ac1a9035a473a248c1610ff60db441542e38d461bf41ca41618922058424a882f05c61f441c084a710560d8c0d781a91fe639e41758f7e894f12440b082e30fa20e042538833107212ec01284af08b636a40768f5e895f118422d883d0f6220c441a85070371129e23e8da9106d0b8e41582e301e61ec2171c161092a0b8c4174495835e06b41be914a87e7451419342e390560dbc0ce88390cea0e6438186a722ae04ec3f88155004a008425b801307f20fcc1f381031bf10586248883f094e1f441bb882b092a1c0c37d86a70de212bc41b813f105e0e1c85c816101da0bb417144af827a121437187b082c30ddc0ce813b02c2027c38b44a7815e257a248c491097612a45d84495a3de))) (q (q (ReplayFast.packedGroup 6 0x1b4e2518c0684db0894136839f04a2034c14781610aae0a8c32f81df03c2030402086d1070a0e3437980ab014a124a368c00b180117d6300859084db030413680ce8ae317d4334451f886e10d480a449d8332118c196812501ce110a248c5511a050ace1478161072609341ea90b684df1b240b787a684db08940ee8229072601048c581d104ab0cbc0e4c5fb0cd101061288041056609b40e484d721f643dc007849d0ae2092c12385350a3e0e3c85041c984da010412882b304aa127413780450392128c8fb824a84df09b41598d6b04de0956136804104a20acc24882551ad5124611b84a321ed09b6020825105660434128804105661244368826d0dba1e4436990268dbb094402082b32221124602082b3176e09b4159902700ce009a136c04104a20acc248826d0da301140e48039124d09b6248804104a20acc813826d018243dc343c039055d124602082b3204e2edc02082510566444413642b384a21b44159849d0bc61a1c248426f84da1b4c3c8426d84de09b46bd8c65079a3632368c2b30e2e0acc02082191dd51a1e159871704da09bc15980410436083410c8d7b1b1a1b741e68c6485670104128910f09461e4c5cf82b30da1095612a80cd0d0d095612a826f1e4a3c641e680cd19650ace1288041221e128c3c98b9f09ae083410c87ad0f5e1ea43c4868705661eaa3d6c25504de2ffc3d6479384a2010488780391b9a0e4c26b84a3094201240108927231603040e7820d041e07740ef8c07005205243d987b70f26009a3dbc2510082443c25180392316301c0a480c10726135c3b787b7033203843c5835a8f6f3e9c7d2855f16062c9424c89148f670104024802104a2443c01c8dcd124e077c014820f0f6609bc1288041221e128c01c918b180e05240608dcd0726135c02480210ebe2cec1ea81988f670944020910f094600e48c58c07009200846e6892703be00a40a480c10726202c53b91368ac3316c6ae83c91abd024e0c6856101251a1e3d587a90d0e0f343d947b587aa31aa3afc75f1d3e33e41e38cfe838b323c3da81c5195d1ed61e383c919611b4e34382711ade0f346b446878da63fd22b6c56d0c09009e01386871fa91ece12c8f0e8f63363c0ba47af9e1e09647fa47ad84aa09bc7558f2519660acc78c47ab99d6096465547a99e1209647ee479199d609c462e46dd84de09b46328d8d1a7a35ec159ca1505661b723c4cea904b23b423adc5d70c091c5e38b826f04da359238bcd5b04e23e9a253c09107ce02cc25590f30595124664e82710b2d0b2e0e7807303321024649406d8072443a020c717008201b412880c1019a0b2c157803901a6129c3ad826f1ce612443c8475b894e1c5c128806d01820b2c157803901a6033402084911929129e38b825100da030416582af080a034c32f80cd0082409c11282210bfe191c405878885971c5c06680410596129c6458e7307921ea2253c2cb0e2e010413784a709be39ba253c0cd19290b2e02084a7204e08541658e62894f1c5c066806d0182129c02083930596322c73e8e7b0412157c4f181df09ce1d6c01784c10f53019c73a42cb8e2e01b481381df0f5202ac16547a9894e1c5c03683930182139c047802104a202cc2b781788923124450b47939b4e06623c5c65d0c091d2e1ba83731315129e0208793094d12f606083930156051457a91e9097a41541ea874a8eb701046cf826f1b2d1c5e02091aa87bb0f2c3ad42cb8576099e1b98986808301b4128826704a609ac1348d711e22023c16580c107ba0abc7cc803901a6285c248865f0042010403c856109260d6a1eec2cb04d6099c26f8fa6859709ac13382cb1da201b47fa828f1fba1ea450a8cea8597099c1358ff504d235c4165878b1fb90b2e135826704a63c4403682691ae209447ee82cb19d60a847fa820507260f742ccc0470b310f766f9871707ba0ba47d38f810616161416d82dd06a229da1eec60f022a10b47f183dd1fd91666273808d20a90b2e15182a11fea131c04783930082016c2cc84e701ce37cc7f68fdd085a0b2c7d347178e2e37ca3d4c26b04ce09a40668d708f4f04940cc46879fc20f34671400797e6001c34347959f520bd46ec477585762c6a2fcc2bb139911ee2b6849e80db1e54036847b04a246ac3ba825504de390c5dc8757173e12ac25185350bf214623cac06d0f2a1dd41378c95209d1dd603682511cfa096471e85e30eea39da3cac06d019a46aa3c9c25504de390a22ac45507811e4673d83cd19151b7602784e1041200cc26286dc80db0944133825304d63c442f1806c8f170f340668cea8f1339dc73e877587da39ca369c3cd1fb911ee23d8e6304d63e9a19dc6d306751d460a28176830b02e416d811b03091c4e2a8871281df03bc518474b81c204920c2c185064a13ac28c46d385ea1b4a3a3c47f24163cfa3a2c58905b911c6238853307d11cde23783028e6b0d54126472b86aa093a393c645071e0e1a379cfe506b1172637985c91b2d1c76121814d23960ab237cc27f0edd0b2e73e82cb05d23e0418586f8859700f41d987090db21be417f830b05963e0238bcff9136a10dc30746f9880e3fd410990791fc63f741e386f91cfa033413a8d711e9609a410289a48df3084c5d984a123091a4e1768bfa804710dc3a286930045109e021909c884b1be42128e1d0862) (ReplayFast.packedGroup 6 0xe4c022804104a2034c493918b03c207740ef81d10466146460384d506960964036866884a70114129847f008209443018221039e01cc38b81d10eae4282129c47f008a09441198b9f21ce3a0c129826b1e3232a4790447f808a01041e2c4d722290e5e15182208577187c311833c84e3300424f41c78cba14e203ec397079201f41cb83c912ce09ac6c040618ac209c47da868b19b9016e0228251043a087c23f40458f6e018402d8045057601740e38d6a8577018402d825121a504ae5308c4280b71edc02d846100c20f14095804104a2032c5a682bb09b21eb432243c584a201141e28510857701ec1c68385028605dc1c7890482ff13dc30285d703e5024e052857a80b7024c34880610f6e01e403d825100c201ac022804106c205fc02d87470f722d3415d84a509b214f40658d67021e066436d81c30a95024e020804504a21edc03090bd0a22104c0d680d3065e0e4404980cb0b451ee65ba82711821104e29a84128f6f033403045398a72176a3d9c409065d1ebe3128e9c8e2f1c5c78282531cdd1c5e1358e368dbb022c05945dd82920664070835e8b47066418a866888270d3412443df8b0e44d21e3c197019d09a660988c5123507ae82a81ea838b0ae4045815280c3018402281c5209e0f1c13483911b1e3b1c62387ad0e2d09a6022904f038a0f1c76380610722363c0208251070a311c62983c300ce17742fc866880fb09a487c4061808a0714827807d078e033c0cb80610f5a104a1e2c5e30f1d01f602289bf209e071403e8d8f008209441e38385071a0e3c34d84a123b61d4203ec045044a499403e41c580820f7c0248251232e094402083c507be2d2c022904f0092168c84384a3173e07142508da705710f7e02289bf044a413c03386dc878b011482787af009206a4022804104a20f7c1c2838d210e051405284a109462e7c0e28065019215ec1e247af808a26fc0208251044a073c03987af0dc20e141c6814505711ebe022904f137e089493286dc8f5b18643d2cb170f1d17e632e8349064d171e89e8c9286f31bbc3c74059a472016215cc0c90331016e15d8e6880b33a842558c92808b01143d6805d00b20a3c0b0804104a2409c8c58f950cbe00e406985590aae016c5db87a509960ae42fc85c700162dac1bc82c08f5b016402290271f2a016403381c48f57176c33445f9870a0b4c37944bb9ce239541768d94878f17e418ec7ab155e0f3447c42b380ca0f020e3ca4104e209ac159407d9aa61ebc62b405980b20cc40e3804504a2030418e8059019e017414781610726010415187ad031a0c5c08d87b3204e47dc5db8c990976354c1cb83ad078e01f23d9c25100820e4c02280c1063a016406787ad038e47dc64c87b28f5b47a43dd41c780b2071c198c40b0f1d071e022805904a20304067833100ba0e4c02082a3227e456c2558d53072e409c8fb8b63078e32641268043075a0d1403ec78705710166022831d072601040b880ab038e016403e41c7811e0944022831d01560a3c0b08393018201040b8819907aa1eb41578039038e409c63586dc8f5b011418e80ab011e0a3c0b08393018201040b881990812074482a87ac8e1f151c38747919cde1e446f3431d808a094406080410f6e1ee418e91f719321ef415185790f491ef61478161055e1564368431d8f720944022831d01820e4c020833123ee32643d9819906961eee896878e8f730304067831d8f6e09441478161008207448fa87b9063a175c2bc8cbb0da3155c368431d8f6e09448fa87b90082074402280c10726034c481838306960c740cc47b980820744128804501820e4c3d682af0656171a3dbc251071a01023d9c0d312060c7618e866886630944481833122b611fa3d7c5f9079633341358d2e8bf309c43af45c78ab2171a15cc2b90bf11eb689e81f085670acc69647ab9ae635e41e58c5e8a3f147c82647758866109224ec425086e411222bc4b304990ace69783c71a6509b61a681c884b3116c24e406d88c6115c0cc404584a209b415980450182462c03680ce838b071412c875e808b011410782ab0072421a2e3c28f02c2034c2ab800b0b8d1b4e1068f948d0f188c1d3454b9a861dd41768f7b04e2355a159c26d00820944060854b05661a1c1bf80cf0da64452343c25104da03042a586870092033a343c25104da03042a59087019e094401c8b508567094413680c10566152e022820f0d0e421a159c0c1008209441c6838504860914136828f02c20e4c067804900da2d2c0b982b3124e08340ef802901ce110c8af84e30a951ea62c387a781ce44d23bacd1d04e2379a2a5c7750ebe152c15d8b348f271e4c21984351f6d1e4e7d884371f991e262188de28e2f104c1e145f58bea37fc63d83c91c1517d62fa83cd078e31ca2facc71079637da2edc5dd0bb60e9a23cc59f029611e2249c5330cd109b638b826d08fd0e5e1cb916e84db09b43c4879300f2030414781610726010412882130652268c49386630cbe00e42ac855709960664249801f048604941c282d9001611442c84493851e05841288213124e00e4265865f0cc6030403c807b07260ea424980e70be91e4e1478161008209447ca918b03c207745d9865f0072132c2e385850b5642ba3c8c2e91ef51e26136825101a6249c0f081dd176611fc38bc0cd04d91b7619c826b0ebd)) (q (ReplayFast.packedGroup 6 0x3ec41f88fac902f3ed47d883fd1ab920562c3841a901b3dcc73282eb1f6d1c2e024912087cb142c53c432d8e1626ba00bc0950f7a0f9400b832c90170fac7b0432580ce0c9227ac12105b90a5614a8198864b2bdc1df8c6b09ea0c923cac60f190904b60968f32807b00cc01e8c6c8eeb067c8eb443f80a210fa3adc7951cc51cd609082de8b930dc41b7898a829b0534311436986d20ddc1b38b0e8297052c3de427b8a8e09ea1a3c30d068e06620a6c01f029a06620fcc1f90b9109ee051827a80bb033402e46378c863d42303c69d016e249a24ec17103310c7e1c88121063d071e33181c6884b12848b442db85be204461942b595ba0af415a88f4825b183c72340239b6e3d0c7a680231e5501768fb805d0ff20f9c8cc83a48173127421284350ee9017630392370c720174195863680bb181c49091f7101a032c31c805d07220b6c2eb845f025a1cd405c92270c3e1e3a39ac60103ae06341bc42db88c60ccc16d46078e6a47dc30347358e6a0cac8fb880b0c711cd631c91f700ba20343ad833310121cd23adc2db0eb6118a39ac391019602dc34e8735124e0c4411f42dba1660e4409182db04612036230880c902719943024735816e072439a82ac901b18e419991f7101718dc303d1850946181a31bc809016e1a7431b918a901326ec1444737934a29542848a528b2b2e2410285948c130a24304828c829b0c9c0a680b88c3f124c1f1458f833e015214ac73705290b6e2c7823e81cb0394070861f05b5201e7238db505ea3d02402c0f10ee227142848ad28ee314343b8480389260fa231cc8031a9a18e47a9480390060fdc1fc8d5490073da41fd8d508ffb09e41a282768fdb304c48d42cd859a1ff43f645c18b0a17022bfce471b6a0ba4794452f902215fa249c52f09251d263418748900302dc8c5869c8fcf14bc29981c88c1308e41c345718fce0b7a298c5350a6215c219dc33b0c111ffe3a987ee8e6b14d439a47fd859a3114219904a8ff7195c8e247ab87221eaa27ccbe309f11d263a486688fdf1fbc15e892a8ff312ac251851c8feb426c8c547338e6629c227cc4f9163e494228dc4ad0a351fce15b89c286d325ec1b489948c3b18744cd850d12710abe26582ae8fdf24ac15a895a8fdb406c21a90128fd7008c722425d8cc60c9a002c2e70009020612e80808f83151c46f474786da1d1a02cc2a100b11ed64d087b4804700f4011429380720a4a2d0c4a30b411c7633a87ea8e2f00e4491454580721512274c65109d112a632884a884f700e413d458d8b1a1f02061c0c30e3903f601c80fc895f073c38b4323895e0c8a3f5c50b162513fe0d784fe816f00e405b47e985de0bc46f440eb8b0a03aa08ec11d08c51c2633b87090765093e14487e7049d1e76025879c8eeb10a43ba90108fcf0a241a2828c8b1f163c72090cc8f2f166c09c86551651159e3cb85668fcb09f44b147e387da3f023f0c07317b607f45ac47df80061f7c1fb83f917091f7e62583fb17011f6e5f683fb16e11f66608800307f62dd23ebc1490571074e02784e103a51f566418ad48fa7052425b45d985b2176416d479f8cde1e7c88447d18cd6166c2f347cd812e093a24ed045093a454c21247cb92ca0ddc56b47c993760a2a14ac0e705291f1e1018e9a8f8b2e6414447858f0a28d219dc0ed067510460cf833986e210420fbc1f71c8e32240fe8e2c81d7160c07542cf867217d4177802683ef0b3c0fb820319351f061a482da8f7b02641f247bb814a02ac01447b9815615ba3dbc38d23d20e12160ca2b058229323d0c19d073911961b384648f0b0ddc4a0475794ae0ddc4a2474786e20dbc4a8455d8aba0e3238bc07322791b6e3a883848d3743cc3c745c3833e170a348cfdb19c20804765468b804205ec0be80430add11d60a584748d0f0db41ba89728c470e4420480290332039419345b98afe16e230fc38f033117b6010800b0c8d042e023810a8b77070c19345a38a6a19a22cbd13323061a6a2b0c5610b2d11560328455033115ee3c58ca116bd15861fa90648a973f7467583cd1fe914f61e68cc08a733d2465b82011d6114463d0803912aa44a227bc37314b509ce7248f49040e32da132c00316aa0f345f5426180722f0c1318bec82cf00e4132816704e6098471c41678072059a13bc0390f0a39246a582771e950d7e2ea812484bf00e412f40d389e6033a02bc43519e901162ed832680830184110403989ee015c29c804506be094401c839301a60874288804123ee3264850453981a63bac1af44f7808a015c290424d812e093223fc1c30331034e1af80c10726015c12880450082148401c82af01a6462a01cc039142d0d7e02b89be8697135c87b43318ce217b2180c69f088509ae73688bd01f223ba12cc4d50c862cfa129c35f0c3e1a1a046c4d50afe16ea03ec7870602068c8be878706020f240d1406d9baa4454110406189de324a02dc0470119015e022806d00ae016c10b833080b701b4775805780da016c020825100da01842888413008a0f1c62b8253209e180c850822100ae01f2129c2510a2201141198ea1019d0186036804504a2135c10e83c700c214543c7874921d24282030c04504a2087426b8c41209e1464276806080db0334022804104a2094c1c9806d0a2e180c88a82210e2e034e0e8808f12de4282036c2530182) (ReplayFast.packedGroup 6 0x110c05e80bf08da06fc01480e9064d046653089130232242204ac0950f93363c0bb46bd807222da182c039016e299c49383048cbb0b2443089828cb7124c5ae446d8cba0c3c8a287e4812b025432687c908371a1c40c4095812a105e1c682b38706186c3224095812a17ec6c781c104fa3bac22f80cf056602f420d8378812b033c05e84631b1e1e3c1bc80950d06105c236441d865e0e0c1c685f90c89106e10681a9083a106c3d7865b18020e1a289c6bd0a25146e2fe851a92072b9c2a18aea8a37146c9254365949a2c2c1b28844916b00e416781ec911f212c595888e8bcf00e4077442f8caa179a08ac6c3085e045473e4845963616fc45a47c5817a1f121b3c36706de211247cca95249523de0278cd091eb083413f82a88e573d4c809855f2029162e6e0858b18d1025e04b83030a6a1caa30ec61d125e2624284898691df06440c783de91bf02e403e8acf15c62af4542849715b1232e28385ea90f72cb454f887a8083010411448c59b56253245ec36f1455227649789db13c62aec44e89a4916f0c14533411599d63fd408a8fe286ab0c0c1aa85a2916b2dec58a43df81ce0f7a456c4930ab522ae7d883ab1bc52076322881d0c991f1e2a891be8b7f29342a38b1a87bf1e9c40883de88af12842df416782ce07e43e343b5812e0d4422b8734852736a432481f9076a02e414944f5824213d2167c98f059e03ba0e9c1d31fb9140665b8eb1009e3d0c65b85011e911e161a882d88e8f3db468981fd1dd9074e7ed8ce11d96074c78446878e8e1a1a1dec03907791d168af814f04491a1e343878489eb13d440887448e6f0a6434f43e59a621cdc76683e4915304cc453c56119391f1e5138a29145a288c24b8a0e860f489c1834205840a1f1a452ca8b056e2bea451cf8d1d1a0bac81748a1946225045138a0f01e2154c283819d00a9227e4f1854313cd0cd67f98e791bde0cd47bf414d8722053244ec19d0039226e25b80ce8c1f3d5c3078e50800b3ab475c8ebb000a3a9a0e5c0490395225e1008f6e912b0d941ba89d890c7218c52344a9895208240ff8ca291270fdc1f68e109123107489a811b11ed21fe106887e8d0f0dcc343487fa0c20cea3a2c87f0e891c8e5148a0f145e1c8c51240079c96001c6dc488f911e3d4a3cac79519711fae30787eb1ca5223e3078e4c820705bc08147e98fd2110a446c2011d69222e62c82011a6d1fae30787eb1b2110a62148fae91133edc1758f72910f446c1c347c78f8e3432084c0470211221625781f290273ca479882e51b69196e33484fb0b3d074e0fe81d282db06440b645a18066196a157d1cd0eb5098e32882ae800b098c0024059831e0162238c6510b41026604c84708b2f13b42cb41858b0a0612253c1ab094d166691c8598897b029425e41d38abe074a2bdc8130af51a6e0b8869a859706ac16545d38122174a441c75b1716415a440c56f02f503fe08080ff00511fa60bc8141028e1082149c96914562b9c572867505250f865128a2d145628bc1f08a228eb71d6c3f48e7105e6365216cc12105b11abe194822505461aba2c5c2011b45112e2c6844b0b8d15366348dc1079636ea16bc2d7070d130e0ef854c889f12e4197422d8b1608b474584c31d0d0a56228844f05290d2618783490cd121fe1c782d890fb08ec0de434f870e0e3c1a7487b9636142458e449b893605d243bc40911ed21ce0b082b710fd1f5e1c787d690e30894199486f81ba49921a7c199069e19a2062cb3b018a0f02436c45f065d21ae5998f66895334340fe8ee881bb12a403384a101b921a622d8f5e837b06f4154454d85461532102c209040a3242433cb27056e2a82431c209040a3232430ca9921862c6a1acc10703f20d64567485f8cea1cea069cd8f01a605d2058c0df08d902a605480b100511f3e3e7885d81b2036c15c436795860d9c4b24363950a0d8c54948599b5e37ac6f88c6f14ea3692254c06709522cdc154484f8096213a1abc10502660d5c05c45db8bb6216242dc1dd0449216637a911f01b20c9a42bc755008a0cba42ac1cf00e5034e07f810101a521367a38ecf19ce3f647868a751fdd212e7268f67040e32f21a9c30d061e0d4c181819890930e3c099455b8ab619a2422c36312f1210e22f83329083003c929455b895e156a1a9c19906a61cd241fc409064d20f64b4848315c9205630c83b48eaf01dc3ba458b845a1344263901a87c311f41f0448ba40a282a200c489090e24f21accad7091625921abc6ab08020d641ab858b1c81106e20d88111029039607282dc8a6714cc87346379a022a9480283cb2035155631b85548c4b497c31284008e972e7c38b464788ce191a18ec75f063a0ff41fd8b06877f0e3c913861e83ab0efc1e084ab03a9123e22f83c0885f1d2c3ab440d891e1034217483987ee3cea236c44f08d920de04883ea906b439c1f54833a1ce30b2418d251051520be211913509c520ae32183ac904f209c8ef45278a4e3f4c31a8fca8f97124c86f44f9889a0f4204dc09b09f117262e487ca8f131e4c6ed87891bd120a66ea910e8b4749742d18c06891f3ecc2478cd2904f0dd41b689d0902f205c41383f907f63f2a413cd6507ee358240ec61b070520666b68d691fba0ff47ec47e385ce0bcc6e343eb87d620641fb87e287d73ed47e583eb1f89206e91383869033)))) (q (q (q (ReplayFast.packedGroup 6 0x45620b809b800e1f3c08a8d1905160a3437a809b0f1d045602c80070f9e363c08a8225223e037c66485fb060e200c3c7411580b2001c3298cc9065208341448eeb17321abc12a40ef8a7a3d5a02cc05901de3b1c6c781990466071a02cc0ef000e016408a804b210e033c25181c796ba1e3a08ac0ef044a033c197831301ff196c3c740d38a6a092a02cc0ef1b1e001c07f828d1a32070402c817b020d01664af80d305161bd404d895f1d8e0cbc91085db00b2090445440ff800e03fc083832f06f6140c42081c7041a1e7425c40ff81de001c0e3820d0382363c7638199017a257c05f80ff223e037c37a827d017a257c7638d8f0dde045419741c781de363c7638199017e3bac11282890f8a2b6c3348313088d06de24684811309059e533850714d104560e3832681df03bc0108007008e03243e7816d033202943d940ef800e02560b987ce80570f4407981e6800f001c3018007043600d4015828d1d8e363c3d881991dd608cc5ae80950c9a1a1c6a58f4b07ea3d1204ac28d0bce079c1e8809501e626d468f83f51bd901660108646805703240038233022a2a5401a821504360cbc01580ef173e0164493865f0d6a06da077ca95046600ac19780c91f2a1c5c41d835303f22efc07788a0805703246038c390e6a1c5c0fc80ef005504560648007043600d414380ad014e08cc54a8021042a0cbc20482b9022a1f5c1a884b716121d141a041158f9a1cd412e8926806b04540b380351b1e05dc1594167806a363c08a81770719045600380350436202201ac007006a08542cb860306462a54119832f21ce0d040b38463024604520b3c45b02ce300414c80c90601059e1c2838d2322110c05580a50f761b7c20480e70bf2030475086f2826b19b490c4035806a001a08acb0903860ae201ac0a7015a0c8c301832f081208541408f95015e04541c380c9006a0fca08ac0a7015a10241408215043617e412d84b709e60d041a38b090e8903a615f83c281171b5c32a840e80fb13c487440698616039202cc30d076a066201ac30d02420b6c169847e805703c45078a271462237428385530b1d001e01a80c900d208940d581f500ce04d4015832900b21184116800703be1eec0738121017201f45738acf05f628aa003c22d02aa032427a808b116a07e4570898f0f2a1fac003408b814a02ac24e83d502cd01660338059011619343438027022a1b0c4da408b871a017c3224059a3ea019c06484f503e6016422384ad03f20f6c23085e70e2e117c16782930f4e0d64447402b826a00d4034822503560cbc37081e30572022c3dc832f10b60894830806703ea02cc01580e910fe2b844c788a115a6151c307413580d2089401a81350652178405380ad015e094403380c9035601a40fa846108be17ec26d822d02ce077c0f084e9096e1d2423c827101ce068c09080b903f2041441e833483470a0416b416789ea0f7c46f4135806a01a411280c903560cbc0f184b701ce0894033832f0dc20c4c22c844308c5017e32f81d1231501661c191f5071a186c223403580d2017c13b82251a3200d46c780cf1dd6019c05a80bd026a0ca402c85c708c2117c1bc862502cd04d60e7906103f203a40d180f080bf3bac02f8069044a0c2c2c68d8f0b8d017e09a832900be363c0348225019e01640bb855c826b017c03480351d8e08940e7832f10b60c4c0678067016a03a443f80f1034609e420981350cd1068e5078a310d9e289a074c0390bce068c46d878714de13043e1405f8f9201a426d8289044a06ac074832900be078411e8239054611ec1c3405f9b1e017c144826d070e1eb40e440e980d20a241128adb00d20894197885b0512074c26d81ab04820d3407441d3a4a21e3a04ac03901de0dbc1e8406983a6108c11b8095009208340d481f50192107c0349087094612942198b9f180e023c493865f016e1404343814523d20d6c2049162886712942118f9508661404343845b0fd110ce252803908661a1c5249175177d10ce01c80ef03ce128c42c80f307a205e4834808687a300e44624069812a09fc057841f0192074c2118237041a07d4034850102661aac2e4898f08b60f441804069812a032447a80a703a6012410681a908b61184221832f013a1a7c0738409096e0ae4034846f16bd107e11b864c83a708dc04a8049041a07d40e9908709461294873846d02f21d0c0a08145083e02e4521843288db1934343808688670c1428041d38c9a032410681f5015e09fc47a8357109a074c570850083a721640e984330cba2d0c3f6854b0c62157c7fb445d8e6a0c9a11bc237012a44542528283009208340d480c908ba110c073838d0f6e0e1405283d50812108407291910f5e102c2f1445d812a08dc88a84a509420a0c024820d035203241b0838d0f6e02941ea87a701720c146d3898f108908de04a9115094a128c1418049041a06a48a28c01124e08dc2368443019216ec22e87368b770cbc3d5818d0b751eae15c830d081202942ae446d812a03241068c01124e445425282830092465c32282b908aa186c236836581721af44c7836488db11443d340e983921eac19740958c720254074864d0352034c106878f081611b434385e31ada074a236d09b0515079e01c81e681d3363c0bb80e8883b1f941c640e9812a3b1c6c7820d03521184067832f083a) (ReplayFast.packedGroup 6 0x1cc23085f3150e13940f980c702e20a24297855b088a0d3444883370c4d031e25b80c703b50ece56d822686cb0cbc42d8332868f001c1954337835a489c92884748647030413142e7818213a2157c4d7068d099623390a2846b1184290422f9c0638a41fb8e22840f081c3bd419182fa0972046c5fd011905ce2208107006a1cba09cc3f7101502c62fe85bc804f089c43780268113172c09c40098cc206440238009210a11dc87a817324fe0fbc05886491092021a004c17324fe000c004805d04320222004c0b1006a027c0b9927f0e0e0214004823504ca08bc31a8b5516ae0fcc5a942658e0e01cc1c7839317de0c045eb803905220cdc0578a12846b05cc191927e845f002411780b1006a027c0b9927f0e0e021403983930c6a08d45ec8bc500720a440578a20846b18d40018431099e00cc173857706ca1de438883b307ea2f6c10d8264801305cc93f83ef000602c40398c2516b62f7c60e84310b42307c0048c02845f08d401a817324fe0fbc3838003045e30741fb8c20845f0e3c13080af077505ce0b98391065e2d840d88073039e180c663417382e606c400180b1071e0e4402382af045e1adc3b291e7182a300c6058993181905ce0b980b10cc21c9a1f7c09f010a0a0c1f743f587260fcc5eb82e711490fce039838f07260a4419b8a968647000c191800918190f8e19b8a80864701cc5f4870717a20a446248a1516ca017410c8c0c846b07d411a84dd00ba1f8211ac1f500ba08d2058c32307c62d2c0d484410bfa02c42de43e386461be45a583e3175a0e448368073071e0e4c6018bf1181e30445e38b9b17b50f8e191916b00e6073c924822686470fd41f18b6107e6303c5d4807316b22f6c191800287eb0f8c02e43f387c617f429043e380e6073c1f19249043e08821f1d24907c50fbe92e819102e615721f1ce3500e50f7e2938fa91f4618c47d343d184760a8c3318397037e159a1e2c83f064e02b4763424d8d263ca20bacc07049a05d2081caf11912399c21f8e7081b7036c08143b591ee3b0a1ceccdf05d633121c0c00704510d9626785a681cb1624072435f86be3a04496435f81e6286a1acc89507750d4e2fd846286a315d42d243478422188219ec03904061d8a19ac4d50a590cb621e91388647134c01c83cd0f450c1e10b805c86033e247cd83f71f2d0bee10c805c85b7084c02e42cf8432001a118d0cd04621762158c669075a1aa4242429f88e6097e3f1862b1bd105ee1fd8c2082e3083c146414f899618fa058c64d0c96115c26c846680eb319c4498dfd07e237e201ac0b1006a273c8dc864b0e8601d41f580b102f2192c30a818f2372273c3268c270c02053c14f832e829f193430080b102fa05e40a080210f7603340c7806701330cbc00d833280eb02643e58176806b053c1bf8381016205ec0b880750572032406680a508aa097c1978333006a0c445a582590449097e230845f0c02180c600864505620ab440a836482f702c40bd414f8162053c0bdc69b02ed053e1c08075019a053c1bf8361016205ec12f8b4b242a08a44ed89a513c6154401c89b884bf01d4167417b878a05ec29087f90aaa1184603878904be29320bdc2db08c217f428b85150bee30043c48875093d053e058869b02ee01d40a7817b019a103416dc259059f4514167417b819211520a7c0b10d3605dc03a845f029e05ec02e840d0bfa17dc167c6450c321f2c1f5417b81621a6c0bb807508be053c1c0846102f617f428b85150bee30043c4849f0c26211a0bdc2db159602dc415414f829e2d7c321857a827f191416d86170c2a0cf203ac0b10cc2495c03a40b182f602c4871864b0ba6185c09f40b1870205cc31c80b70fbe0b3c0bd82fb20fa02c429d42fb859e05ec17d914510561aa41f142fb962e19a2167c17b088210f483e82bf962e19120bdc17b0702008465680af059d05ee1f582fb0be200840bd8047014a0cbc1c8840902d905ee010817b20c60afc06742fb87d6118430085030be2192433082fb02f61a2c6c742fb80b6042406c82b885b71e2c32242d7800e215411242d382a21ebc5828198859f363c15fc14300b903961a980e48567435c91391728563193464c8644853f47a422e4293827a11a2138c57906bd097612e88ba84db0af41ce425d84da252412e8945075e2e4c0838db884bb09741e8426d928a097449f826d1296045c230894f128e25c45fb8afc84bb067c136894b129a097449482bd0eea1bfc34c894504df045c558425d84da252c08b825d124e07744a281cf1286173c90f86ed0e7a38944a3426d84da117c4a7426d928a09b412e894d0ce2141c1e882bd1252249c0e781dd214e250a136c94d0a0e1d5a12ec94d04ba253c4a28507016e153c2c788ba84bb22ec22f894b022e11844a680b717260a7a0b6c0c902da0ae212dc43d020d095615b88c70561092e1f7852516f9090626884d31f6d068e0d1838c846f11243a7421f80ba087c116c0cd102d07e684d81e3819a1e3a0e8c669061e31fa0e3cdc1040e31a208ac70f065903fe188831303320264456409b8bca1d1a02cc6bf13fd005e5488a8d0a822a6a003c0590c06016419480070136045407f845f10a2005c3c740ff8136001c08a8059065217ec22f84610a0603fc137411580b2001c06486c908c2042204dc0070f9e026c08a864d0835)) (q (ReplayFast.packedGroup 6 0x79c69b91410cfe444475c85391d4e094431982f30a5216a42848ca483cf065c759820103cd072e0cb81f503f63acc10084d90396222c0f3c3fb1d7106f621181970faa07ec10d858b086e10b40a481bd03cd086e0fd819703ea012c8b581490856479c0f3c88d1ec906f62c18b44832f32e466083f7197905ee1fd888a8293330c44b8eba82530f243bd40fd9bd637cc1fb8dee810b08e415682a903be197c04287d306b903ee0cb863a81a3367c6c8855f1b390216010823901860d741428149037e00a4041c1df037902062ff844880e7103400b405384220d2a027c003059e089a026c4cd098e3db2019c2470b460a8c7cc400988d61efa001c04f17b6013c026800300e60e443ef809f0012034417d832f16c22d542f081f50065013e027809f001203440408283009a014c17d807303fe000c1c78391015e0cbc2f0803316ce19ec5ad4081809a013c04f800901a2014c17d808500e607fc00183910726179c3b7832f0bc200cc5ab8b4f05da2da2029c04f013e002406880850106014c141821d1805014e027804d09fa01cc0e78607019a089a027c393071e013c928824b0005013e02684fd00e6073c1c8804f0102014c112832a80a7013c93f8081009e01cc01c839107260cbc029808516de03ec148826d0512283a029c073009a138400180fd0d6619f4358908900d6020402781ff098a0e4c2f085950a1e158c30082890bce079c5d28073179a30f437b82f100a6310a027c04f0103013403981ff178e2dd412b8c10809f0bec1e3404d80060e8c026804f013e002416b404f853a0136094804d00060e3c1c9804f1062092a027c17b013e0024041808501a2086c040804e843b02045e3417b809a307c10e804d02f6000a094c04d000604a460f821d02f705ec5bb421d813e0024068821b180504a6039838f072604a404f8009248602140688261043a2fac5e98b4717f9087610d8bdb04362f1c039838f07260a445868bf08253000c1298c048107027c0048a4e810301cc148838f07262e445f882e507c5013e10d8bc6809b0b54041804f000601cc0e7838f072604a4068809f07f6087430381f504962ee492880fd17aa1ac4148908901021a3c026913318750876068809f00060e3c1c982928253013c094821b0fb104a6027821b05aa020c1b0800316922d2c141821d17220e4c0f3803900e60e4460a8bc716b210dc14881290d7a28441628461143d0b56041804f05aa0b5e068821b17b50b56001809f0fb5086e10d8c2a853b1f6c001429385124944125426d96e62db41758b8684a7087c1e3408380121f7a027c003009e027c602404f97d600e4039838f072602145c18bfd00122d240688bd305060a440418a128067013c01984c509c20f3428940fb81f60024068415f8cea1e820acc1591be634840af8e2083db02bc37a41eb874201441e4870882b7012413f920e82b3056c0ae81591b15056e6b8815b1fe1075e24589e6836f0c440f541ad8aa60a720d3c13b0d960ff43f841978c9e10ba0cac4670c95062e42e8c54830b19e41f68714829f06b40a7417f833e09b20b8c38f0bb904f60cb865a826f0024273412b97f2215a08cc36106ad044e26a8184822303242cc40db835612f2063c0211101028600487ce806f002c322402d8b66191200bd23f005a219c00b8899006e028424386108143031c016886723de1bfc3c180171132166c470819f08b60ce43a692010abe2c8201bc797018d00b601b897d006a22cc0638017113223840fa80db0c22046409586ff0e061a6437286a7247e03cc1b784c9135a16d42ce83d70226044419e802d194e0bdc34281a708b6028443c8676825700d4459801711c204aa08cc0351166005c47081190dfe04ae476923e823300e401a88b3018e005c44c88e10dca1e0c2f5923f01e60dbc4d685b505fa044c0c540db806a12244594037806a22cc00b88e1018e1cec91f4017818e005c23080350c2222cc24480f5006e041c3008de2806f005c01a88b308c2184424480c7247e217c14c8b23027a00dc06d86a10c9e1d04149845f1641036e0cf836f2376442a01ec1431b1d005e433801706e248fa00bc0170bfa00f401c81ed002e087c4be886703ea036c108923f102e0a0c7d38fa91f3a33441da85491741036e01e8017043e25f428b85150442036c0e78073043e033c6c780bd1926175c3a4878e81b7031c91f886710e600e40f6897d015e02b4053888305020e1c08c82530f5e04dc06d81b70dc61e442a189868233073c039844b06320b446268028807b180c00bc867018e00e40f6897d007a0ca491f837123de1bfc375860108be046416782190cca065c333838f032a01cc1e38415002e0d3c148827f179104664be803d247e219c0638371065219bc16b845f00d604aa063c8f1056e245201ec873007207b44be80c7038200f425584ad174e15b201ec03903da25f443980c70382219c91f8371007a089c08c85d7185211842e08604823301ac91f837108be19bc08c8171056e310c478417188be046403583710cde310c48a403d807207b44be8873018e06fc0e0845f10ce07d48af820f02e202bc141817f0ca63e9c2a185491f3a3e946688f9f007a0f720bfc1cf00e605fc2978ba682e3073c03980cf1b1e3b1c05f84f31926075c0bf82d5174d031e22f8229044601e403d81cf02fe) (ReplayFast.packedGroup 6 0x90c493865f028a0d6c09083a9019e001c1cb80ab1baa421a01ec361007a013c06e403d948600f41b080c301b6037606e836d06ea2baa06eca6b06e228aa06dc0c101b62bd40678121075100f601e8373117900f612e836d12d1009e0798161007a009a027c74f124d00f61b08085018200f41b4804f124e0aa423881970cbe15643a785ed01ba06f40e084e901d62ed408e83a881d723e41d940dd81f60cba027c1dd009e0b6c19786010005013e02781df03c20d84042803d06d20d9c1e1864d039623e4206404f86c2083c13a403d81820d0c057803d06ad009e07980c102c2079c079804f03be03740b0802700f60b6c10780eb0182230c0148275070e469c11c816481d7087c06081cb0c0a17444bb84e8804f03cc02780dd02c2009c77580eb0182145c27485d1042a077c0ee863d03c212dc09a86d1052504d604f8107034602143ad8ae7026a2402075c0c10a2e13a40ef81dd0c7a072c12b80eb096e068c14340eb9b1e221c146402781ba03cc013838103961cbc1144027820e03cc02781dd01ba03040e0820d09d2078c0e580eb02b6445401382c91f4d078e2e8860481d703040e084e90b0a16040df8ec71b1e03ac20e84c30515013e06e80f303c603041548927009e081c0de83290102000a103c27f019d078e20581e281bb03cc060816101ba079e057803d05ae05da06ec16101e6041c06080fb065e03740f381c109d212cc103820f0552102c13e8a5e840f3bac14181fba1ce297a0f3c5bd01f60cbc06081bd039e077c0c8822f0242230c25b83a91dd506f6060892703f60aa207dc0c1037a077449381970cc6156407d81e710b62e8c00341e780f201ec31140fb838206fc1678523107d0376060832f01f6070427484b301ba08ec13e827f1f4e438c1f4856081bb03040e084e9152a0cbc0f38f9501ba083c775840d0506438c1034191920203c424c8abc81f7030419788c301f60ab434183ea81f708f40fd80fb0502438c86f8a5e81f7318c1d240f381f60d8c554867511e62a140c8895901e6117c1cc419181f6064435e8363155223cc33a8161015e00f40bb845f01da0e662648aa686c706441b086bd150a0d8c1b7837112b22d0c057916515ea213c146419183220e644ac8035150a0dc4556439983220dbc542419191e6067c554918d0e021db40c88a19073223fc2a88aa287332aa433a88f30a862ab401a8959150a041c07980fd034e0df45494191832223cc0cf8aa9003a2a8a0c8c36d150903ee5558aa91532141c4798757013a2aa454c850711e61d5c07d81910a8606145a183930b8a46e41b086e6872709dc30c82fc832323cc5548a990a0e19d455185510eae067c2b281910ee6164c382839906c24124326863515590e462a3856881f703ec1c888f3150a13f45548675033e00d45518959020e15441b780f311da376400e870114321db41be8565034e2a4a1c8c21f000e17fc47c40fb91e62a1455691ef0e021db43818729043e2aa433a80fb1532117c5518aa70aa2045c8bd8545135a02d450c841512b103ee4798a85155a47bc37e87770dfe1e0c1b884fd155219d45558e3f0a8603ea09ac96915d62b144818134871f19b43cc42d785ae010c02380ce8603087c0038520835b0adc0d690ef02bd06568dc84fb032908be25d838f045e0ba4180438f85d618b2103cacf15fe2c7458a8b1916362c2c2e686730921069651c8207034a29a21a3c5930c99000e0018346836f000c0db408d800602321c0c0030701099600182648563000c15842cf80060b3a0b6c00302d90b4e00182d2800f000c0034095800602520e8c00303a1039600180e481ff000c07f438b80061e121aec00309e9042e001810a8083000c02042d980060b621a4c00306910a56001829486af000c24d434f80061cd21a5c0031005048600181208127000c049433d80061f9a19bc0030a610c7e00187a68633000c24e43038006124a17ec0030c3d08fe001823e85ef000c2dc4259800609620e2c00303890bce00186dc80c3000c03042b980060ae2178c00308f50bb6001905485cf000c21342e580061a7a032c00300c90b8600183ac85af000c48242d580060b82162c00316bd0a8e0018c9281cf000c073429d80064542149c003093d0a460018494850b000c84e4277800619a20ccc003033109b600187a884c302c411480b107b21dba12bc003054616ba0c4c9ab135e269c0c489b084a744d4125c0031022161a103c167149901362a68d911b763704634804d040d091e2a8917b08061c943b38739175615aa111cc6104c508761c5851104b9086e27b846504b90826265918a84030af43f941ff8946135c3a5827683fb000c850418b8006062a0cbc00f032d07ee56d8397043e088a0f6c4251745072600181c883cf0df404241cb8b6216ac17340858182194404241bd8182194451981dd063e08ec49383a907a1065e00f887c8323208c00b417b84ee0e2c0c8414980063d442578226809f08941138601009d026e001840503aa14cc22a8453060500160fa805d013600140a4820903fa3b6a0a4c00519ee07fc64f409b800a026c1fb84a8800b065c75980051eda0fdc7b34005832e3acc1008eb902f607ec0fa81490b1645ac0cb918904023acc0de91410cfe07b400285388293065c0fa81fb1d6606f43be870d0ec20f3410081cb0292))) (q (q (ReplayFast.packedGroup 6 0x135c086825f08e609f450b82ac815305840d884ef00c607c418b811b213e064c0d5805d029e02c407d857f05d200cc662820302e202a41af88b901f223420b8c05d019d02c60588106829f13bc0b081b100c607c418b909f029e08ba0b0c1b109de018c0f88317213e108c0b8822f02c222220b8c0632336064c0b2c4d50287451c26a814282c3053c2778a8f2246018c0f883170236048c84f816104a2110482b860b0afa0e741018af10792457c6af83f91145050e12b85ad02860ab20b0c0330882182a0a7c4ef00c607c408d909f0212205a0a6c32f027b205c87a83ea823f304c08380fc817b17dc05e41118db605f2080c2bb03f9006e192801a81f7378c6ed83f71bcd03a61b78dd8806703a407d869d051e181c40082a100ba02dc01c846108be0ef401e826d0a0a044405c8dcd0ea617cc170825d06aa00cc1a6817881f700e407d88c881d300e4400852107ca426c0c283331f9d00fe2bb803f10c9039607280e9117d03de13c83190e2d031e8f580210f7605f408080c680e31d647ab4001800201c401781b881d303d407c88fc81cb03d407b896481c30abc56d828881bb0a5c06e80e1080a0faa070c663043e033c069c13d0f1d02fe146828906f6074a05ec2770b3e0d2a034c5e3228614dc1278590803f06bc00f84a109aa16c42db84d9065e41841998069061e0c3403c807b029a01ec0d784f3176a0b44118846280d34184438401f803e45b407280c901a602fc00f828d051601a4300832f066606fc27f4069803e034c14580bd0b0a01a40a791d903a1034e0c7801f01a644c407090cd017a063c1bc40e18b0a063c00f80d322620b7c008803503260bca069c0bd0b0a01a400f80d30c9501a619180c100d1007e0b08585038606bc01a801f16960ae406680c9062e0384186811f063601b40fb834f096e04d405b80e9113a0a5c4c7401f82c218e43c7801f06fa02dc1a48816803f16140e190cd05be007c37741618b0a0b7492a91630fae05842d985b70b0a0b74008925506fa07341a281c30c860b7400c9163035e08fc197820922322214110880082c3161416e801124aa0df40e6801f06fe0acc8b1906d0386190c0d782b90ffa17bc03a83e9101e128c1584149895e07ba0a1c28f02c2132a09ac64304ed021e741807505de021a098c33b0616201a08ecfcd1cd60bac7bb40fb857a23a2079c4d509da14b2058c035016103ae0a3817681bb180c18040db8f82308c51840c39cca0fec73740a3843e3bac030409383b6006c25b406580ca0f02037c73300d70a3c01e405f822e091a027c027009e00f44798aa90e66067c3ba86750dfe1a643638783150a2a64285806f04de082c553845f02622aac17a88ca807b009c01e805d009e0304067809f082a01ac15e805f1222240446089170a160dbc389405f8cea05fc37f87030e021a64353876d00be024c567871d15b1024e1b783d680d7030420a810712362c6c4c88ae7182601bc1b78c7101fa0a0463e82ad07da101463a405f93061c744c6404f807a009c4de89f711a2030433a805d082a24cc775809f009e27ec246816b1391013e02e80c1082a3bac0c5809f009e24cc4fb867511a20d7c4e480fd0fe20df409d89d4809f24cc1b789c8807b009c01e88d1033e27dc027805f0e021db403589fb13ee15142a889e880d723440cf89f7006a24cc1b9801d13d1017e6cd8c0913f600d4499403d809e009c02f803d033e067404988c10ee600d438282c7123d00f633a803d23ae1c043b6806b23ae1c043b6850b0721024e488871d122d01ae58a85510b7e15aa02fc03d12362c6c0cf805f0dfe1a64035826f165d01ae01e891b033e017c37f86c7163601bc22f887b041606cc573405f872a366c1b98b35006a2642027c027007a299c4d488e50cea05fc0cf86ff0d322934285826f14c6117c3ab8a68807b00e453382bd1351009e0798027007a013c01c830503ba28e40e788e514ce293436a8a690c02013c05b918b060a00e447281cf14ce077451c8a4d0daa29a412b81df08be123c52c8a63081a01ac0c1404f809e017c04980a303c20cd455a40a3924e0a5c11340938182180404989270552198c224822509b21be4291832f1d8e0c9a049c1e103be08541e1898e80bf2934567836d1089013e0668638807b009c0798161007a013c02f800705b60334182840b0d49017e02f88451e76024c06189910906028c2468b311a922cd430c91f5019a05241e1895c81871cb437e86cd1372153c2a8918b131a08ac13d409384ba120c2468a65053229aa02fc039060a299c12e819d149a29640e781dd124a069451c86ff0e7246b422f8a62809f017c02780350709017e02780c105ae017c49382a90aae05d202fc0c105ae013c01e81dd03be0b6402f80cf000e024c23980c514562b3c01c895c80bf050c0668356809f03040a2804f05ae05e2027c04f03be03041bf80c3019e029402f87bb02e2039c122868d07d2001c1f540c381820b5c06180a50ea1030e06082d7009e083c16d807b043e077c0ee81e1039e00f41d482910242039c06280c32316326412284db05820e9c01c8591100e17440c840c392de0592027c0c123d2043c01e892705520c143318243009e0d1416b80c300d6087c03c807b0522036c167833b15ce22c448040db8c0a118a061c0cf000e01b2027c0c10552) (ReplayFast.packedGroup 6 0x41c04087a50059003e04280470096008c01480430026004400785210d02175c2b883c4810b011c025802300f601fc034860905120a34014801306260e7c09a808509be136a042c1e903ba08f4178833280d301fc011804b008e0a2414680290086004c008800f001a2e640428089029201fc014800f0026011c021804b004601ec008828d010a02241898289173208540f2807f0096011c007817304b6136c034878e81133b1c1e285d7066600dc11240858ae212cc1274081820e42a421e8299103500a6011804b0086011c0068081010a088411484ef03e600a403d8608810b0cbc03d82a681030cac03fc047102d01ee011804b0086011c1a180be805300d40838035001a010c0258229044213bc0f98023008e00440078461174600a4457828905420a640a98198804700cc0118043008e3b1c01b8816808b175c28b8292806f085400385ff17460cbc212801f2441008e019804b008608a40b980068007000c03f80368007443400183610b920d9c3a791a88007261c49782bd00ba01ec0018b9d04e5000e5ce805d000601ec4c3892f057a001418583110046012c0b6804480f7017403d91411dd501ee195892f00f6001406e892680f725944c3892f057a04c404a804580ba3baa01bc045010a00dc1408f9503ba08541099247070100de01b82131dd500de02280850182261c48689250df61bc43ee84710552065c115823912f2467c4c2803705320e1a01bc9270ab2197c3318081070e25fc01b8225065e01ec43b408584fa1b4a022c987121a249437f86e501821f740428979011206c416781c1041a23d417d859304c625942388ec705f21614161804512e902264c3890d124a1bec37882870456467c4c290e31316150c306879f067e39f4175896480ff0d840428366807b01fc01c803d0112028c22d874d11c6059a044c0890079028e53685070e9900f603f8629007229e401e90e480ff1184314803d08721af203cc37101e1014605b81c8801700f405b803300a2008401a892703c2462c32880790016001a03cd18b1dd6056c6e6865100f208a2005c337001500f601e8051806602dc1b5832f016e01448c5403d88c200f203cc101232607f2031c1010bee168a01ec0c105ae00cc01e80210e5e001a01ec033016e462c01e909b0f1e0334130403d851e00f405b80c108be09b405c4061806a11840154051a1360faa020d1110ede0b3a01fc45b140500ee2a1866d0b3600fc14d85650caa00ea01fc59b0cb2195c47587d080771da431d402b8bde041c07d4021845a00ec01580210c022072010c02b045a0b6c01d8021103a007c2274021807608b416d821f019a00ac22d881d0d82007c21d85b700420e0c91389bb0aba1ef43c74021804245b40ca402b8076032c17380cd0d0e0e34015909b114d00ee0668035019600ec16b81108077032c01a805d00f2031c3db822d08c20cbc18a838500f604448f383bf0f1d00ae1c6868701fa144412e821d02b202dc06d918b005500c6798815d1e75009e403812c804b22ac1d58428800306ac0c6909f00c600a401880b10002009460c840700c20a3c061802701c6138a012c03100c6064c0d5811b060e226a000c23508c200fc0ee8211060e02a484f810f09de073c00080251b4e43f455c402581e213f42e683090dd21dfc0124001821e073c84f80a9005200c4230803f03ba03c400085cd06121ba43bf84fd08b600ec57786731d8900ee2e68330800307d407d803b04a206d435c868909fa23ec5608671033e116c55f83b1215a014451d8000807f0c1c01880630326063427781ab0546046c44d4031860e13bc6d3909f0052018c1578335006207c401985210d02048c08d83170bc220bc7238f4112ba3ccc01f8f28806313bc18383351b4e00a4054909f00622a5402081230236077423185e710d22cf44ae829915ad010627783070062369c054909f039e13f4078804100723cfc4ae854715a5010646e8a3119ca288a018c1f509de0c1c19a82af213e00a407d80a9032606340d585e10bee00c405b810100fe010415685a3014501fe0ee85e68063018c7238f41007628dc0dd86b10d6e1b643b283511e721144071812505fe0c5c12640298052011c84f88168053427c03180d901c213bc0f8831702462a3c8cd81ab0052369c28e807f097e129426a84d7065a03e40198cb51c8e3ca479a8f331e823ce401881a101ae10ac0f540f9847620dc14440e18356064c84f806301b2085c0678047106e00a2061c4b71dd502a603181930152048418b812509de064c09082dd094a117c28c40a989de0cd40548217042207d484f84ef0c1600e40618e711b4e203487e811d0862040a061d09f0152084410b860b018600e40fa84ef01c2369c406824102523efa070d09f0152084410b80c30c1607d427784d105d603846d38f7481c300e4094888881870e7464440b189de0cd2054c4ef00c607c418b919b213e064c05480c3021a1c2c058825f08e609f407082ac8163064c06184d70162018c0a1919a8187427c05484ef0162018c0f883172336064c0b2822e815313bc05880a900c607c418b811b213e448c22090570afa030c69440b1815213bc03181f1062e046c84f80f9224604240588d29101a0fe408e40f989de018c0f88317213e03e428d822e81f313bc03181f1062e466c84f81930a36)) (q (ReplayFast.packedGroup 6 0x439a02ac00b0bcd003e0078284804b009407d403780c217f403b8521043e0cd427784b101e6491c01b83410326046c44d805480c301dc2fe833509de13ac21290e323c2044c190814c80bf13bc28c84df094620d440b405988a60d4a02bc10704d203ea028c135070d00fe16686370bea10dc21a8a3f0c6e015c2fa403d840a212a01dc601000d00e6152813900e100be46a803b13ee00e449c802f08b6008c4f189ed13fe19cc09381810ee100e601c802f004500e601c88d5139a0dc48f786ff0dfa1e0c3bb80130c8100ee46a802f004600ec01a8a0b11c6273201dc8d5005e008c339893900261cec4e64039806a282a017c05d11aa067c22f89ff005e278c46a8117002627b401c893901ea04bc34a869708061a8c05a818702c6027c067403991aa00d45058731139900be23089f6805b06142af8039005900ae0ab81c4801300b40158a6d11d200240aa802f1462020c2e1402f94ce11840178a78801323a40178a79005629b408b802d007629ec337846114ce2b7c004403b806a0972017c02b14da23a401686bf14a500ae474845b005600d453d8a67225e00bc015803514f619bc016819f07361bf43bb86ff0f06117c0458a78805f00ac01a848714f500ae0158a7b04ba209402c402b9462116c017886d005500be544811f0246177c533825d005a0e0c30d82e304ee29cc0a88b01053a1a0a016c0b7007e28c4474802d14da177c01d8083005e09dc30d838308b6047a016c8e9033e28c401e8a790b96060439f802c807b00cc01f88e90652294c518803d00c229ea01fc02f006a014401f88e91462020c230811e807f0cbc01f4051805e00d41c1861b007e0144197402f805e28c202cc45b14cd00be53d802f11d100fe01d8a3d14a600ac3cd800b143a125c52e403b91d200d453d8a31005f00f4529402d84ba00d453d401d84d6013a009c01d006a004c016802f03ae121c43d402f805a13f4009801d005e017422f89fb13ce11f4503814700ca1d7c08a80af063900b6009802d0046117c01789fb1416279c50189f10cea0ebc1db8551079e1c6438d87210ed60ffc1f88564805f117c0098487009e27dc468806f13ba27cc4f4854300b100b6009802d090e013c4fb88d100de154c2a18a9c805b004c4fd89e70bc20ebc29086c48027007423080230026282c46c81d70eae00cc016820080270074230802302aa120401d8013007e116c0a3805f00f21bfc34c87390f06021444f89df13c6104408b85cb0fee487484587bf005e42c431780d4810b01e437f87390a0e27fc3fb83cb245100fe04489e080771184011803b11a61d344e5403b88c2008c22d814700be00fc46a803b119900fe3358079007e1bfc38089ff0f061db42a1921280bf0d846568826807f172c0cf81b90f0203b41b08742803b017c00e848d127222e42308543033e008c19c892c803b007402f893d1416236433a819b007e118401185cb03ae1e040ae8a4a80bf00742008933091a27ea00ec0850906122400e805f13ea01bc4fb89e911a2438c33a836106fa1f1c4e4835f034e275202fc05d08b6118425a802300be021c467405f88c2008c22d808d0ce2141c02f88d313d6049c4fe405f88c2148422d805e811b1484502805f8c320b1420640598176017a00ec085091200cc44e801d08b611840c480230a42023402c88d4811b151c2838f6c803b27dc4d489e9033a0dcc00e40898a0e2812043c9df03022712042c085126611f449b8087020e22e41af8619126624bc1d7845f12620b143ae8934810f24bc04288b9004624cc49c85210c3a01743ab87ef1dd60304085835f1dcd021645c8461004624bc22d89390c3a24d43388127126101de2fe807681070dbc1b6825c80ef09640f6405580ee193404180550c062a5426f823309aa0214124801f0771021605b91e10445020e02a8603188208cc326817302f64784603405589be180c03b808300aa08dc1554083988201dc26f86030a42466405b82ab000e05cc19a84eb016e0e4c04385e680ef180c180829701190156620871709fa180c01a825d0106057c0ce807700aa154c50f4083806a097430184fd14f206741a386ac810309440ff407f801a020a03dc18d036d01e60cf882c80d319d40bf404b831e0e2a021c27104ed00a614a826c8047282433a804b00660adc02189c1127600a402e8eeb013e01a41be89d701e2008c09d87f080d3282402582b7138200cc02e8eeb008624ec078833300460284074404b80f2012c01a893b00d2279403d89f909120ebc7ec4079809600d4429893a8097283403c804a80d328241b0806913f201fc50688d7033e150c24387fb156d01fe5048675006a24ec24488d70e7603c2034c36100d201ee4f28a09006a24ec8c787030e521a9c410845b13de28042a8917b076e1f1c0c383ff07e245e2034c3610097282450688d7033e150c55b855113dd010e50482b7138200b602e83428053283449d866f1412235c014802d056e01744e08eeb013e12340b580f0805b1e34380876d0a8615a2014c93b141a28241bb854321862704060848d0cde0174067809f02d62012009c01311a9008e46b881f1275004e46b8507119d00462a1838e801f003c0238638801f01fc01480230096010c023828d00f601a43048011001e0ca412c8006802301fc025804306ca011c02580230c12) (ReplayFast.packedGroup 6 0x30002205a001c0030002001400b8638800b00043c7800300420014003800908b6180401b8001063a01640ec807d07260bda004c021000a001c01b80010012075418e400980021e3a002c3330bf6118422f800300020014004824b01a60c7a004c001000600242fd86010f1e0bf41df806501d60e1a004c46108be041c0b7884106f2037c12940058666180432686030bf6118422f8003000200843c7833d03aa0bf41f3831d10a217a414e8b8d026601ec07e8d6d0d22459a001c00100423baa000c001000a00cc05780a10006118400680010665000e0048001000a00cc057800d00de002c202800f0026000c2448011059a01d428f80f500b90046002800d000200cc057800f0006122400480ad013e008491a803d002200ba009c00b000a00040378009006602b401083af003248d400a886300250066000800500de002401080b909f200fa00ad23510c61cac017400f802e1ffc15a400b80160004886800c80170014000806f019200a405c400980022e740064005801a00045ce800d0002027c010800f131e006400e8005130e24540cd800b0012099c1ca84b50e062c6c35380f5091205a2005c00d000212d405682510042003c4c78005122a003400c801d130e00040c5801516350016010800d001e263c00c801d000a073c000801b121e22fc0af86fb21da12d45c7818b122223c400580e5132d007601a80af0d860104563401b803200140e78021001e263c006801b13021544034819f14fe1bec2a390ed04ba2e3c001895680370064010800f131e0034000801b00822b1c25a818b0b7e03d40e380d08037000400684b5015a094400c8005039e0084007898f0002062c00a804f162a02ec0d640198042003c4c7800d000200bc46780190a8e227c4d28035096a02b4497818b13ba005657080f5246a0132007c09f0002019c0028015015e0084007801310d5003e017892f119e19d4009800e80333db407788cf13b6067c29f401580ce001400080c9002a00d405580a5022a1ed418c91e906b23d2a00ac00d000247d442183c08023233c33a800f82d62712006c00d1622003c27e8021081a005c00583ea801b0004588800d001e13f422f802100ce03140028017005e157c2b9400f801a0fac000802101220f9c00583030ff217540ea80731e7900360008521001a3cf401080010a420fac00580c9002e026c206400d87d6002c000800d001e3cfc00b82bd0a0e008a007c3eb00160004290802f000a3cfc20c8060801b0004005800d002e157c017850d1565003641c8f32801710143fa4001819200840fa800f002a006406e80010016249c8c5806700a613bc0ef8137001a2e8c570895d004d003647380628003005401080010442003c414400180320374010801511ce003c02984ef0002003402380ab03e6004428b80450af20f6c15d859f043600ac1c483170e2e14ac51a896d0e45004600c84ef000202ac023800f00a613f400a802116722e8c00880810eb6002412e8a2900aa06741e94011801e00642778ba3000202ac20b40018032003c008800105e5004600880190a2e13bc010801511ce032405282cb0ade051c00d814c80230064277800f00a60374010801511ce032459c8011014a1184165845f031a016c2b78141028e051400d924305aa00dc07b822f07c10046277805309fa027c0ab91f505e602cc021808f08ce0aec10d83890e2e002412e819d04aa28840088a128033008400a800f0192089c11480670092007425380191859007600a80210452003c005910f094620ca00ac00f0042001c0208037002a0d940108007002a00dc0078041044a019c0648021065e03fc01c8019802e00b43af4015804200ea007c021014e02b40078007006e005411281a905060704300832f081204ac8dc801f107d005603380ad001e00840038bbb035600dc05380af019200ec19780990e3e102418984b705721f5c0a58039013a014404b8286801f008447380ad014e02bc064800f003203ec01280e7096e00c4231801d00520f542268793002a1aea018c02500320324010845b087600c4025874f1b520b92025c06d0506017c114403188b6008447380c9004a039c25b80af006201b41c3828103be0b4c12584208063009421d845b0042032447380e7096e006c86b8019015e003c14f80f10062088458883df03be2292018c0af02b601fc1ef8ad7120e229435f8af2804b02bc064800f00320084012801d08b6110c01b8229044e2d2c8af840d00621d542e481fa8063008405780c9001e009400e8443006e08a45a590e30279007602b804f056e2c4200cc0af0192003c01088e708c2006425b812101ce00c404180af0c9a072c00e4031819200844738019096e039c23080af001e01dc012806a8033118405780c9001e008447380a700320bb411382211baa01b406e80370a2a02f40ad82650232297a00cc01900420324473807108be1184057800f031a012c03c88ef00ee00c4041c283045200dc09f4031815e007607d8057004a007415b8031102625a203bc461015e0324007807701f6015c012801d056e04147984079818a0052025c35d009601fa03bc02111ce0e1c141822901ba0402038c3250125019614c82be80bb157c48a4021804207e402e80cd0512086440b4061802e0fac066840d0466))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29251 : (runProg 6 (evenMask 217) (s29251,get4 s29251 0) p29251).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h28 h32 h38 h72 h76 h88 h90 h96 h98 h100 h102 h104 h108 h112 h118
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u79 (R u72 Z793 72) 79) 112)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u112 (R u104 (R u72 Z2065 72) 104) 112)
  have u120 := (R u112 (R u104 (R u72 Z2076 72) 104) 112)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u112 (R u108 (R u104 Z2491 104) 108) 112)
  have u128 := (R u112 (R u108 (R u104 Z2497 104) 108) 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s29251 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4262,(R Z7738 u98 98),(R u1 Z3 1)⟩,⟨Z980,Z5301,Z980,Z980⟩,⟨(R Z2001 u40 40),Z6446,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u108 Z3113 108),(R (R Z7135 u98 98) u118 118),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4580 u100 100) u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1110,(R Z5419 u90 90),Z1110,Z1110⟩,⟨(R u38 Z2356 38),Z6748,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3325,(R Z7248 u98 98),Z3325,Z3325⟩⟩,⟨⟨Z503,(R (R Z4972 u76 76) u90 90),Z503,Z503⟩,⟨Z1355,(R Z5611 u100 100),Z1355,Z1355⟩,⟨Z2655,Z6855,Z2655,Z2655⟩,⟨Z3617,(R (R Z7424 u28 28) u98 98),Z3617,Z3617⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5149 u100 100) u103 103),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1546,(R Z6086 u110 110),Z1546,Z1546⟩,⟨(R u113 Z2943 113),(R Z7007 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3859,(R Z7586 u118 118),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4304 u120 120),Z7773,(R u65 Z29 65)⟩,⟨(R Z1017 u88 88),Z5326,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2135,(R Z6526 u118 118),Z2135,Z2135⟩,⟨(R u127 Z3164 127),(R (R Z7168 u110 110) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u38 Z256 38),Z4676,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1167,(R Z5472 u100 100),Z1167,Z1167⟩,⟨(R u113 Z2525 113),Z6771,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3451,(R Z7290 u118 118),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5044 u76 76) u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1389,(R (R Z5776 u100 100) u120 120),Z1389,Z1389⟩,⟨(R (R Z2698 u100 100) u120 120),(R Z6899 u118 118),(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩,⟨Z3680,(R Z7466 u118 118),Z3680,Z3680⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5194 u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6166,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2984,Z7052,Z2984,Z2984⟩,⟨Z3883,(R Z7635 u28 28),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4374 u90 90),(R Z7817 u118 118),(R u65 Z62 65)⟩,⟨Z1058,(R Z5353 u100 100),Z1058,Z1058⟩,⟨(R u108 Z2178 108),Z6626,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3203,Z7193,Z3203,Z3203⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),(R Z4914 u76 76),(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨Z1235,(R (R Z5518 u90 90) u120 120),Z1235,Z1235⟩,⟨(R u49 Z2542 49),(R (R Z6804 u88 88) u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3501,(R Z7330 u118 118),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z645 79),(R Z5074 u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1470 u31 31),(R Z5872 u120 120),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u38 Z2763 38),(R Z6932 u88 88),(R u38 Z2763 38),(R u38 Z2763 38)⟩,⟨Z3733,(R (R Z7511 u28 28) u88 88),Z3733,Z3733⟩⟩,⟨⟨Z903,Z5220,Z903,Z903⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z6286 u118 118),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R Z3016 u90 90),(R Z7092 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩,⟨(R Z4104 u76 76),(R (R Z7663 u28 28) u110 110),(R Z4104 u76 76),(R Z4104 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4452,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1084,(R Z5396 u103 103),Z1084,Z1084⟩,⟨(R u112 (R u108 Z2280 108) 112),Z6722,(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨(R u127 Z3256 127),Z7226,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4942 u76 76) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1287,(R (R Z5565 u90 90) u103 103),Z1287,Z1287⟩,⟨(R u49 Z2598 49),(R Z6829 u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3563,(R Z7368 u118 118),Z3563,Z3563⟩⟩,⟨⟨Z692,(R Z5102 u90 90),Z692,Z692⟩,⟨Z1500,Z5998,Z1500,Z1500⟩,⟨Z2874,(R (R Z6978 u28 28) u110 110),Z2874,Z2874⟩,⟨Z3813,(R (R Z7544 u88 88) u118 118),Z3813,Z3813⟩⟩,⟨⟨Z950,(R Z5272 u100 100),Z950,Z950⟩,⟨(R u38 Z1880 38),(R Z6359 u88 88),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨Z3071,(R Z7112 u28 28),Z3071,Z3071⟩,⟨Z4164,Z7702,Z4164,Z4164⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4274 u100 100),(R Z7745 u98 98),(R u1 Z12 1)⟩,⟨Z989,(R Z5310 u120 120),Z989,Z989⟩,⟨Z2086,(R Z6462 u28 28),Z2086,Z2086⟩,⟨(R u63 Z3126 63),(R Z7141 u110 110),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4628 u103 103),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1125 u88 88) u118 118),(R Z5429 u90 90),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u38 Z2366 38),(R Z6752 u28 28),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3357,(R (R Z7255 u98 98) u118 118),Z3357,Z3357⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4981 u76 76) u100 100),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5651 u120 120),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2665,(R Z6870 u110 110),Z2665,Z2665⟩,⟨Z3632,(R Z7434 u98 98),Z3632,Z3632⟩⟩,⟨⟨(R u15 Z735 15),(R Z5155 u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1550 u96 96),Z6102,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u113 Z2953 113),(R Z7014 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3863,(R Z7596 u98 98),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4312,Z7786,(R u65 Z34 65)⟩,⟨(R Z1022 u88 88),(R (R Z5332 u90 90) u103 103),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z2143,(R Z6538 u98 98),Z2143,Z2143⟩,⟨Z3177,(R Z7172 u118 118),Z3177,Z3177⟩⟩,⟨⟨Z281,(R Z4700 u120 120),Z281,Z281⟩,⟨(R Z1176 u88 88),(R Z5491 u120 120),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u113 Z2529 113),(R Z6781 u28 28),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3458,Z7296,Z3458,Z3458⟩⟩,⟨⟨Z576,Z5057,Z576,Z576⟩,⟨Z1429,(R (R Z5820 u103 103) u120 120),Z1429,Z1429⟩,⟨(R u49 Z2707 49),(R Z6905 u28 28),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3686,(R (R Z7489 u28 28) u88 88),Z3686,Z3686⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5201,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6186 u28 28),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2991,Z7062,Z2991,Z2991⟩,⟨(R Z3942 u103 103),(R Z7642 u28 28),(R Z3942 u103 103),(R Z3942 u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4396 u90 90),(R (R Z7849 u110 110) u118 118),(R u65 Z67 65)⟩,⟨Z1071,Z5362,Z1071,Z1071⟩,⟨(R Z2212 u44 44),(R Z6690 u110 110),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3226 u110 110) u128 128),(R Z7204 u88 88),(R (R Z3226 u110 110) u128 128),(R (R Z3226 u110 110) u128 128)⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),(R Z4921 u76 76),(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨Z1256,(R Z5530 u90 90),Z1256,Z1256⟩,⟨(R u49 Z2546 49),(R Z6808 u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3517,(R Z7342 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z656 79),Z5081,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1480,Z5943,Z1480,Z1480⟩,⟨(R u38 Z2770 38),(R (R Z6947 u28 28) u88 88),(R u38 Z2770 38),(R u38 Z2770 38)⟩,⟨Z3756,(R Z7519 u88 88),Z3756,Z3756⟩⟩,⟨⟨Z913,(R Z5228 u90 90),Z913,Z913⟩,⟨Z1822,Z6306,Z1822,Z1822⟩,⟨(R u63 Z3023 63),Z7096,(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨(R Z4120 u76 76),(R Z7677 u28 28),(R Z4120 u76 76),(R Z4120 u76 76)⟩⟩⟩,⟨⟨⟨Z139,(R Z4484 u103 103),Z139,Z139⟩,⟨Z1088,Z5401,Z1088,Z1088⟩,⟨Z2318,(R Z6734 u88 88),Z2318,Z2318⟩,⟨(R (R u127 (R Z3263 u111 111) 127) u128 128),(R Z7230 u28 28),(R (R u127 (R Z3263 u111 111) 127) u128 128),(R (R u127 (R Z3263 u111 111) 127) u128 128)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4949 u76 76) u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1296,(R Z5570 u90 90),Z1296,Z1296⟩,⟨(R u113 Z2621 113),Z6836,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3572,(R Z7392 u110 110),Z3572,Z3572⟩⟩,⟨⟨Z696,(R Z5108 u90 90),Z696,Z696⟩,⟨(R u32 Z1504 32),Z6026,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2882 u40 40),(R Z6982 u98 98),(R Z2882 u40 40),(R Z2882 u40 40)⟩,⟨Z3827,(R (R (R Z7562 u88 88) u110 110) u118 118),Z3827,Z3827⟩⟩,⟨⟨Z961,(R Z5285 u103 103),Z961,Z961⟩,⟨(R Z1922 u102 102),(R (R Z6386 u88 88) u110 110),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z3094 u28 28) u44 44),(R Z7117 u28 28),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩,⟨Z4184,(R Z7710 u118 118),Z4184,Z4184⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4286,(R Z7758 u98 98),(R u65 Z21 65)⟩,⟨Z1000,Z5314,Z1000,Z1000⟩,⟨Z2108,(R (R Z6486 u28 28) u118 118),Z2108,Z2108⟩,⟨(R u63 Z3139 63),(R Z7148 u110 110),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4648 u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1130,(R Z5444 u100 100),Z1130,Z1130⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6760 u110 110),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3418,(R Z7263 u118 118),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z5014 u76 76) u100 100),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1375,Z5700,Z1375,Z1375⟩,⟨Z2670,(R Z6880 u110 110),Z2670,Z2670⟩,⟨Z3639,(R Z7442 u118 118),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z749 79),(R Z5175 u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6122 u28 28),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2961,(R Z7039 u88 88),Z2961,Z2961⟩,⟨Z3874,Z7604,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4330 u100 100),(R Z7794 u118 118),(R u1 Z38 1)⟩,⟨Z1038,(R (R Z5337 u90 90) u120 120),Z1038,Z1038⟩,⟨Z2153,(R (R Z6562 u98 98) u118 118),Z2153,Z2153⟩,⟨Z3194,(R Z7178 u98 98),Z3194,Z3194⟩⟩,⟨⟨Z290,(R Z4725 u120 120),Z290,Z290⟩,⟨(R u32 Z1184 32),Z5497,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u113 Z2533 113),Z6790,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3488,(R Z7309 u88 88),Z3488,Z3488⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z5065 u103 103),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z5844 u120 120),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u113 Z2739 113),Z6909,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3708,(R (R Z7501 u28 28) u88 88),Z3708,Z3708⟩⟩,⟨⟨Z864,Z5206,Z864,Z864⟩,⟨(R u38 Z1729 38),Z6202,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z3002,(R Z7080 u118 118),Z3002,Z3002⟩,⟨(R Z4062 u76 76),(R (R (R Z7648 u28 28) u98 98) u110 110),(R Z4062 u76 76),(R Z4062 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4414 u90 90),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1076,(R Z5377 u100 100),Z1076,Z1076⟩,⟨(R u108 Z2219 108),Z6706,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3233 63),(R (R Z7213 u88 88) u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z406,(R Z4930 u76 76),Z406,Z406⟩,⟨Z1273,(R (R Z5546 u90 90) u100 100),Z1273,Z1273⟩,⟨(R u49 Z2550 49),(R Z6818 u28 28),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3545,(R Z7351 u118 118),Z3545,Z3545⟩⟩,⟨⟨(R u79 Z660 79),Z5087,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1490,Z5962,Z1490,Z1490⟩,⟨(R u63 Z2814 63),(R (R Z6955 u88 88) u110 110),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3771,(R (R Z7523 u88 88) u98 98),Z3771,Z3771⟩⟩,⟨⟨Z922,(R Z5234 u90 90),Z922,Z922⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z6334 u110 110),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u127 Z3045 127),Z7101,(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z4130,(R Z7686 u28 28),Z4130,Z4130⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4512,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1092,Z5407,Z1092,Z1092⟩,⟨Z2341,(R Z6738 u98 98),Z2341,Z2341⟩,⟨(R u63 Z3269 63),(R Z7237 u28 28),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z470,(R (R Z4956 u76 76) u100 100),Z470,Z470⟩,⟨Z1306,(R Z5575 u90 90),Z1306,Z1306⟩,⟨(R u113 Z2632 113),(R Z6840 u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3589,(R Z7397 u118 118),Z3589,Z3589⟩⟩,⟨⟨Z705,(R Z5113 u90 90),Z705,Z705⟩,⟨(R u32 Z1513 32),(R Z6046 u88 88),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2912,(R Z6990 u118 118),Z2912,Z2912⟩,⟨Z3831,(R Z7567 u28 28),Z3831,Z3831⟩⟩,⟨⟨Z967,(R Z5291 u103 103),Z967,Z967⟩,⟨(R u38 Z1932 38),(R Z6402 u28 28),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z3099,Z7125,Z3099,Z3099⟩,⟨Z4192,(R (R Z7728 u110 110) u118 118),Z4192,Z4192⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4296,(R (R Z7766 u98 98) u118 118),(R u65 Z25 65)⟩,⟨Z1010,Z5320,Z1010,Z1010⟩,⟨Z2125,Z6502,Z2125,Z2125⟩,⟨(R u127 Z3153 127),(R Z7159 u110 110),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4663 u120 120),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1142,(R Z5466 u100 100),Z1142,Z1142⟩,⟨(R u49 Z2511 49),(R Z6765 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3434,(R Z7270 u118 118),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z5033 u76 76) u103 103) u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1382,(R Z5769 u100 100),Z1382,Z1382⟩,⟨(R (R Z2694 u100 100) u120 120),Z6884,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3652,(R (R Z7451 u98 98) u118 118),Z3652,Z3652⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),(R Z5184 u120 120),(R (R (R u79 Z757 79) u80 80) u111 111),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨(R u32 (R (R Z1629 u28 28) u31 31) 32),Z6146,(R u32 (R (R Z1629 u28 28) u31 31) 32),(R u32 (R (R Z1629 u28 28) u31 31) 32)⟩,⟨Z2977,(R Z7043 u98 98),Z2977,Z2977⟩,⟨Z3879,Z7631,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4358 u120 120),(R Z7812 u110 110),(R u1 Z42 1)⟩,⟨Z1051,Z5345,Z1051,Z1051⟩,⟨(R Z2162 u44 44),(R Z6586 u110 110),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3198,(R Z7188 u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z318 15),(R Z4904 u76 76),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u32 Z1193 32),(R (R Z5511 u90 90) u100 100),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u113 Z2537 113),(R (R Z6796 u88 88) u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3495,(R (R Z7318 u88 88) u118 118),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z620 15),(R Z5070 u120 120),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1456,(R Z5860 u120 120),Z1456,Z1456⟩,⟨(R Z2750 u118 118),Z6921,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3719,(R (R Z7506 u28 28) u88 88),Z3719,Z3719⟩⟩,⟨⟨Z887,Z5210,Z887,Z887⟩,⟨Z1782,(R Z6226 u118 118),Z1782,Z1782⟩,⟨Z3012,(R (R Z7085 u88 88) u98 98),Z3012,Z3012⟩,⟨(R (R Z4092 u76 76) u103 103),(R Z7652 u28 28),(R (R Z4092 u76 76) u103 103),(R (R Z4092 u76 76) u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4420 u90 90),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1080,(R Z5390 u103 103),Z1080,Z1080⟩,⟨(R Z2241 u111 111),(R Z6717 u88 88),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u63 Z3241 63),(R Z7217 u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4936 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1282 u90 90),(R (R Z5559 u90 90) u103 103),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u113 Z2576 113),(R (R Z6825 u28 28) u110 110),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3553,(R (R Z7358 u98 98) u110 110),Z3553,Z3553⟩⟩,⟨⟨Z688,Z5095,Z688,Z688⟩,⟨Z1495,(R Z5982 u28 28),Z1495,Z1495⟩,⟨(R u127 Z2850 127),(R Z6969 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3794,(R (R Z7530 u88 88) u98 98),Z3794,Z3794⟩⟩,⟨⟨Z939,Z5257,Z939,Z939⟩,⟨(R u38 Z1873 38),(R Z6350 u88 88),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z3056 127),(R Z7107 u28 28),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z4140,(R (R Z7693 u98 98) u110 110),Z4140,Z4140⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4567 u100 100),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1096,(R Z5415 u120 120),Z1096,Z1096⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z6744 u110 110),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3318,(R Z7244 u110 110),Z3318,Z3318⟩⟩,⟨⟨Z478,(R Z4965 u76 76),Z478,Z478⟩,⟨(R Z1310 u28 28),(R (R Z5584 u90 90) u120 120),(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨(R u113 Z2636 113),(R (R Z6846 u98 98) u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3613,(R Z7411 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R (R Z720 u80 80) u110 110),(R Z5128 u100 100),(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨Z1525,(R Z6062 u98 98),Z1525,Z1525⟩,⟨(R u49 Z2927 49),(R Z6998 u98 98),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3848,(R Z7575 u28 28),Z3848,Z3848⟩⟩,⟨⟨Z973,Z5296,Z973,Z973⟩,⟨(R u38 Z1942 38),Z6426,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z3106,(R Z7129 u98 98),Z3106,Z3106⟩,⟨Z4250,(R Z7732 u118 118),Z4250,Z4250⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4264,(R (R Z7739 u98 98) u118 118),(R u1 Z4 1)⟩,⟨Z982,Z5302,Z982,Z982⟩,⟨(R Z2002 u40 40),(R Z6450 u28 28),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u108 Z3117 108),(R Z7136 u98 98),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4584 u100 100),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1119,(R (R Z5421 u90 90) u100 100),Z1119,Z1119⟩,⟨(R u38 Z2357 38),Z6749,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3328,(R Z7249 u98 98),Z3328,Z3328⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R (R Z4976 u76 76) u90 90) u120 120),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1356,(R (R Z5614 u100 100) u120 120),Z1356,Z1356⟩,⟨Z2659,(R Z6859 u110 110),Z2659,Z2659⟩,⟨Z3618,(R Z7431 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u15 Z728 15),(R Z5150 u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1547 u90 90) u96 96),Z6090,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2946 113),Z7008,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3860,Z7587,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4306,(R Z7774 u118 118),(R u65 Z30 65)⟩,⟨(R Z1018 u88 88),(R Z5327 u90 90),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2136,(R Z6527 u118 118),Z2136,Z2136⟩,⟨(R u127 Z3165 127),(R Z7169 u110 110),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4684 u120 120),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1168,(R Z5481 u103 103),Z1168,Z1168⟩,⟨(R u113 Z2526 113),(R Z6775 u110 110),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3452,Z7291,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5048 u76 76) u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1390,(R (R Z5780 u100 100) u120 120),Z1390,Z1390⟩,⟨(R (R Z2699 u100 100) u120 120),Z6901,(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩,⟨Z3682,(R (R Z7484 u110 110) u118 118),Z3682,Z3682⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5196,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6174,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2986,(R Z7054 u88 88),Z2986,Z2986⟩,⟨Z3885,(R (R Z7639 u28 28) u110 110),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4384 u90 90) u100 100),(R Z7837 u110 110),(R u65 Z63 65)⟩,⟨Z1063,Z5356,Z1063,Z1063⟩,⟨(R (R Z2187 u98 98) u110 110),Z6662,(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,⟨Z3210,(R Z7200 u118 118),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z340 79),(R Z4915 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1236,(R (R Z5522 u90 90) u100 100),Z1236,Z1236⟩,⟨(R u49 Z2543 49),(R Z6805 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3505,(R Z7332 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z646 79),Z5075,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1471 u31 31),Z5883,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u38 Z2767 38),(R Z6934 u28 28),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3735,(R (R Z7512 u88 88) u98 98),Z3735,Z3735⟩⟩,⟨⟨Z906,Z5221,Z906,Z906⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z6294 u88 88),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R Z3017 u90 90),(R (R Z7093 u88 88) u118 118),(R Z3017 u90 90),(R Z3017 u90 90)⟩,⟨(R (R Z4110 u76 76) u120 120),(R Z7664 u28 28),(R (R Z4110 u76 76) u120 120),(R (R Z4110 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4466,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1085,Z5397,Z1085,Z1085⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6728,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R u127 Z3257 127),(R Z7227 u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4944 u76 76) u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1293,(R Z5566 u90 90),Z1293,Z1293⟩,⟨(R u49 Z2607 49),Z6830,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3564,Z7374,Z3564,Z3564⟩⟩,⟨⟨Z693,(R Z5103 u90 90),Z693,Z693⟩,⟨(R u32 Z1501 32),Z6006,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2877,(R Z6979 u28 28),Z2877,Z2877⟩,⟨Z3817,(R (R Z7553 u88 88) u110 110),Z3817,Z3817⟩⟩,⟨⟨Z951,(R (R Z5274 u100 100) u120 120),Z951,Z951⟩,⟨(R (R Z1918 u102 102) u103 103),(R (R Z6362 u88 88) u98 98),(R (R Z1918 u102 102) u103 103),(R (R Z1918 u102 102) u103 103)⟩,⟨Z3073,(R (R Z7114 u28 28) u110 110),Z3073,Z3073⟩,⟨Z4168,(R Z7703 u118 118),Z4168,Z4168⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4276 u100 100),(R (R Z7746 u98 98) u118 118),(R u1 Z18 1)⟩,⟨(R Z996 u28 28),(R Z5311 u120 120),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2087,(R Z6470 u28 28),Z2087,Z2087⟩,⟨(R u63 Z3127 63),Z7142,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4632 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z5430 u90 90),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2367,Z6753,Z2367,Z2367⟩,⟨Z3359,(R Z7256 u98 98),Z3359,Z3359⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4988 u76 76) u120 120),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1369,(R Z5665 u100 100),Z1369,Z1369⟩,⟨Z2666,Z6873,Z2666,Z2666⟩,⟨Z3633,Z7436,Z3633,Z3633⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z5156 u100 100),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R Z1551 u90 90),Z6110,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2955 113),(R (R Z7032 u110 110) u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3864,Z7597,Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z35,(R Z4314 u90 90),(R Z7791 u110 110),Z35⟩,⟨Z1023,(R Z5333 u90 90),Z1023,Z1023⟩,⟨Z2144,(R Z6546 u98 98),Z2144,Z2144⟩,⟨Z3182,(R Z7174 u88 88),Z3182,Z3182⟩⟩,⟨⟨(R u72 Z284 72),Z4704,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R Z1177 u88 88),Z5492,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u113 Z2530 113),Z6782,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3462,(R Z7305 u118 118),Z3462,Z3462⟩⟩,⟨⟨(R Z586 u28 28),Z5058,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R Z5835 u103 103) u120 120),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2718 49),Z6906,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3688,(R Z7490 u88 88),Z3688,Z3688⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5202,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6187 u28 28),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2992,(R Z7066 u118 118),Z2992,Z2992⟩,⟨(R Z4052 u76 76),(R (R Z7643 u28 28) u98 98),(R Z4052 u76 76),(R Z4052 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4400 u90 90),(R Z7850 u110 110),(R u65 Z69 65)⟩,⟨Z1072,(R (R Z5374 u100 100) u103 103),Z1072,Z1072⟩,⟨(R Z2214 u44 44),(R (R Z6694 u110 110) u118 118),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R (R (R Z3227 u110 110) u118 118) u128 128),(R (R Z7205 u88 88) u98 98),(R (R (R Z3227 u110 110) u118 118) u128 128),(R (R (R Z3227 u110 110) u118 118) u128 128)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),(R Z4922 u76 76),(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨Z1259,(R Z5531 u90 90),Z1259,Z1259⟩,⟨(R u49 Z2547 49),Z6815,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3519,(R Z7343 u98 98),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z657 79),Z5082,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1481,Z5951,Z1481,Z1481⟩,⟨(R u38 Z2773 38),(R Z6948 u88 88),(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3763,(R (R Z7520 u88 88) u118 118),Z3763,Z3763⟩⟩,⟨⟨(R Z914 u90 90),(R Z5230 u90 90),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1828,(R Z6310 u98 98),Z1828,Z1828⟩,⟨(R u63 Z3024 63),(R Z7097 u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z4122,(R (R (R Z7683 u28 28) u110 110) u118 118),Z4122,Z4122⟩⟩⟩,⟨⟨⟨Z141,Z4488,Z141,Z141⟩,⟨Z1089,Z5402,Z1089,Z1089⟩,⟨Z2319,Z6735,Z2319,Z2319⟩,⟨(R u63 Z3265 63),(R (R Z7234 u28 28) u110 110),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z455,(R Z4950 u76 76),Z455,Z455⟩,⟨Z1297,(R Z5571 u90 90),Z1297,Z1297⟩,⟨(R u113 Z2622 113),(R Z6837 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3575,(R (R Z7393 u110 110) u118 118),Z3575,Z3575⟩⟩,⟨⟨Z697,(R Z5109 u90 90),Z697,Z697⟩,⟨Z1510,Z6030,Z1510,Z1510⟩,⟨(R Z2883 u40 40),Z6984,(R Z2883 u40 40),(R Z2883 u40 40)⟩,⟨Z3828,(R (R Z7563 u88 88) u110 110),Z3828,Z3828⟩⟩,⟨⟨Z964,(R Z5287 u103 103),Z964,Z964⟩,⟨(R u38 Z1929 38),(R Z6390 u88 88),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R (R Z3095 u28 28) u44 44),(R Z7118 u98 98),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩,⟨Z4186,Z7711,Z4186,Z4186⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4288,(R (R Z7763 u98 98) u110 110),(R u65 Z22 65)⟩,⟨Z1004,Z5315,Z1004,Z1004⟩,⟨Z2115,(R (R Z6487 u28 28) u118 118),Z2115,Z2115⟩,⟨(R u63 Z3140 63),Z7149,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4652,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1135,Z5447,Z1135,Z1135⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6761,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3420,Z7264,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z5015 u76 76) u100 100),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1376,(R Z5705 u120 120),Z1376,Z1376⟩,⟨Z2671,(R Z6881 u118 118),Z2671,Z2671⟩,⟨Z3641,Z7443,Z3641,Z3641⟩⟩,⟨⟨(R u79 Z751 79),Z5176,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6126,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2965,Z7040,Z2965,Z2965⟩,⟨Z3875,(R Z7608 u110 110),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4342,Z7795,(R u1 Z39 1)⟩,⟨Z1045,(R Z5338 u90 90),Z1045,Z1045⟩,⟨Z2154,(R Z6566 u98 98),Z2154,Z2154⟩,⟨Z3195,Z7180,Z3195,Z3195⟩⟩,⟨⟨(R Z298 u102 102),(R Z4727 u120 120),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1186,(R Z5506 u120 120),Z1186,Z1186⟩,⟨(R u113 Z2534 113),(R Z6791 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3489,(R (R Z7310 u88 88) u98 98),Z3489,Z3489⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z5066,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z5850 u120 120),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2743 113),Z6914,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3710,(R (R (R Z7502 u28 28) u88 88) u98 98),Z3710,Z3710⟩⟩,⟨⟨Z875,Z5207,Z875,Z875⟩,⟨Z1736,Z6210,Z1736,Z1736⟩,⟨Z3003,(R Z7082 u88 88),Z3003,Z3003⟩,⟨(R (R Z4068 u76 76) u90 90),(R (R Z7649 u28 28) u98 98),(R (R Z4068 u76 76) u90 90),(R (R Z4068 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4415 u90 90),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1077,(R (R Z5379 u100 100) u120 120),Z1077,Z1077⟩,⟨(R u108 Z2223 108),(R Z6710 u118 118),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3234 63),(R Z7214 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4932 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1274,(R (R (R Z5548 u90 90) u100 100) u120 120),Z1274,Z1274⟩,⟨(R u49 Z2551 49),(R (R Z6819 u28 28) u98 98),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3546,Z7352,Z3546,Z3546⟩⟩,⟨⟨Z669,(R Z5088 u90 90),Z669,Z669⟩,⟨Z1492,Z5970,Z1492,Z1492⟩,⟨(R u63 Z2815 63),(R Z6956 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3773,(R (R (R Z7527 u88 88) u98 98) u110 110),Z3773,Z3773⟩⟩,⟨⟨Z934,(R Z5244 u120 120),Z934,Z934⟩,⟨(R (R Z1843 u40 40) u44 44),Z6338,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u127 Z3049 127),(R Z7103 u110 110),(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨(R Z4134 u90 90),(R (R Z7687 u28 28) u118 118),(R Z4134 u90 90),(R Z4134 u90 90)⟩⟩⟩,⟨⟨⟨Z165,(R (R Z4560 u100 100) u103 103),Z165,Z165⟩,⟨Z1093,(R Z5409 u120 120),Z1093,Z1093⟩,⟨(R (R Z2342 u110 110) u111 111),Z6739,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z7238 u98 98),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨Z471,(R Z4959 u76 76),Z471,Z471⟩,⟨Z1307,(R Z5576 u90 90),Z1307,Z1307⟩,⟨(R u113 Z2633 113),(R Z6842 u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3591,(R (R Z7399 u28 28) u88 88),Z3591,Z3591⟩⟩,⟨⟨Z714,(R Z5114 u90 90),Z714,Z714⟩,⟨(R u32 Z1514 32),Z6050,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u49 Z2917 49),(R Z6992 u98 98),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3832,(R (R Z7568 u28 28) u98 98),Z3832,Z3832⟩⟩,⟨⟨Z969,Z5292,Z969,Z969⟩,⟨(R u38 Z1933 38),Z6406,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u108 Z3100 108),(R Z7126 u118 118),(R u108 Z3100 108),(R u108 Z3100 108)⟩,⟨Z4202,(R Z7729 u110 110),Z4202,Z4202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4301 u120 120),(R Z7767 u98 98),(R u65 Z26 65)⟩,⟨Z1011,Z5321,Z1011,Z1011⟩,⟨Z2130,Z6510,Z2130,Z2130⟩,⟨(R u127 Z3154 127),(R Z7161 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4664 u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1153 u31 31),(R Z5467 u100 100),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u49 Z2514 49),(R Z6767 u28 28),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3436,(R Z7287 u110 110),Z3436,Z3436⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5039 u76 76) u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1383,(R (R Z5771 u100 100) u120 120),Z1383,Z1383⟩,⟨(R Z2695 u120 120),(R Z6887 u88 88),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3654,Z7453,Z3654,Z3654⟩⟩,⟨⟨(R u15 Z759 15),(R Z5190 u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u32 (R Z1630 u31 31) 32),(R Z6154 u110 110),(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨Z2978,Z7044,Z2978,Z2978⟩,⟨Z3880,(R Z7632 u118 118),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4360 u120 120),(R (R Z7813 u110 110) u118 118),(R u1 Z43 1)⟩,⟨Z1052,Z5346,Z1052,Z1052⟩,⟨(R u108 Z2165 108),(R Z6594 u118 118),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3199,(R Z7190 u28 28),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z320 15),(R Z4905 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u32 Z1197 32),(R (R Z5513 u90 90) u103 103),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u113 Z2538 113),(R Z6797 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3496,(R Z7319 u88 88),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z621 15),Z5071,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1464,(R Z5861 u120 120),Z1464,Z1464⟩,⟨(R u38 Z2756 38),Z6929,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3721,(R (R (R Z7508 u28 28) u88 88) u110 110),Z3721,Z3721⟩⟩,⟨⟨Z888,(R Z5212 u100 100),Z888,Z888⟩,⟨Z1788,Z6230,Z1788,Z1788⟩,⟨(R Z3013 u90 90),(R Z7086 u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩,⟨(R Z4096 u76 76),(R Z7657 u28 28),(R Z4096 u76 76),(R Z4096 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4440 u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1081,(R Z5391 u103 103),Z1081,Z1081⟩,⟨(R u112 (R u108 Z2269 108) 112),(R Z6719 u28 28),(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨(R u63 (R Z3247 u31 31) 63),Z7218,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4937 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1283 u90 90),(R (R Z5561 u90 90) u103 103),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R Z2593 u98 98) u118 118),(R Z6826 u28 28),(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,⟨Z3555,(R Z7359 u98 98),Z3555,Z3555⟩⟩,⟨⟨Z689,(R Z5099 u120 120),Z689,Z689⟩,⟨Z1496,Z5986,Z1496,Z1496⟩,⟨(R (R Z2855 u103 103) u120 120),(R Z6971 u28 28),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,⟨Z3799,(R Z7536 u88 88),Z3799,Z3799⟩⟩,⟨⟨Z940,(R (R Z5269 u100 100) u103 103),Z940,Z940⟩,⟨(R u38 Z1874 38),(R (R Z6354 u28 28) u88 88),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u127 Z3057 127),(R (R Z7108 u28 28) u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z4142,(R Z7694 u98 98),Z4142,Z4142⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z4568 u100 100),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1100,(R Z5416 u120 120),Z1100,Z1100⟩,⟨(R Z2347 u111 111),Z6745,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3319,Z7245,Z3319,Z3319⟩⟩,⟨⟨Z483,(R (R Z4966 u76 76) u90 90),Z483,Z483⟩,⟨(R Z1311 u28 28),(R (R Z5585 u90 90) u120 120),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2645,(R Z6847 u98 98),Z2645,Z2645⟩,⟨Z3614,Z7412,Z3614,Z3614⟩⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z5131,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1534,Z6066,Z1534,Z1534⟩,⟨(R u49 Z2930 49),(R (R Z6999 u98 98) u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3849,(R (R Z7576 u28 28) u118 118),Z3849,Z3849⟩⟩,⟨⟨Z974,Z5297,Z974,Z974⟩,⟨(R u38 Z1943 38),(R Z6434 u110 110),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u108 Z3107 108),(R Z7131 u98 98),(R u108 Z3107 108),(R u108 Z3107 108)⟩,⟨Z4254,(R Z7733 u98 98),Z4254,Z4254⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4266,(R Z7740 u98 98),(R u1 Z6 1)⟩,⟨Z983,(R Z5304 u120 120),Z983,Z983⟩,⟨Z2083,(R (R Z6454 u28 28) u98 98),Z2083,Z2083⟩,⟨(R Z3119 u128 128),Z7137,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4588 u100 100),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1123 u88 88),(R Z5424 u90 90),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2358,(R Z6750 u88 88),Z2358,Z2358⟩,⟨Z3351,(R (R Z7253 u98 98) u110 110),Z3351,Z3351⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4977 u76 76) u90 90),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z5635 u120 120),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2661,Z6860,Z2661,Z2661⟩,⟨Z3619,(R (R Z7432 u28 28) u118 118),Z3619,Z3619⟩⟩,⟨⟨(R u15 Z731 15),(R Z5152 u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z6094 u118 118),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u113 Z2947 113),(R Z7012 u110 110),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3861,(R Z7594 u98 98),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4308,(R Z7783 u110 110),(R u65 Z31 65)⟩,⟨(R Z1019 u88 88),(R Z5328 u90 90),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2141,Z6530,Z2141,Z2141⟩,⟨(R u127 Z3166 127),(R Z7170 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u72 Z275 72),Z4688,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1171,(R (R Z5485 u103 103) u120 120),Z1171,Z1171⟩,⟨(R u113 Z2527 113),Z6776,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3454,(R Z7292 u118 118),Z3454,Z3454⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5054 u76 76) u120 120),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1392,(R (R Z5786 u100 100) u120 120),Z1392,Z1392⟩,⟨Z2700,Z6902,Z2700,Z2700⟩,⟨Z3683,(R Z7486 u118 118),Z3683,Z3683⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5198 u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6178 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2989,Z7057,Z2989,Z2989⟩,⟨Z3886,(R Z7640 u28 28),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4392 u90 90) u103 103),(R Z7839 u110 110),(R u65 Z64 65)⟩,⟨Z1064,(R Z5360 u120 120),Z1064,Z1064⟩,⟨Z2189,(R Z6666 u118 118),Z2189,Z2189⟩,⟨(R (R (R Z3224 u110 110) u118 118) u128 128),(R Z7202 u88 88),(R (R (R Z3224 u110 110) u118 118) u128 128),(R (R (R Z3224 u110 110) u118 118) u128 128)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4918 u76 76) u120 120),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1248,(R Z5525 u90 90),Z1248,Z1248⟩,⟨(R u49 Z2544 49),(R Z6806 u28 28),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3506,(R Z7340 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z647 79),(R Z5078 u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1478,(R Z5907 u28 28),Z1478,Z1478⟩,⟨Z2768,Z6935,Z2768,Z2768⟩,⟨Z3739,(R Z7514 u88 88),Z3739,Z3739⟩⟩,⟨⟨(R Z911 u90 90),(R (R Z5225 u90 90) u100 100),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R Z1817 u103 103),Z6298,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z3018,(R Z7094 u88 88),Z3018,Z3018⟩,⟨(R (R Z4112 u76 76) u120 120),(R (R Z7665 u28 28) u118 118),(R (R Z4112 u76 76) u120 120),(R (R Z4112 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4468,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1086,Z5398,Z1086,Z1086⟩,⟨Z2295,(R Z6729 u118 118),Z2295,Z2295⟩,⟨(R u127 Z3259 127),(R (R Z7228 u28 28) u98 98),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4945 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1294,(R Z5567 u90 90),Z1294,Z1294⟩,⟨(R u49 Z2609 49),Z6831,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3566,(R Z7375 u118 118),Z3566,Z3566⟩⟩,⟨⟨Z694,(R (R Z5105 u90 90) u100 100),Z694,Z694⟩,⟨(R u32 Z1502 32),(R Z6014 u110 110),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R Z2880 u40 40),(R (R Z6980 u28 28) u118 118),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3823,(R Z7554 u88 88),Z3823,Z3823⟩⟩,⟨⟨Z952,(R Z5275 u100 100),Z952,Z952⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z6370 u88 88),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨Z3082,(R Z7115 u28 28),Z3082,Z3082⟩,⟨Z4172,(R Z7708 u110 110),Z4172,Z4172⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4282 u103 103),(R (R Z7755 u98 98) u110 110),(R u65 Z19 65)⟩,⟨Z998,Z5312,Z998,Z998⟩,⟨Z2090,(R (R Z6478 u28 28) u110 110),Z2090,Z2090⟩,⟨(R u63 Z3128 63),Z7144,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4640 u103 103) u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1128 u88 88) u118 118),(R Z5433 u100 100),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R u38 Z2368 38),(R Z6754 u98 98),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3412,(R Z7261 u110 110),Z3412,Z3412⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4999 u76 76) u120 120),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1370,(R (R Z5669 u100 100) u120 120),Z1370,Z1370⟩,⟨Z2667,(R Z6878 u110 110),Z2667,Z2667⟩,⟨Z3635,(R Z7440 u110 110),Z3635,Z3635⟩⟩,⟨⟨(R u79 Z747 79),(R Z5165 u103 103),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z6114 u88 88),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2956 113),(R Z7034 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3866,(R Z7601 u110 110),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4315 u90 90),(R (R Z7792 u110 110) u118 118),(R u1 Z36 1)⟩,⟨Z1025,(R Z5334 u90 90),Z1025,Z1025⟩,⟨Z2145,(R (R Z6554 u98 98) u110 110),Z2145,Z2145⟩,⟨Z3186,(R Z7176 u28 28),Z3186,Z3186⟩⟩,⟨⟨(R u72 Z285 72),Z4708,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R Z1179 u88 88),Z5493,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u113 Z2531 113),(R Z6783 u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3465,(R Z7307 u88 88),Z3465,Z3465⟩⟩,⟨⟨(R Z587 u44 44),(R Z5059 u90 90),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z5836 u103 103) u120 120),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u49 Z2719 49),(R Z6907 u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3697,(R (R Z7499 u88 88) u118 118),Z3697,Z3697⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5203,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6194 u98 98),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2994,Z7067,Z2994,Z2994⟩,⟨(R Z4058 u76 76),(R (R Z7644 u28 28) u98 98),(R Z4058 u76 76),(R Z4058 u76 76)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4412 u90 90) u120 120),(R (R Z7851 u110 110) u118 118),Z88⟩,⟨Z1074,(R Z5375 u100 100),Z1074,Z1074⟩,⟨(R u108 Z2217 108),(R Z6698 u110 110),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R (R (R Z3229 u110 110) u118 118) u128 128),(R (R Z7211 u88 88) u110 110),(R (R (R Z3229 u110 110) u118 118) u128 128),(R (R (R Z3229 u110 110) u118 118) u128 128)⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),(R (R Z4923 u76 76) u90 90),(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨Z1260,(R (R (R Z5543 u90 90) u100 100) u103 103),Z1260,Z1260⟩,⟨(R u49 Z2548 49),(R Z6816 u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3528,Z7345,Z3528,Z3528⟩⟩,⟨⟨(R u79 Z658 79),(R Z5085 u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1482,Z5954,Z1482,Z1482⟩,⟨Z2775,(R (R Z6949 u88 88) u98 98),Z2775,Z2775⟩,⟨Z3765,(R Z7521 u88 88),Z3765,Z3765⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5232 u90 90) u120 120),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1834,Z6314,Z1834,Z1834⟩,⟨(R u63 Z3025 63),Z7098,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z4126,(R (R Z7684 u28 28) u110 110),Z4126,Z4126⟩⟩⟩,⟨⟨⟨Z156,Z4496,Z156,Z156⟩,⟨Z1090,(R Z5405 u120 120),Z1090,Z1090⟩,⟨Z2338,(R Z6736 u28 28),Z2338,Z2338⟩,⟨(R u63 Z3266 63),(R Z7235 u28 28),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z459,(R Z4951 u76 76),Z459,Z459⟩,⟨Z1298,(R Z5572 u90 90),Z1298,Z1298⟩,⟨(R u113 Z2623 113),Z6838,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3578,(R Z7395 u118 118),Z3578,Z3578⟩⟩,⟨⟨Z702,(R Z5110 u90 90),Z702,Z702⟩,⟨(R u32 Z1511 32),Z6034,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R Z2884 u40 40),(R Z6988 u110 110),(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3829,(R (R Z7564 u88 88) u118 118),Z3829,Z3829⟩⟩,⟨⟨Z965,(R (R Z5289 u103 103) u120 120),Z965,Z965⟩,⟨(R u38 Z1930 38),(R (R Z6394 u88 88) u118 118),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R (R Z3096 u28 28) u44 44),Z7120,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩,⟨Z4188,(R Z7721 u118 118),Z4188,Z4188⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4292,(R (R (R Z7764 u98 98) u110 110) u118 118),(R u65 Z23 65)⟩,⟨Z1005,(R Z5317 u100 100),Z1005,Z1005⟩,⟨Z2121,(R Z6490 u28 28),Z2121,Z2121⟩,⟨(R u127 Z3151 127),(R Z7150 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4656,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1136,(R Z5451 u120 120),Z1136,Z1136⟩,⟨(R u49 Z2509 49),(R Z6762 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3432,(R Z7268 u110 110),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z5018 u76 76) u100 100) u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1377,(R (R Z5761 u100 100) u103 103),Z1377,Z1377⟩,⟨Z2682,Z6882,Z2682,Z2682⟩,⟨Z3642,(R Z7444 u98 98),Z3642,Z3642⟩⟩,⟨⟨(R u79 Z752 79),Z5177,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u32 (R (R Z1627 u28 28) u31 31) 32),(R Z6130 u98 98),(R u32 (R (R Z1627 u28 28) u31 31) 32),(R u32 (R (R Z1627 u28 28) u31 31) 32)⟩,⟨Z2968,(R Z7041 u28 28),Z2968,Z2968⟩,⟨Z3876,(R Z7610 u118 118),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4346,(R Z7796 u118 118),(R u1 Z40 1)⟩,⟨Z1046,(R Z5339 u90 90),Z1046,Z1046⟩,⟨Z2155,Z6570,Z2155,Z2155⟩,⟨Z3196,Z7185,Z3196,Z3196⟩⟩,⟨⟨Z300,(R Z4728 u120 120),Z300,Z300⟩,⟨(R u32 Z1187 32),(R Z5507 u120 120),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u113 Z2535 113),(R (R Z6794 u28 28) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3491,(R Z7314 u88 88),Z3491,Z3491⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z5067,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨Z1447,(R Z5851 u120 120),Z1447,Z1447⟩,⟨(R u113 Z2744 113),(R Z6915 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3716,(R (R Z7503 u28 28) u88 88),Z3716,Z3716⟩⟩,⟨⟨Z885,(R Z5208 u90 90),Z885,Z885⟩,⟨Z1765,(R Z6218 u110 110),Z1765,Z1765⟩,⟨Z3005,(R (R Z7083 u28 28) u88 88),Z3005,Z3005⟩,⟨(R Z4072 u76 76),(R (R (R Z7650 u28 28) u98 98) u118 118),(R Z4072 u76 76),(R Z4072 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4416 u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1078,(R Z5380 u100 100),Z1078,Z1078⟩,⟨(R u108 Z2224 108),Z6713,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3237 63),(R Z7215 u28 28),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4934 u76 76) u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1277,(R (R Z5549 u90 90) u100 100),Z1277,Z1277⟩,⟨(R u113 Z2569 113),(R Z6820 u28 28),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3547,(R Z7354 u98 98),Z3547,Z3547⟩⟩,⟨⟨Z671,Z5089,Z671,Z671⟩,⟨Z1493,(R Z5974 u88 88),Z1493,Z1493⟩,⟨(R u63 Z2826 63),(R (R Z6957 u88 88) u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3774,(R (R Z7528 u88 88) u98 98),Z3774,Z3774⟩⟩,⟨⟨Z935,Z5251,Z935,Z935⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z6342 u118 118),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u127 Z3050 127),Z7104,(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨(R Z4136 u90 90),(R Z7688 u98 98),(R Z4136 u90 90),(R Z4136 u90 90)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4562 u100 100),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1094,Z5410,Z1094,Z1094⟩,⟨(R (R Z2343 u110 110) u111 111),Z6740,(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨(R u63 (R u32 Z3273 32) 63),Z7239,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨Z472,(R (R Z4963 u76 76) u120 120),Z472,Z472⟩,⟨Z1308,(R (R Z5578 u90 90) u120 120),Z1308,Z1308⟩,⟨(R u113 Z2634 113),(R (R Z6844 u98 98) u110 110),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3593,(R Z7400 u88 88),Z3593,Z3593⟩⟩,⟨⟨(R Z718 u80 80),(R Z5117 u100 100),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u32 Z1515 32),(R Z6054 u28 28),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u49 Z2920 49),(R Z6993 u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3842,(R Z7569 u28 28),Z3842,Z3842⟩⟩,⟨⟨Z970,Z5293,Z970,Z970⟩,⟨(R u38 Z1934 38),(R Z6410 u98 98),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z3101,Z7127,Z3101,Z3101⟩,⟨Z4206,(R Z7730 u118 118),Z4206,Z4206⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4302 u120 120),(R (R Z7768 u98 98) u118 118),(R u65 Z27 65)⟩,⟨Z1012,(R Z5324 u120 120),Z1012,Z1012⟩,⟨Z2133,(R Z6518 u110 110),Z2133,Z2133⟩,⟨(R u127 Z3162 127),Z7162,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z244,Z4668,Z244,Z244⟩,⟨(R Z1154 u31 31),(R (R Z5470 u100 100) u120 120),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u49 Z2515 49),Z6768,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3437,(R (R Z7288 u110 110) u118 118),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z551 79),(R Z5040 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1387,(R Z5772 u100 100),Z1387,Z1387⟩,⟨(R (R Z2696 u100 100) u120 120),(R Z6889 u28 28),(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩,⟨Z3656,Z7458,Z3656,Z3656⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z5191 u120 120),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u32 (R (R Z1631 u28 28) u31 31) 32),Z6158,(R u32 (R (R Z1631 u28 28) u31 31) 32),(R u32 (R (R Z1631 u28 28) u31 31) 32)⟩,⟨Z2980,Z7050,Z2980,Z2980⟩,⟨Z3881,(R (R Z7633 u28 28) u98 98),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4362,(R Z7814 u110 110),(R u1 Z44 1)⟩,⟨Z1053,(R Z5349 u120 120),Z1053,Z1053⟩,⟨(R u108 Z2166 108),Z6598,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3200,Z7191,Z3200,Z3200⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),(R Z4906 u76 76),(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨(R u32 Z1200 32),(R Z5514 u90 90),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u113 Z2540 113),(R (R Z6802 u88 88) u110 110),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3498,(R Z7320 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z622 15),Z5072,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1465,(R Z5866 u120 120),Z1465,Z1465⟩,⟨(R u38 Z2761 38),(R Z6930 u118 118),(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3722,(R (R Z7509 u28 28) u88 88),Z3722,Z3722⟩⟩,⟨⟨Z889,Z5215,Z889,Z889⟩,⟨Z1789,(R Z6254 u98 98),Z1789,Z1789⟩,⟨(R Z3014 u90 90),(R Z7087 u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩,⟨(R Z4098 u76 76),(R (R Z7658 u28 28) u118 118),(R Z4098 u76 76),(R Z4098 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4444,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1082,(R (R Z5394 u103 103) u120 120),Z1082,Z1082⟩,⟨(R u108 Z2271 108),Z6720,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3253 127),Z7224,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4938 u76 76) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1285 u90 90),(R (R (R Z5563 u90 90) u103 103) u120 120),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2594,(R (R Z6827 u28 28) u118 118),Z2594,Z2594⟩,⟨Z3559,(R (R Z7360 u98 98) u118 118),Z3559,Z3559⟩⟩,⟨⟨Z690,Z5100,Z690,Z690⟩,⟨Z1497,(R Z5990 u98 98),Z1497,Z1497⟩,⟨Z2866,(R (R Z6972 u28 28) u98 98),Z2866,Z2866⟩,⟨Z3800,(R (R Z7542 u88 88) u110 110),Z3800,Z3800⟩⟩,⟨⟨Z948,(R Z5270 u100 100),Z948,Z948⟩,⟨(R u38 Z1875 38),(R (R Z6355 u28 28) u88 88),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u127 Z3062 127),(R Z7109 u28 28),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨(R Z4150 u100 100),(R (R Z7695 u98 98) u118 118),(R Z4150 u100 100),(R Z4150 u100 100)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4572 u100 100),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1107,Z5417,Z1107,Z1107⟩,⟨(R u38 Z2353 38),(R Z6746 u118 118),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3320,(R Z7246 u118 118),Z3320,Z3320⟩⟩,⟨⟨Z484,(R (R (R Z4969 u76 76) u90 90) u100 100),Z484,Z484⟩,⟨(R Z1314 u28 28),(R Z5586 u90 90),(R Z1314 u28 28),(R Z1314 u28 28)⟩,⟨Z2647,Z6848,Z2647,Z2647⟩,⟨Z3615,(R Z7421 u118 118),Z3615,Z3615⟩⟩,⟨⟨(R (R Z723 u80 80) u110 110),(R Z5135 u120 120),(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨Z1535,Z6070,Z1535,Z1535⟩,⟨(R u49 Z2932 49),Z7001,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3854,(R Z7577 u28 28),Z3854,Z3854⟩⟩,⟨⟨Z976,Z5298,Z976,Z976⟩,⟨(R u38 Z1944 38),Z6438,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u108 Z3111 108),(R (R Z7133 u98 98) u110 110),(R u108 Z3111 108),(R u108 Z3111 108)⟩,⟨(R Z4258 u90 90),(R Z7735 u98 98),(R Z4258 u90 90),(R Z4258 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4268,(R (R Z7744 u98 98) u110 110),(R u1 Z9 1)⟩,⟨Z986,Z5306,Z986,Z986⟩,⟨Z2084,(R Z6458 u28 28),Z2084,Z2084⟩,⟨Z3124,Z7139,Z3124,Z3124⟩⟩,⟨⟨(R u1 Z211 1),(R Z4624 u103 103),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R Z1124 u88 88) u118 118),(R (R Z5428 u90 90) u120 120),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u38 Z2365 38),Z6751,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3352,(R Z7254 u98 98),Z3352,Z3352⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4978 u76 76) u90 90),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5640 u120 120),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2664,(R Z6861 u118 118),Z2664,Z2664⟩,⟨Z3620,(R Z7433 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5154 u100 100) u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1549 u90 90) u96 96),Z6098,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2952 113),Z7013,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3862,(R (R Z7595 u98 98) u118 118),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4310,(R Z7785 u118 118),(R u65 Z32 65)⟩,⟨(R Z1021 u88 88),(R (R Z5330 u90 90) u100 100),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2142,(R Z6534 u98 98),Z2142,Z2142⟩,⟨Z3175,Z7171,Z3175,Z3175⟩⟩,⟨⟨(R u72 Z276 72),Z4692,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1174,Z5488,Z1174,Z1174⟩,⟨(R u113 Z2528 113),(R Z6777 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3456,(R Z7293 u88 88),Z3456,Z3456⟩⟩,⟨⟨Z567,(R (R Z5055 u76 76) u120 120),Z567,Z567⟩,⟨Z1393,(R (R Z5787 u100 100) u120 120),Z1393,Z1393⟩,⟨(R u49 Z2706 49),(R Z6903 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3684,(R Z7488 u118 118),Z3684,Z3684⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5200 u103 103),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6182,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2990,(R Z7058 u98 98),Z2990,Z2990⟩,⟨(R Z3934 u100 100),(R (R Z7641 u28 28) u118 118),(R Z3934 u100 100),(R Z3934 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4394 u90 90),Z7841,(R u65 Z66 65)⟩,⟨Z1070,Z5361,Z1070,Z1070⟩,⟨(R Z2211 u44 44),Z6670,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R (R Z3225 u118 118) u128 128),(R (R Z7203 u28 28) u88 88),(R (R Z3225 u118 118) u128 128),(R (R Z3225 u118 118) u128 128)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4919 u76 76),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1254,(R (R Z5529 u90 90) u120 120),Z1254,Z1254⟩,⟨(R u49 Z2545 49),Z6807,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3510,(R (R Z7341 u28 28) u118 118),Z3510,Z3510⟩⟩,⟨⟨(R u79 Z648 79),(R Z5080 u103 103),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1479,(R Z5915 u98 98),Z1479,Z1479⟩,⟨(R u38 Z2769 38),(R Z6944 u118 118),(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3741,(R (R Z7518 u88 88) u110 110),Z3741,Z3741⟩⟩,⟨⟨(R Z912 u90 90),(R (R Z5227 u90 90) u103 103),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨Z1821,(R Z6302 u28 28),Z1821,Z1821⟩,⟨(R u63 Z3019 63),(R Z7095 u28 28),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨(R Z4116 u76 76),(R (R Z7674 u28 28) u110 110),(R Z4116 u76 76),(R Z4116 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4476 u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1087,(R Z5400 u120 120),Z1087,Z1087⟩,⟨Z2300,Z6731,Z2300,Z2300⟩,⟨(R u127 Z3261 127),(R Z7229 u28 28),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4946 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1295,(R (R Z5569 u90 90) u120 120),Z1295,Z1295⟩,⟨(R u49 Z2610 49),(R Z6835 u110 110),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3570,Z7387,Z3570,Z3570⟩⟩,⟨⟨Z695,(R (R Z5107 u90 90) u103 103),Z695,Z695⟩,⟨(R u32 Z1503 32),(R Z6022 u118 118),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2881,(R Z6981 u28 28),Z2881,Z2881⟩,⟨Z3826,(R (R Z7561 u88 88) u110 110),Z3826,Z3826⟩⟩,⟨⟨Z960,(R Z5276 u100 100),Z960,Z960⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z6378 u88 88),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R Z3093 u28 28),(R (R Z7116 u28 28) u118 118),(R Z3093 u28 28),(R Z3093 u28 28)⟩,⟨(R Z4180 u120 120),Z7709,(R Z4180 u120 120),(R Z4180 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4284 u103 103),(R Z7756 u98 98),(R u65 Z20 65)⟩,⟨Z999,(R Z5313 u90 90),Z999,Z999⟩,⟨Z2107,(R Z6482 u28 28),Z2107,Z2107⟩,⟨(R u63 Z3137 63),Z7146,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4644 u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1129,(R Z5440 u120 120),Z1129,Z1129⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6755,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3417,Z7262,Z3417,Z3417⟩⟩,⟨⟨Z512,(R (R (R Z5013 u76 76) u100 100) u103 103),Z512,Z512⟩,⟨Z1371,Z5692,Z1371,Z1371⟩,⟨Z2669,(R (R Z6879 u110 110) u118 118),Z2669,Z2669⟩,⟨Z3637,Z7441,Z3637,Z3637⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5169 u103 103) u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6118,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2958 113),(R Z7036 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3868,Z7602,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4322,(R Z7793 u110 110),(R u1 Z37 1)⟩,⟨Z1037,(R Z5335 u90 90),Z1037,Z1037⟩,⟨Z2146,(R Z6558 u98 98),Z2146,Z2146⟩,⟨Z3188,Z7177,Z3188,Z3188⟩⟩,⟨⟨(R u72 Z287 72),(R Z4724 u120 120),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R Z1180 u88 88),(R Z5496 u120 120),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u113 Z2532 113),Z6784,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3467,(R (R Z7308 u28 28) u88 88),Z3467,Z3467⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z5063 u100 100),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z5840 u120 120),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2738 113),Z6908,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3704,(R Z7500 u88 88),Z3704,Z3704⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5205 u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1723 38),Z6198,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2997,Z7071,Z2997,Z2997⟩,⟨(R Z4060 u76 76),(R (R Z7646 u28 28) u98 98),(R Z4060 u76 76),(R Z4060 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4413 u90 90),(R Z7852 u118 118),(R u1 Z91 1)⟩,⟨Z1075,(R Z5376 u100 100),Z1075,Z1075⟩,⟨(R u108 Z2218 108),(R Z6702 u118 118),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3232 63),(R Z7212 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),(R (R Z4927 u76 76) u100 100),(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1261,(R (R Z5544 u90 90) u100 100),Z1261,Z1261⟩,⟨(R u49 Z2549 49),Z6817,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3536,(R Z7349 u110 110),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z659 79),Z5086,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1483,Z5958,Z1483,Z1483⟩,⟨Z2806,(R Z6951 u88 88),Z2806,Z2806⟩,⟨Z3767,(R (R Z7522 u88 88) u98 98),Z3767,Z3767⟩⟩,⟨⟨Z917,(R Z5233 u90 90),Z917,Z917⟩,⟨(R (R Z1839 u40 40) u44 44),Z6326,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u63 Z3037 63),Z7099,(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z4128,(R (R Z7685 u28 28) u118 118),Z4128,Z4128⟩⟩⟩,⟨⟨⟨Z161,(R Z4504 u120 120),Z161,Z161⟩,⟨Z1091,Z5406,Z1091,Z1091⟩,⟨Z2340,Z6737,Z2340,Z2340⟩,⟨(R u63 (R u32 Z3268 32) 63),(R (R Z7236 u28 28) u118 118),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨Z463,(R (R Z4952 u76 76) u90 90),Z463,Z463⟩,⟨Z1305,(R (R Z5574 u90 90) u120 120),Z1305,Z1305⟩,⟨(R u113 Z2624 113),(R Z6839 u98 98),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3579,Z7396,Z3579,Z3579⟩⟩,⟨⟨Z703,(R (R Z5112 u90 90) u120 120),Z703,Z703⟩,⟨(R u32 Z1512 32),Z6042,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R Z2885 u40 40),Z6989,(R Z2885 u40 40),(R Z2885 u40 40)⟩,⟨Z3830,(R Z7565 u88 88),Z3830,Z3830⟩⟩,⟨⟨Z966,(R Z5290 u103 103),Z966,Z966⟩,⟨(R u38 Z1931 38),(R Z6398 u88 88),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R (R Z3097 u28 28) u44 44),(R Z7124 u110 110),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩,⟨Z4190,(R Z7727 u110 110),Z4190,Z4190⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4294,(R (R Z7765 u98 98) u110 110),(R u65 Z24 65)⟩,⟨Z1006,(R Z5319 u103 103),Z1006,Z1006⟩,⟨Z2122,(R Z6494 u98 98),Z2122,Z2122⟩,⟨(R u127 Z3152 127),Z7151,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4661 u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1141,Z5453,Z1141,Z1141⟩,⟨(R u49 Z2510 49),Z6763,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3433,Z7269,Z3433,Z3433⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z5029 u76 76) u103 103),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1381,(R (R (R Z5765 u100 100) u103 103) u120 120),Z1381,Z1381⟩,⟨Z2688,(R Z6883 u118 118),Z2688,Z2688⟩,⟨Z3649,(R Z7450 u98 98),Z3649,Z3649⟩⟩,⟨⟨(R u79 Z754 79),(R Z5180 u120 120),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u32 (R (R Z1628 u28 28) u31 31) 32),Z6138,(R u32 (R (R Z1628 u28 28) u31 31) 32),(R u32 (R (R Z1628 u28 28) u31 31) 32)⟩,⟨Z2972,Z7042,Z2972,Z2972⟩,⟨Z3878,(R Z7629 u110 110),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4350,(R Z7804 u110 110),(R u1 Z41 1)⟩,⟨Z1048,(R Z5342 u100 100),Z1048,Z1048⟩,⟨Z2156,Z6578,Z2156,Z2156⟩,⟨Z3197,(R Z7186 u118 118),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z315 15),Z4732,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u32 Z1191 32),Z5508,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u113 Z2536 113),(R Z6795 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3493,(R Z7317 u88 88),Z3493,Z3493⟩⟩,⟨⟨Z618,Z5068,Z618,Z618⟩,⟨Z1452,(R Z5854 u120 120),Z1452,Z1452⟩,⟨(R u113 Z2745 113),(R Z6918 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3718,(R (R Z7504 u28 28) u88 88),Z3718,Z3718⟩⟩,⟨⟨Z886,Z5209,Z886,Z886⟩,⟨Z1770,Z6222,Z1770,Z1770⟩,⟨Z3008,(R Z7084 u88 88),Z3008,Z3008⟩,⟨(R (R Z4084 u76 76) u100 100),(R (R Z7651 u28 28) u98 98),(R (R Z4084 u76 76) u100 100),(R (R Z4084 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4418 u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1079,(R Z5381 u100 100),Z1079,Z1079⟩,⟨(R u108 Z2225 108),Z6714,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3238 63),Z7216,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4935 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1280,(R (R Z5550 u90 90) u100 100),Z1280,Z1280⟩,⟨(R u113 Z2571 113),(R Z6821 u28 28),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3551,(R Z7356 u98 98),Z3551,Z3551⟩⟩,⟨⟨Z683,(R Z5092 u100 100),Z683,Z683⟩,⟨Z1494,Z5978,Z1494,Z1494⟩,⟨(R u127 Z2847 127),(R Z6959 u28 28),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3793,(R (R (R Z7529 u88 88) u98 98) u118 118),Z3793,Z3793⟩⟩,⟨⟨Z938,Z5256,Z938,Z938⟩,⟨Z1871,Z6346,Z1871,Z1871⟩,⟨(R u127 Z3051 127),Z7106,(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z4138,(R Z7689 u98 98),Z4138,Z4138⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4564 u100 100),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1095,Z5411,Z1095,Z1095⟩,⟨(R (R Z2344 u110 110) u111 111),Z6742,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3317,Z7240,Z3317,Z3317⟩⟩,⟨⟨Z475,(R Z4964 u76 76),Z475,Z475⟩,⟨(R Z1309 u28 28),(R Z5579 u90 90),(R Z1309 u28 28),(R Z1309 u28 28)⟩,⟨(R u113 Z2635 113),(R Z6845 u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3602,(R (R Z7409 u88 88) u118 118),Z3602,Z3602⟩⟩,⟨⟨(R (R Z719 u80 80) u110 110),(R Z5124 u120 120),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u32 Z1516 32),Z6058,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u49 Z2921 49),(R (R Z6997 u98 98) u110 110),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3847,(R (R Z7574 u28 28) u110 110),Z3847,Z3847⟩⟩,⟨⟨Z971,(R Z5295 u120 120),Z971,Z971⟩,⟨(R u38 Z1941 38),Z6414,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u108 Z3105 108),(R Z7128 u98 98),(R u108 Z3105 108),(R u108 Z3105 108)⟩,⟨(R Z4244 u120 120),Z7731,(R Z4244 u120 120),(R Z4244 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4303 u120 120),(R Z7772 u110 110),(R u65 Z28 65)⟩,⟨Z1016,Z5325,Z1016,Z1016⟩,⟨Z2134,Z6522,Z2134,Z2134⟩,⟨(R u127 Z3163 127),(R Z7167 u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z247,Z4672,Z247,Z247⟩,⟨(R Z1155 u31 31),(R Z5471 u100 100),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u49 Z2524 49),(R Z6769 u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3439,(R Z7289 u110 110),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z555 79),(R Z5041 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1388,(R Z5773 u100 100),Z1388,Z1388⟩,⟨(R Z2697 u100 100),Z6890,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3660,(R Z7459 u118 118),Z3660,Z3660⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z5193,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1659,(R Z6162 u118 118),Z1659,Z1659⟩,⟨Z2981,(R Z7051 u118 118),Z2981,Z2981⟩,⟨Z3882,(R Z7634 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4366,(R Z7815 u118 118),(R u1 Z45 1)⟩,⟨Z1057,Z5351,Z1057,Z1057⟩,⟨Z2172,(R Z6622 u118 118),Z2172,Z2172⟩,⟨Z3201,(R Z7192 u98 98),Z3201,Z3201⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),(R (R Z4911 u76 76) u100 100),(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨(R Z1205 u8 8),(R Z5515 u90 90),(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨Z2541,(R Z6803 u88 88),Z2541,Z2541⟩,⟨Z3500,Z7321,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z634 15),Z5073,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1469 u31 31),(R Z5867 u120 120),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2762,Z6931,Z2762,Z2762⟩,⟨Z3724,(R (R (R Z7510 u28 28) u88 88) u118 118),Z3724,Z3724⟩⟩,⟨⟨Z902,(R Z5219 u120 120),Z902,Z902⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z6278 u110 110),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R Z3015 u90 90),(R (R Z7091 u88 88) u110 110),(R Z3015 u90 90),(R Z3015 u90 90)⟩,⟨(R Z4100 u76 76),(R Z7659 u28 28),(R Z4100 u76 76),(R Z4100 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4450,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1083,(R Z5395 u103 103),Z1083,Z1083⟩,⟨(R u112 (R u108 Z2274 108) 112),(R Z6721 u98 98),(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨(R u127 Z3254 127),(R Z7225 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4939 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1286 u90 90),(R (R Z5564 u90 90) u103 103),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u49 Z2597 49),(R Z6828 u28 28),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3561,(R Z7361 u98 98),Z3561,Z3561⟩⟩,⟨⟨Z691,Z5101,Z691,Z691⟩,⟨Z1499,Z5994,Z1499,Z1499⟩,⟨Z2872,(R Z6973 u28 28),Z2872,Z2872⟩,⟨Z3810,(R Z7543 u88 88),Z3810,Z3810⟩⟩,⟨⟨Z949,(R Z5271 u100 100),Z949,Z949⟩,⟨(R u38 Z1879 38),(R Z6358 u88 88),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u127 Z3063 127),(R Z7110 u28 28),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨(R Z4152 u100 100),(R Z7696 u98 98),(R Z4152 u100 100),(R Z4152 u100 100)⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4578 u100 100) u120 120),Z194,Z194⟩,⟨Z1108,(R Z5418 u90 90),Z1108,Z1108⟩,⟨Z2355,Z6747,Z2355,Z2355⟩,⟨Z3324,Z7247,Z3324,Z3324⟩⟩,⟨⟨Z492,(R (R (R Z4971 u76 76) u90 90) u103 103),Z492,Z492⟩,⟨Z1341,(R Z5610 u100 100),Z1341,Z1341⟩,⟨Z2653,(R Z6854 u118 118),Z2653,Z2653⟩,⟨Z3616,(R Z7423 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u15 Z726 15),Z5137,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1536,Z6078,Z1536,Z1536⟩,⟨(R u113 Z2940 113),Z7006,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3858,(R Z7584 u110 110),Z3858,Z3858⟩⟩,⟨⟨Z977,(R Z5300 u120 120),Z977,Z977⟩,⟨(R Z1998 u40 40),(R Z6442 u118 118),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z3112,(R Z7134 u98 98),Z3112,Z3112⟩,⟨(R Z4260 u90 90),(R (R Z7737 u98 98) u110 110),(R Z4260 u90 90),(R Z4260 u90 90)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29251 ok29251)
