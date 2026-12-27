import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s38283 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440955) (lf 7305712368694143107080) (lf 90117)) (node (lf 8486322024707362447522) (lf 113260637323342) (lf 9002893911361545863218) (lf 8486322024707362447522)) (node (lf 5436399685) (lf 7896071249239915102252) (lf 5436399685) (lf 5436399685)) (node (lf 15369543845) (lf 882810540257738772) (lf 15369543845) (lf 15369543845))) (node (node (lf 5033517067) (lf 3375473) (lf 9002776796880513089548) (lf 5033517067)) (node (lf 12684992683) (lf 1008898681950502928) (lf 7674755369545411149892) (lf 12684992683)) (node (lf 6510223439) (lf 9298140897932261146678) (lf 6510223439) (lf 6510223439)) (node (lf 1990771) (lf 1004417077253636134) (lf 1990771) (lf 1990771))) (node (node (lf 117108525670547) (lf 837759151358033948) (lf 936830091722686484) (lf 117108525670547)) (node (lf 7852236857) (lf 6346436651858344083484) (lf 7852236857) (lf 7852236857)) (node (lf 65426780905495) (lf 9150566961834990714964) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980599027) (lf 882808887433527356) (lf 16980599027) (lf 16980599027))) (node (node (lf 778273) (lf 981880387217866798) (lf 7305757420083579682852) (lf 778273)) (node (lf 8389140541) (lf 8264916056523206393896) (lf 8389140541) (lf 8389140541)) (node (lf 16980353237) (lf 1004423672310235144) (lf 16980353237) (lf 16980353237)) (node (lf 8658067553) (lf 945870277333106768) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1597579) (lf 3211591) (lf 8560136001704948105224) (lf 1597579)) (node (lf 31338833158153) (lf 1135023665269669972) (lf 1098981670956531768) (lf 31338833158153)) (node (lf 12175328519691862294538) (lf 963864885774172204) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584161893) (lf 1044916484390510612) (lf 7584161893) (lf 7584161893))) (node (node (lf 9887652997285959254020) (lf 3391869) (lf 9002857861673805905932) (lf 9887652997285959254020)) (node (lf 1071961176664260750) (lf 837765192095219728) (lf 7748569368537659473990) (lf 1071961176664260750)) (node (lf 102158438020456222141603906) (lf 1008908578629353530) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121131093) (lf 1004413778987139114) (lf 8121131093) (lf 8121131093))) (node (node (lf 10134659209) (lf 107212853608476) (lf 8117450179329202356244) (lf 10134659209)) (node (lf 855784546461073558) (lf 774704905331245084) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16711950551) (lf 1135024762163953750) (lf 16711950551) (lf 16711950551)) (node (lf 14020088513050675216444) (lf 891820491177246788) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1826971) (lf 954863187500105782) (lf 9002902910864219226148) (lf 1826971)) (node (lf 139101174472861) (lf 7822257249148155150376) (lf 139101174472861) (lf 139101174472861)) (node (lf 12986944728738600452128) (lf 860280996711710732) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3187075) (lf 1098993765584724050) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000343173) (lf 3162451) (lf 9002947931467330224136) (lf 10000343173)) (node (lf 127554691563656) (lf 1135026965952036954) (lf 990907372917112888) (lf 127554691563656)) (node (lf 1810635) (lf 837765195719196718) (lf 1810635) (lf 1810635)) (node (lf 13355992209000575352874) (lf 1004410480049553444) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 11745222795) (lf 94568939094032) (lf 6272631656766815633428) (lf 11745222795)) (node (lf 4362444817) (lf 963875879145439248) (lf 9002956978249003581520) (lf 4362444817)) (node (lf 1744981) (lf 9298140903429819285568) (lf 1744981) (lf 1744981)) (node (lf 8121147479) (lf 891817741525762098) (lf 8121147479) (lf 8121147479))) (node (node (lf 12550627475) (lf 1008913530189774888) (lf 9002947938064399990804) (lf 12550627475)) (node (lf 33539064487979) (lf 864776897878818844) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956933029675210) (lf 120959097626716) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445872513900345000124) (lf 1098986074036666436) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1581217) (lf 954870335869190202) (lf 8560136018197622521894) (lf 1581217)) (node (lf 1581121) (lf 954855487496159272) (lf 1581121) (lf 1581121)) (node (lf 106994141370981130044981282) (lf 891789698409218060) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326229) (lf 7305541231908302716936) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11208302727) (lf 3490139) (lf 7231862344203410636812) (lf 11208302727)) (node (lf 8633913990596238000266) (lf 927827290380009488) (lf 7674755365147364638780) (lf 8633913990596238000266)) (node (lf 100949364644900102929465358) (lf 1008901981559586862) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2072749) (lf 1098983323445657636) (lf 2072749) (lf 2072749))) (node (node (lf 5570453523) (lf 119857706909712) (lf 9002758786880050085908) (lf 5570453523)) (node (lf 1089973376620322978) (lf 116555749425168) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 121510330785941) (lf 9298122896727891165262) (lf 121510330785941) (lf 121510330785941)) (node (lf 13872528070710259515448) (lf 108864469516344) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 103914386186389) (lf 94568939651116) (lf 801730897383931940) (lf 103914386186389)) (node (lf 9224227824150620029082) (lf 9150566931048665137180) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12839492374438441861204) (lf 122604673761288) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2105567) (lf 1098987168514957382) (lf 2105567) (lf 2105567))) (node (node (lf 1026915284316102818) (lf 981891934036115520) (lf 7305793452179133595690) (lf 1026915284316102818)) (node (lf 1613893) (lf 8043564137036567134252) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 1099000914021089292) (lf 1876069) (lf 1876069)) (node (lf 3162411) (lf 738665109437841416) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375425) (lf 846751500763332616) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 1135020368882270286) (lf 8117477217419641045042) (lf 1384489)) (node (lf 5436399625) (lf 9150449846254446313516) (lf 5436399625) (lf 5436399625)) (node (lf 6912794663) (lf 1004411578487455764) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624254603) (lf 3482023) (lf 846753699786588172) (lf 13624254603)) (node (lf 11611185293) (lf 783720896249823248) (lf 8117504248913009967172) (lf 11611185293)) (node (lf 53331750412305) (lf 8043645209526441345082) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846332147) (lf 1044957720237375526) (lf 16846332147) (lf 16846332147))) (node (node (lf 117108525670533) (lf 927831143905607708) (lf 1098959680723943444) (lf 117108525670533)) (node (lf 4093943829) (lf 7084306414808068325404) (lf 4093943829) (lf 4093943829)) (node (lf 12618104422856248573974) (lf 9298167936022699835476) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846315739) (lf 1004413780195098684) (lf 16846315739) (lf 16846315739))) (node (node (lf 188431) (lf 95668451278894) (lf 8117414159328276348964) (lf 188431)) (node (lf 4094009373) (lf 6715398561528040243240) (lf 4094009373) (lf 4094009373)) (node (lf 9298167940976811344028) (lf 1098983321566609416) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8658034753) (lf 1004423677142073424) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1089541) (lf 3457353) (lf 7748515291257270468616) (lf 1089541)) (node (lf 7046897705) (lf 1008923975214694486) (lf 990899676335603768) (lf 7046897705)) (node (lf 13893197963) (lf 9298140892434703007788) (lf 13893197963) (lf 13893197963)) (node (lf 8121032745) (lf 1099000914557960212) (lf 8121032745) (lf 8121032745))) (node (node (lf 11610988683) (lf 3506557) (lf 8560172032700990390284) (lf 11610988683)) (node (lf 4362461229) (lf 981880382318559248) (lf 8117513257211776352326) (lf 4362461229)) (node (lf 102158438020456222074355730) (lf 927847083871420480) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 139104664576213) (lf 990885382885965866) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1319061) (lf 774711505823563816) (lf 7674737328758622568468) (lf 1319061)) (node (lf 9076653868811560468630) (lf 7822203199355556839452) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843413) (lf 1117012562409291866) (lf 1843413) (lf 1843413)) (node (lf 16980599005) (lf 909834883244310596) (lf 16980599005) (lf 16980599005))) (node (node (lf 1564815) (lf 981891933365026870) (lf 8560226089090658467876) (lf 1564815)) (node (lf 1135012671898730652) (lf 9297996775047603634216) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15101305041) (lf 801717705861644300) (lf 15101305041) (lf 15101305041)) (node (lf 3326211) (lf 1044957723861254236) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11074117765) (lf 3342675) (lf 9003001974662858768392) (lf 11074117765)) (node (lf 90067113590792198824411146) (lf 1135030262339436640) (lf 1098999263142838328) (lf 90067113590792198824411146)) (node (lf 14027366541) (lf 864786793483468846) (lf 14027366541) (lf 14027366541)) (node (lf 1925291) (lf 909817291058266148) (lf 1925291) (lf 1925291))) (node (node (lf 13892968591) (lf 100066497314832) (lf 7231862348601457147924) (lf 13892968591)) (node (lf 7583834153) (lf 1116998268757737488) (lf 8560280157574954451026) (lf 7583834153)) (node (lf 64327135158341) (lf 1135012667536048192) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130791) (lf 1004418177570586674) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698373275) (lf 1134999476013858856) (lf 9003001981259928535060) (lf 14698373275)) (node (lf 94905178124558541550600218) (lf 8265069172313467502620) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956382669815962) (lf 666607518017028104) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056863) (lf 1004413780866187334) (lf 1056863) (lf 1056863))) (node (node (lf 319523) (lf 981891933633462330) (lf 8560226090190170095654) (lf 319523)) (node (lf 96718788228421268288241696) (lf 8265123222106065813544) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1876163) (lf 936853735249412108) (lf 1876163) (lf 1876163)) (node (lf 3522845) (lf 6124985639985762959368) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208417415) (lf 3342685) (lf 7748371178268217606156) (lf 11208417415)) (node (lf 4094009387) (lf 1008892084880637968) (lf 8560226102284798001212) (lf 4094009387)) (node (lf 131405666967751) (lf 864791191529979958) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584210991) (lf 860285396503117862) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161191059) (lf 10939662352) (lf 801722101290909716) (lf 14161191059)) (node (lf 4094107699) (lf 1008923970718318608) (lf 4094107699) (lf 4094107699)) (node (lf 14832804037) (lf 1008919573745631310) (lf 14832804037) (lf 14832804037)) (node (lf 136905775554793) (lf 114362027737144) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 103914386137229) (lf 1135001675037114412) (lf 7674647265562168016932) (lf 103914386137229)) (node (lf 4362575931) (lf 9298167905236374257692) (lf 4362575931) (lf 4362575931)) (node (lf 139103322218715) (lf 882780300131205128) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056415) (lf 1004417079669555274) (lf 2056415) (lf 2056415))) (node (node (lf 1368103) (lf 107215269527616) (lf 8560181056392919564330) (lf 1368103)) (node (lf 1026937276495052932) (lf 9297942734051098345516) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852564549) (lf 860278798225293332) (lf 7852564549) (lf 7852564549)) (node (lf 3326251) (lf 7674584199774221926408) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 945830694041878536) (lf 1335429)) (node (lf 3825541159) (lf 981901277938794580) (lf 9002956961756329164850) (lf 3825541159)) (node (lf 7046995977) (lf 7896161321232462676012) (lf 7046995977) (lf 7046995977)) (node (lf 15638257831) (lf 936830092729516052) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624369291) (lf 3408249) (lf 990868890009927692) (lf 13624369291)) (node (lf 3154468903) (lf 927836086473162768) (lf 8560235113882099269700) (lf 3154468903)) (node (lf 7583965201) (lf 7896134307331279798330) (lf 7583965201) (lf 7583965201)) (node (lf 16577880243) (lf 860285396771553322) (lf 16577880243) (lf 16577880243))) (node (node (lf 1237139) (lf 963859940924637212) (lf 7674692292762348781588) (lf 1237139)) (node (lf 11363716799950966112276) (lf 9150341751067296202780) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 16577650887) (lf 8265123247394833252438) (lf 16577650887) (lf 16577650887)) (node (lf 16846119099) (lf 1004418178241675324) (lf 16846119099) (lf 16846119099))) (node (node (lf 1319067) (lf 1135002774548742190) (lf 7674728330355460833316) (lf 1319067)) (node (lf 106115557187757) (lf 783718701655769128) (lf 106115557187757) (lf 106115557187757)) (node (lf 778327) (lf 666609717040283660) (lf 778327) (lf 778327)) (node (lf 17249050873) (lf 1098992666072973375) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4630585349) (lf 3244363) (lf 7674737322161552801800) (lf 4630585349)) (node (lf 128104447402149) (lf 1117010368419266646) (lf 945864778902454328) (lf 128104447402149)) (node (lf 129207314800843) (lf 1135001672419770412) (lf 129207314800843) (lf 129207314800843)) (node (lf 1117020816129425576) (lf 860285396368900132) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 11611119757) (lf 3408255) (lf 8117504218126684389388) (lf 11611119757)) (node (lf 3154452497) (lf 1135002771930857488) (lf 9003002008747719229510) (lf 3154452497)) (node (lf 133605361377491) (lf 954868681635692608) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104664461525) (lf 1098983323848310826) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1269787) (lf 878304193193394216) (lf 9002902902068126203924) (lf 1269787)) (node (lf 35737953558569) (lf 8043618171436002656284) (lf 35737953558569) (lf 35737953558569)) (node (lf 1794139) (lf 9298276029010826690656) (lf 1794139) (lf 1794139)) (node (lf 141304224719037) (lf 1004417079266902084) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 4362346525) (lf 1116999922186387510) (lf 8560280132286187012132) (lf 4362346525)) (node (lf 532543) (lf 8265006128515753967656) (lf 532543) (lf 532543)) (node (lf 15101206689) (lf 122604942196748) (lf 15101206689) (lf 15101206689)) (node (lf 3178765) (lf 1099005865245966440) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221798021) (lf 3408215) (lf 6936642381429482881036) (lf 13221798021)) (node (lf 96218878664843) (lf 138549404860528) (lf 7748515319844572790844) (lf 96218878664843)) (node (lf 1810629) (lf 8043735274921919152174) (lf 1810629) (lf 1810629)) (node (lf 16846250155) (lf 1004417077119418404) (lf 16846250155) (lf 16846250155))) (node (node (lf 5435957261) (lf 105564055535632) (lf 7748371182666264117268) (lf 5435957261)) (node (lf 11216124835160998084624) (lf 981897974504865808) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 51132995510293) (lf 8265096221399022469198) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880247) (lf 1044957721042681906) (lf 16577880247) (lf 16577880247))) (node (node (lf 51129237020685) (lf 878301994438541356) (lf 7674593222366639472676) (lf 51129237020685)) (node (lf 138001394393267) (lf 8265096193911231774748) (lf 138001394393267) (lf 138001394393267)) (node (lf 53332555816989) (lf 1004392885984198664) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007679) (lf 1004418178912763974) (lf 1007679) (lf 1007679))) (node (node (lf 1400995) (lf 1116999922454822970) (lf 9002812842170206535722) (lf 1400995)) (node (lf 565315) (lf 9150593959243499175976) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 1004418175020449804) (lf 1892547) (lf 1892547)) (node (lf 3178789) (lf 7305577260705321746440) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1122313) (lf 3440993) (lf 6936723446222775697420) (lf 1122313)) (node (lf 4094009381) (lf 774711497837576208) (lf 9002956967253887303740) (lf 4094009381)) (node (lf 131405532717199) (lf 8265096208204882935862) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943791) (lf 860290894061338662) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161240211) (lf 138551552344080) (lf 7674647256766074994708) (lf 14161240211)) (node (lf 4094058533) (lf 119854284357648) (lf 4094058533) (lf 4094058533)) (node (lf 14295802005) (lf 1135020364117442638) (lf 14295802005) (lf 14295802005)) (node (lf 17249018101) (lf 122610311200824) (lf 17249018101) (lf 17249018101))) (node (node (lf 6936696433977169445004) (lf 837765199141748782) (lf 891802890870915108) (lf 6936696433977169445004)) (node (lf 4094124077) (lf 6420241649148895789096) (lf 4094124077) (lf 4094124077)) (node (lf 16980353243) (lf 909832137216704520) (lf 16980353243) (lf 16980353243)) (node (lf 2023615) (lf 1004423676739420234) (lf 2023615) (lf 2023615))) (node (node (lf 100617059377319) (lf 954876381639639118) (lf 891810587452309554) (lf 100617059377319)) (node (lf 98531217821735768159698950) (lf 8264961094718503436332) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443580645) (lf 1004396185324437524) (lf 16443580645) (lf 16443580645)) (node (lf 3424565) (lf 747672308692598792) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335431) (lf 3260741) (lf 7305757404690416893960) (lf 1335431)) (node (lf 57728185999399) (lf 1008922877850550356) (lf 891816085010481208) (lf 57728185999399)) (node (lf 58829979639883) (lf 9150539918246993887276) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577781927) (lf 1004418175557320724) (lf 16577781927) (lf 16577781927))) (node (node (lf 24740957921293) (lf 3539321) (lf 7305757406889440149516) (lf 24740957921293)) (node (lf 131403384971407) (lf 94565516541968) (lf 9003056050843736145988) (lf 131403384971407)) (node (lf 1728595) (lf 9298113878533520130106) (lf 1728595) (lf 1728595)) (node (lf 9224480056519836713138) (lf 882810541734133802) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282159251) (lf 981891931620196380) (lf 9002857866071852417044) (lf 12282159251)) (node (lf 93696104730989123407855638) (lf 7084324429206577840156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798001593970114710) (lf 1008923971792142422) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020102025499227619420) (lf 1044957721713770556) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1826977) (lf 864791194952532022) (lf 7453376408669798318116) (lf 1826977)) (node (lf 139100906021037) (lf 8264961092519480180776) (lf 139100906021037) (lf 139100906021037)) (node (lf 1827031) (lf 1004392886252634124) (lf 1827031) (lf 1827031)) (node (lf 17249018049) (lf 990907373118521426) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 2483200005) (lf 3359055) (lf 9002902895471056437256) (lf 2483200005)) (node (lf 127554691580068) (lf 1008926176385433690) (lf 945870276460675128) (lf 127554691580068)) (node (lf 1712331) (lf 819750797209681966) (lf 1712331) (lf 1712331)) (node (lf 136355080077480) (lf 860290893927120932) (lf 136355080077480) (lf 136355080077480))) (node (node (lf 5301739535) (lf 89620666875920) (lf 8560280119092047478796) (lf 5301739535)) (node (lf 7583686673) (lf 864793387331960848) (lf 9003002010946742485066) (lf 7583686673)) (node (lf 8043744303020015894674) (lf 8265105220901695832128) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1117027414004498644) (lf 846774592856358962) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10537361555) (lf 954870334661230632) (lf 9002920916466635718676) (lf 10537361555)) (node (lf 8120705081) (lf 7600923335263932383260) (lf 8120705081) (lf 8120705081)) (node (lf 104576584825608357357895706) (lf 105015306608690) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980549853) (lf 1004423676336767044) (lf 16980549853) (lf 16980549853))) (node (node (lf 6510092321) (lf 878307492936286266) (lf 9002812839971183280166) (lf 6510092321)) (node (lf 1581247) (lf 8265069178910537269288) (lf 1581247) (lf 1581247)) (node (lf 942181) (lf 882810539720867852) (lf 942181) (lf 942181)) (node (lf 3326221) (lf 6272523563778688778248) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4764803079) (lf 3539287) (lf 9002677717688710758412) (lf 4764803079)) (node (lf 102816082649227) (lf 774704900767711248) (lf 7674737350748855124028) (lf 102816082649227)) (node (lf 1695823) (lf 8265105211006091182126) (lf 1695823) (lf 1695823)) (node (lf 1925293) (lf 990882084351082532) (lf 1925293) (lf 1925293))) (node (node (lf 3422724115) (lf 116559171977232) (lf 747678905762365460) (lf 3422724115)) (node (lf 133603213631667) (lf 1135020364117164048) (lf 133603213631667) (lf 133603213631667)) (node (lf 14295916741) (lf 8043744299713359953998) (lf 14295916741) (lf 14295916741)) (node (lf 9150697582724241866934) (lf 122608163455032) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 85837127663781805736280084) (lf 954870334929666092) (lf 7453250307880231714852) (lf 85837127663781805736280084)) (node (lf 138001260109995) (lf 8265105201110486532124) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725987057749) (lf 1004396184519131144) (lf 68725987057749) (lf 68725987057749)) (node (lf 115457138689183988937637950) (lf 1044943978019749958) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 88255274378863047984037892) (lf 927848738507571264) (lf 7231970447087142141994) (lf 88255274378863047984037892)) (node (lf 1614019) (lf 9298275998224501112872) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 1044912086343999500) (lf 1925283) (lf 1925283)) (node (lf 3162407) (lf 8559955857719852957704) (lf 3162407) (lf 3162407)))) (node (node (node (lf 92368171745412) (lf 3539297) (lf 7231889365801174908940) (lf 92368171745412)) (node (lf 103915460059301) (lf 864783491727163408) (lf 7674737355146901635140) (lf 103915460059301)) (node (lf 8781650092566125297806) (lf 8043744286519220420662) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1076488969238724782) (lf 1004411579695415334) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 5704491029) (lf 783715955829489692) (lf 846758097833099284) (lf 5704491029)) (node (lf 7852154917) (lf 1135030259721961488) (lf 7852154917) (lf 7852154917)) (node (lf 134704470204565) (lf 963886876006727764) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056315) (lf 134153237332024) (lf 2056315) (lf 2056315))) (node (node (lf 8117414155484147122316) (lf 927848737299611694) (lf 990882084149461028) (lf 8117414155484147122316)) (node (lf 68723570860077) (lf 7600833269868454576168) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709890928797) (lf 936823495659749384) (lf 123709890928797) (lf 123709890928797)) (node (lf 9445859000902036996286) (lf 1098989372571549770) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 127005875314855) (lf 981897979403911246) (lf 9002857882564526833714) (lf 127005875314855)) (node (lf 963883583311200390) (lf 7822257251347178405932) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1876165) (lf 122605479067668) (lf 1876165) (lf 1876165)) (node (lf 3506487) (lf 7305676339897124077576) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 155653) (lf 3506491) (lf 7674647250169005228040) (lf 155653)) (node (lf 8486285992611741450374) (lf 113262784806990) (lf 7674737345251296985138) (lf 8486285992611741450374)) (node (lf 7047012421) (lf 8043645201829859950636) (lf 7047012421) (lf 7047012421)) (node (lf 1892455) (lf 882786897200971796) (lf 1892455) (lf 1892455))) (node (node (lf 9597722763) (lf 3408241) (lf 6936777489418304241676) (lf 9597722763)) (node (lf 11611234445) (lf 92366493253648) (lf 8117477227315245695044) (lf 11611234445)) (node (lf 7583965263) (lf 9298167919530025418806) (lf 7583965263) (lf 7583965263)) (node (lf 7852679251) (lf 1004418176765280294) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537312389) (lf 878304192388087836) (lf 945837291111645204) (lf 10537312389)) (node (lf 3825508373) (lf 6420223628153316507676) (lf 3825508373) (lf 3825508373)) (node (lf 12618104422856248672326) (lf 9298140914424935563348) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16980599019) (lf 1004410481660166204) (lf 16980599019) (lf 16980599019))) (node (node (lf 221207) (lf 981891932828155950) (lf 7453331372673524531236) (lf 221207)) (node (lf 35738221912093) (lf 774711502401011752) (lf 35738221912093) (lf 35738221912093)) (node (lf 14832803997) (lf 1044940126038065160) (lf 14832803997) (lf 14832803997)) (node (lf 8658067521) (lf 1004418179583852624) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1335443) (lf 3293511) (lf 9002857859474782650376) (lf 1335443)) (node (lf 57728185999397) (lf 1135023667417153620) (lf 891820483057057848) (lf 57728185999397)) (node (lf 99740291233317385788735498) (lf 8265123224305089069100) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121098345) (lf 1044957719029415956) (lf 8121098345) (lf 8121098345))) (node (node (lf 9887652997286160605188) (lf 3416479) (lf 7305793435686459179020) (lf 9887652997286160605188)) (node (lf 1071961176664227982) (lf 864786790262095888) (lf 8117504250012521594950) (lf 1071961176664227982)) (node (lf 102157552558725185994768402) (lf 9298167921729048674362) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8389566549) (lf 936853737262678058) (lf 8389566549) (lf 8389566549))) (node (node (lf 1237141) (lf 1116999920441557020) (lf 8560172037099036901396) (lf 1237141)) (node (lf 1107989974220161190) (lf 9150359765465805717532) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1843415) (lf 1008926170815397978) (lf 1843415) (lf 1843415)) (node (lf 14020102025498824769596) (lf 891820484734795844) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1237135) (lf 954870335600754742) (lf 7674755351953225105444) (lf 1237135)) (node (lf 139100905906333) (lf 8264979106917989695528) (lf 139100905906333) (lf 139100905906333)) (node (lf 12987084341976450695200) (lf 765688908842614796) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3219847) (lf 1099000918718709842) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074084997) (lf 3195219) (lf 8117513223126915891208) (lf 11074084997)) (node (lf 1400875) (lf 123156241973344) (lf 1044950569250865208) (lf 1400875)) (node (lf 14832722061) (lf 7822284274044454305838) (lf 14832722061) (lf 14832722061)) (node (lf 1958123) (lf 891817740586237988) (lf 1958123) (lf 1958123))) (node (node (lf 13892706443) (lf 107213926793232) (lf 6567779561946705330196) (lf 13892706443)) (node (lf 7583834157) (lf 981890277923356688) (lf 8560280156475442823248) (lf 7583834157)) (node (lf 51132995625029) (lf 1008911877164236864) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147447) (lf 1004411580500721714) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698111123) (lf 92369916395560) (lf 8117513229723985657876) (lf 14698111123)) (node (lf 94902964506261946789871642) (lf 9298023790048298139676) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 8191345281055680184474) (lf 860264503768612872) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056891) (lf 1098986069003329604) (lf 1056891) (lf 1056891))) (node (node (lf 1843361) (lf 963872585778118714) (lf 7674728331454972461094) (lf 1843361)) (node (lf 4362575929) (lf 9150539916047970631720) (lf 4362575929) (lf 4362575929)) (node (lf 1892581) (lf 1004411577950584844) (lf 1892581) (lf 1892581)) (node (lf 3375389) (lf 7674476113383164837896) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355786375) (lf 3178845) (lf 7305649320498383061004) (lf 13355786375)) (node (lf 8633913991695749628042) (lf 954848888546885648) (lf 8560199080687033729084) (lf 8633913991695749628042)) (node (lf 100949364644900102929432590) (lf 1116988373153480750) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 138554170441900) (lf 1098968476817285156) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 10134659219) (lf 119859854393360) (lf 765693304271880212) (lf 10134659219)) (node (lf 1089971177395601554) (lf 1117009263874179088) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134704470319301) (lf 8265123242996786741326) (lf 134704470319301) (lf 134704470319301)) (node (lf 13872496543863466164280) (lf 122608834625592) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 121506572230805) (lf 107213927350316) (lf 6936777502612443775012) (lf 121506572230805)) (node (lf 9224227824150619963546) (lf 9298140883638609985564) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12839366271999406669852) (lf 846751503112175624) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2105535) (lf 1099000917913403462) (lf 2105535) (lf 2105535))) (node (node (lf 8412490009117514285188) (lf 1008911880586788928) (lf 7674728333653995716650) (lf 8412490009117514285188)) (node (lf 6778691653) (lf 8264925065921484406828) (lf 6778691653) (lf 6778691653)) (node (lf 7852597349) (lf 860277698713649172) (lf 7852597349) (lf 7852597349)) (node (lf 3195179) (lf 6936714436824497684488) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1106053) (lf 3408193) (lf 882780298319167496) (lf 1106053)) (node (lf 2751782949) (lf 963886879429279828) (lf 9002920932959310135346) (lf 2751782949)) (node (lf 7047012361) (lf 8043708252224643252268) (lf 7047012361) (lf 7047012361)) (node (lf 16040927463) (lf 909808494965243924) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476787339) (lf 3506545) (lf 882782497342423052) (lf 11476787339)) (node (lf 12684992653) (lf 819749693805658128) (lf 8560226106682844512324) (lf 12684992653)) (node (lf 62127843434513) (lf 8265006138411358617658) (lf 62127843434513) (lf 62127843434513)) (node (lf 16443662547) (lf 1098983323579875366) (lf 16443662547) (lf 16443662547))) (node (node (lf 954848892909928580) (lf 927848736091652124) (lf 7231970434992514236436) (lf 954848892909928580)) (node (lf 7852236837) (lf 7822176177757792567324) (lf 7852236837) (lf 7852236837)) (node (lf 14430134471) (lf 1117009263874408532) (lf 14430134471) (lf 14430134471)) (node (lf 16846315707) (lf 936853738470637628) (lf 16846315707) (lf 16846315707))) (node (node (lf 778263) (lf 107214061568046) (lf 8560136017098110894116) (lf 778263)) (node (lf 8389107757) (lf 6862972514117985091624) (lf 8389107757) (lf 8389107757)) (node (lf 1826911) (lf 1098953083654496264) (lf 1826911) (lf 1826911)) (node (lf 8657969249) (lf 1044949475577888848) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 872488965) (lf 3490121) (lf 8117450172732132589576) (lf 872488965)) (node (lf 7046766601) (lf 1008923977362178134) (lf 1044942872669356088) (lf 7046766601)) (node (lf 15772377291) (lf 1008900882047959084) (lf 15772377291) (lf 15772377291)) (node (lf 136904835915945) (lf 860278799299035172) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 95118293049477) (lf 3539325) (lf 7674737324360576057356) (lf 95118293049477)) (node (lf 3154485265) (lf 1008901980485435408) (lf 8560235114981610897478) (lf 3154485265)) (node (lf 120410953392339) (lf 7896161332227578953792) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104933028069) (lf 1004423674591936554) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1220745) (lf 783718705078321192) (lf 7748524305053594992660) (lf 1220745)) (node (lf 4362543159) (lf 783712104586002460) (lf 4362543159) (lf 4362543159)) (node (lf 2040021) (lf 1135026961187209306) (lf 2040021) (lf 2040021)) (node (lf 16980598973) (lf 1004413780731969604) (lf 16980598973) (lf 16980598973))) (node (node (lf 1826959) (lf 1008913531129298998) (lf 9002947946860493013028) (lf 1826959)) (node (lf 9298023808194401632412) (lf 7600923341861002149928) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 17248821469) (lf 1004400582834143244) (lf 17248821469) (lf 17248821469)) (node (lf 3211529) (lf 1098999263142838335) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221601413) (lf 3391829) (lf 9003056017858387312648) (lf 13221601413)) (node (lf 90068884478223274941366282) (lf 1135030264486920288) (lf 1099005860212703288) (lf 90068884478223274941366282)) (node (lf 1810641) (lf 9150449847353957941294) (lf 1810641) (lf 1810641)) (node (lf 16040943819) (lf 1004413778584485924) (lf 16040943819) (lf 16040943819))) (node (node (lf 927837190347636870) (lf 107214597963792) (lf 7305649324896429572116) (lf 927837190347636870)) (node (lf 7583637521) (lf 1135012667535654928) (lf 9003002015344788996178) (lf 7583637521)) (node (lf 46734814781461) (lf 9298276011418640646208) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130775) (lf 1004423675128807474) (lf 16712130775) (lf 16712130775))) (node (node (lf 8043618171440365453450) (lf 1135014319756378152) (lf 9003056024455457079316) (lf 8043618171440365453450)) (node (lf 94905178124557991190806554) (lf 927827292662120476) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1810525) (lf 1004384089891045384) (lf 1810525) (lf 1810525)) (node (lf 1007735) (lf 936857586962661446) (lf 1007735) (lf 1007735))) (node (node (lf 352291) (lf 1008913531397734458) (lf 9002956955159259398182) (lf 352291)) (node (lf 106115624304800) (lf 981877085260431400) (lf 106115624304800) (lf 106115624304800)) (node (lf 1876131) (lf 936825694683004940) (lf 1876131) (lf 1876131)) (node (lf 3359007) (lf 666607515399782408) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355901063) (lf 3318163) (lf 8117306059743079727116) (lf 13355901063)) (node (lf 3020251149) (lf 85769423388688) (lf 9002947960054632546364) (lf 3020251149)) (node (lf 114912858267791) (lf 9150449851752004452406) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449960527) (lf 1004400584578973734) (lf 7449960527) (lf 7449960527))) (node (node (lf 12013723795) (lf 13087146000) (lf 6936777493816350752788) (lf 12013723795)) (node (lf 3825623077) (lf 117655261069328) (lf 3825623077) (lf 3825623077)) (node (lf 16443482325) (lf 9150593980134220103758) (lf 16443482325) (lf 16443482325)) (node (lf 16712130805) (lf 114355585286200) (lf 16712130805) (lf 16712130805))) (node (node (lf 121506572181645) (lf 1135014320024813612) (lf 8560090981101837107236) (lf 121506572181645)) (node (lf 35738222026797) (lf 1116978477548830748) (lf 35738222026797) (lf 35738222026797)) (node (lf 123709890977949) (lf 1004410478170505224) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056383) (lf 945866978798223434) (lf 2056383) (lf 2056383))) (node (node (lf 88859811120685952419553314) (lf 1116999922857476160) (lf 8560226092389193351210) (lf 88859811120685952419553314)) (node (lf 1630279) (lf 7084369473998944649260) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 747678908379611156) (lf 7852564517) (lf 7852564517)) (node (lf 3178801) (lf 8117306057544056471560) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1044909887320424456) (lf 1597573)) (node (lf 2751782921) (lf 981901280086278228) (lf 9003001997752602951730) (lf 2751782921)) (node (lf 7047094281) (lf 8043735273822407524396) (lf 7047094281) (lf 7047094281)) (node (lf 16040911047) (lf 1004417076045676564) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624500363) (lf 3424633) (lf 1044912086343680012) (lf 13624500363)) (node (lf 7449468971) (lf 954857684640038928) (lf 9002956971651933814852) (lf 7449468971)) (node (lf 62128917192721) (lf 8043735281518988918842) (lf 62128917192721) (lf 62128917192721)) (node (lf 16846315731) (lf 105014769418282) (lf 16846315731) (lf 16846315731))) (node (node (lf 1237127) (lf 963877533110681628) (lf 7748479269057321205780) (lf 1237127)) (node (lf 1499191) (lf 9297915703657241051164) (lf 1499191) (lf 1499191)) (node (lf 14430036119) (lf 981902374027870294) (lf 14430036119) (lf 14430036119)) (node (lf 9298289549712696230074) (lf 990895278490615868) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1319063) (lf 1135014320159031342) (lf 7748515306650433257508) (lf 1319063)) (node (lf 106115557187741) (lf 9150368779262130241576) (lf 106115557187741) (lf 106115557187741)) (node (lf 778319) (lf 1004384090159480844) (lf 778319) (lf 778319)) (node (lf 17249050849) (lf 1098992671106433104) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1409392645) (lf 3260747) (lf 7748524298456525225992) (lf 1409392645)) (node (lf 128104447402121) (lf 1135024764781297750) (lf 1044943972181000248) (lf 128104447402121)) (node (lf 8634058124478159274122) (lf 6863008546213539004462) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 128108541542568) (lf 1004400584444756004) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 774704907278172292) (lf 3441023) (lf 8560226075896518934540) (lf 774704907278172292)) (node (lf 7583686697) (lf 864791188308672528) (lf 9003056051943247773766) (lf 7583686697)) (node (lf 133605092909203) (lf 9150539929242110165056) (lf 133605092909203) (lf 133605092909203)) (node (lf 9298276040563618513108) (lf 105015306289202) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 3959660571) (lf 864783498371137576) (lf 7674755343157132083220) (lf 3959660571)) (node (lf 66524816023607) (lf 8264979100320919928860) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398278219) (lf 1135043453861691504) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249050845) (lf 945863680263340100) (lf 17249050845) (lf 17249050845))) (node (node (lf 6509830173) (lf 1135007172595253302) (lf 9003001990056021557284) (lf 6509830173)) (node (lf 516155) (lf 864783494948585512) (lf 516155) (lf 516155)) (node (lf 9445746397716005126304) (lf 860290892316508172) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3195149) (lf 1099005860212703327) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7231862348606289805445) (lf 3424599) (lf 7674512144379207122956) (lf 7231862348606289805445)) (node (lf 129204361732267) (lf 138551552344176) (lf 8117450201319434911804) (lf 129204361732267)) (node (lf 1613965) (lf 8265096203806836424750) (lf 1613965) (lf 1613965)) (node (lf 15772246187) (lf 945860936114782244) (lf 15772246187) (lf 15772246187))) (node (node (lf 5435957257) (lf 107215269134352) (lf 8117306064141126238228) (lf 5435957257)) (node (lf 1466419) (lf 1008919572671741968) (lf 1466419) (lf 1466419)) (node (lf 64327672045589) (lf 954876378217087054) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577781975) (lf 1098983324385181746) (lf 16577781975) (lf 16577781975))) (node (node (lf 51131384569877) (lf 878304193461829676) (lf 8560036937906308562980) (lf 51131384569877)) (node (lf 103916399583387) (lf 954848890426392604) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718605909) (lf 860278797419986952) (lf 68725718605909) (lf 68725718605909)) (node (lf 974959) (lf 990900782491205702) (lf 974959) (lf 974959))) (node (node (lf 1466531) (lf 1135009371618508858) (lf 846770192461004842) (lf 1466531)) (node (lf 581699) (lf 9298167911833444024360) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 990868890211549196) (lf 1892515) (lf 1892515)) (node (lf 3227941) (lf 7674512142180183867400) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9740061023700435124228) (lf 3473761) (lf 7674593209172499939340) (lf 9740061023700435124228)) (node (lf 3020201997) (lf 783718697226534928) (lf 8560280145480326545468) (lf 3020201997)) (node (lf 131405532684431) (lf 954863184077553718) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040911055) (lf 1004406082137194534) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161436819) (lf 756694358065217564) (lf 7748434233061047418900) (lf 14161436819)) (node (lf 4094058517) (lf 1117012562409111568) (lf 4094058517) (lf 4094058517)) (node (lf 16443416725) (lf 9298276019115222040654) (lf 16443416725) (lf 16443416725)) (node (lf 16712114409) (lf 127556167467064) (lf 16712114409) (lf 16712114409))) (node (node (lf 8117288054694580748428) (lf 878304193596047406) (lf 909817289648832548) (lf 8117288054694580748428)) (node (lf 4094124061) (lf 6715389554328785485864) (lf 4094124061) (lf 4094124061)) (node (lf 14832853149) (lf 909801897895477256) (lf 14832853149) (lf 14832853149)) (node (lf 1958111) (lf 1044946177043005514) (lf 1958111) (lf 1958111))) (node (node (lf 96218610196615) (lf 954876383787122766) (lf 936846584397103154) (lf 96218610196615)) (node (lf 127008023109831) (lf 819749697698054188) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638241477) (lf 860285395295158292) (lf 15638241477) (lf 15638241477)) (node (lf 3359031) (lf 8560036922513145774088) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597575) (lf 3293509) (lf 7674692286165279014920) (lf 1597575)) (node (lf 3825541157) (lf 116559172206676) (lf 936852081955274808) (lf 3825541157)) (node (lf 12175328519692063694914) (lf 9298113870836938735660) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 15503777959) (lf 990873288258060308) (lf 15503777959) (lf 15503777959))) (node (node (lf 9887580933094851559428) (lf 3187075) (lf 7674692288364302270476) (lf 9887580933094851559428)) (node (lf 131403384938639) (lf 1116987273641295888) (lf 7674755370644922777670) (lf 131403384938639)) (node (lf 50033618231379) (lf 8043744288718243676218) (lf 50033618231379) (lf 50033618231379)) (node (lf 2007157) (lf 1004410480452206634) (lf 2007157) (lf 2007157))) (node (node (lf 14429642899) (lf 1008895937198424092) (lf 7305793440084505690132) (lf 14429642899)) (node (lf 93696104730989123407757334) (lf 7822194192156302082076) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101255893) (lf 9150593984532266614870) (lf 15101255893) (lf 15101255893)) (node (lf 14020102025499227619388) (lf 1098983325056270396) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1269911) (lf 878307492667850806) (lf 7674737337554715590692) (lf 1269911)) (node (lf 139100906021021) (lf 819747498674798632) (lf 139100906021021) (lf 139100906021021)) (node (lf 1827023) (lf 860278797688422412) (lf 1827023) (lf 1827023)) (node (lf 17248821441) (lf 1004423677276291154) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630683653) (lf 3440975) (lf 7748569334452799012872) (lf 4630683653)) (node (lf 1044928033423917192) (lf 119857707090010) (lf 990906273405468728) (lf 1044928033423917192)) (node (lf 14027415693) (lf 9150404811357684154414) (lf 14027415693) (lf 14027415693)) (node (lf 1925227) (lf 1004406082002976804) (lf 1925227) (lf 1925227))) (node (node (lf 5301723147) (lf 107212852920336) (lf 9003001976861882023948) (lf 5301723147)) (node (lf 4362444841) (lf 102262098051088) (lf 9003056054142271029322) (lf 4362444841)) (node (lf 8929188018558074372242) (lf 963875880890449984) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135041812513980628) (lf 1004406082942500914) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10537361547) (lf 963862690173468712) (lf 7748569341049868779540) (lf 10537361547)) (node (lf 8120639529) (lf 7822284264148849655836) (lf 8120639529) (lf 8120639529)) (node (lf 138003542139091) (lf 12818571320) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980549821) (lf 1044942878508122180) (lf 16980549821) (lf 16980549821))) (node (node (lf 1319069) (lf 927843788759089210) (lf 846767993437749286) (lf 1319069)) (node (lf 1564859) (lf 927833889731887144) (lf 1564859) (lf 1564859)) (node (lf 876647) (lf 882782499154460684) (lf 876647) (lf 876647)) (node (lf 3457297) (lf 630578718380752904) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4765048839) (lf 3359067) (lf 6272631652368769122316) (lf 4765048839)) (node (lf 6862972516324592599178) (lf 783712100156669968) (lf 8117459208518689669180) (lf 6862972516324592599178)) (node (lf 44535523139655) (lf 963865985285799982) (lf 44535523139655) (lf 44535523139655)) (node (lf 2072805) (lf 1004423674189283364) (lf 2072805) (lf 2072805))) (node (node (lf 5570207763) (lf 116561319460880) (lf 6936723450620822208532) (lf 5570207763)) (node (lf 133602945163411) (lf 963886874261880848) (lf 133602945163411) (lf 133602945163411)) (node (lf 16443416787) (lf 8265105228598277226574) (lf 16443416787) (lf 16443416787)) (node (lf 2039929) (lf 107764957872184) (lf 2039929) (lf 2039929))) (node (node (lf 85837127663781805736280076) (lf 963864889196724268) (lf 7674611236765148987428) (lf 85837127663781805736280076)) (node (lf 138001260109979) (lf 9298122869240100470812) (lf 138001260109979) (lf 138001260109979)) (node (lf 53332555767837) (lf 801715506838388744) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105595) (lf 1044943972181205062) (lf 2105595) (lf 2105595))) (node (node (lf 95119098552453) (lf 954870336271843392) (lf 7305757423382114566186) (lf 95119098552453)) (node (lf 1630403) (lf 6862972516317008347180) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 1044957718492545036) (lf 1990851) (lf 1990851)) (node (lf 3211559) (lf 9002677715489687502856) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1138699) (lf 3162467) (lf 7305676342096147333132) (lf 1138699)) (node (lf 95119232770189) (lf 927833887449874448) (lf 8117459212916736180292) (lf 95119232770189)) (node (lf 8781650092566125265038) (lf 8265105215404137693238) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584211049) (lf 909832139229970470) (lf 7584211049) (lf 7584211049))) (node (node (lf 10182981046450943836164) (lf 878297595318222876) (lf 882786895388934164) (lf 10182981046450943836164)) (node (lf 7852154901) (lf 136347495825424) (lf 7852154901) (lf 7852154901)) (node (lf 9003002017000365523092) (lf 9298122900026426048596) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389615707) (lf 134148203995192) (lf 8389615707) (lf 8389615707))) (node (node (lf 8117414157133615890572) (lf 954858789453594670) (lf 1044925280483213348) (lf 8117414157133615890572)) (node (lf 68723570860061) (lf 7822194198753371848744) (lf 68723570860061) (lf 68723570860061)) (node (lf 16980386013) (lf 1004417075240370184) (lf 16980386013) (lf 16980386013)) (node (lf 2105473) (lf 1098989367538212938) (lf 2105473) (lf 2105473))) (node (node (lf 100617059360903) (lf 981897981551394894) (lf 7305793456577180106802) (lf 100617059360903)) (node (lf 1035941177349128326) (lf 837764096207568940) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1876133) (lf 860290892853379092) (lf 1876133) (lf 1876133)) (node (lf 3522871) (lf 7674611221371986198536) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 90119) (lf 3522875) (lf 8560090965708674318344) (lf 90119)) (node (lf 8486322021408760414342) (lf 1117005970372755534) (lf 8560181060790966075442) (lf 8486322021408760414342)) (node (lf 4765294601) (lf 8265006130714777223212) (lf 4765294601) (lf 4765294601)) (node (lf 7047274567) (lf 1004410478975811604) (lf 7047274567) (lf 7047274567))) (node (node (lf 10403029131) (lf 3441009) (lf 7674647252368028483596) (lf 10403029131)) (node (lf 103915460010125) (lf 1116985074618007568) (lf 9002920942854914785348) (lf 103915460010125)) (node (lf 5436465169) (lf 1116992771199991862) (lf 5436465169) (lf 5436465169)) (node (lf 7718199347) (lf 990896932522786854) (lf 7718199347) (lf 7718199347))) (node (node (lf 14295474325) (lf 864780749122306076) (lf 990873288056438804) (lf 14295474325)) (node (lf 7852204069) (lf 6715371533333206204444) (lf 7852204069) (lf 7852204069)) (node (lf 12617996332616565440534) (lf 1008922872280514644) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16980599003) (lf 1004411581171810364) (lf 16980599003) (lf 16980599003))) (node (node (lf 221199) (lf 1008901984982138926) (lf 7674692301558441803812) (lf 221199)) (node (lf 68723839311917) (lf 9150359772062875484200) (lf 68723839311917) (lf 68723839311917)) (node (lf 139103053717661) (lf 1044909887320743944) (lf 139103053717661) (lf 139103053717661)) (node (lf 8658034801) (lf 990906280049344592) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1597587) (lf 3342663) (lf 7305793433487435923464) (lf 1597587)) (node (lf 57727112224777) (lf 981902377450422358) (lf 936856480001851448) (lf 57727112224777)) (node (lf 14698537163) (lf 981879284283686956) (lf 14698537163) (lf 14698537163)) (node (lf 66528037642281) (lf 1098983322371915796) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 95118293049483) (lf 3441021) (lf 7674728317161321299980) (lf 95118293049483)) (node (lf 8781505959233624260750) (lf 954858784151683088) (lf 8560226107782356140102) (lf 8781505959233624260750)) (node (lf 102158438002440724053245970) (lf 1135009369001164858) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104933028083) (lf 936842187357421610) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1237129) (lf 1134996726765027356) (lf 9002893894868871446548) (lf 1237129)) (node (lf 1107989974220161174) (lf 9297933718055750565916) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2040023) (lf 9150593986731289870426) (lf 2040023) (lf 2040023)) (node (lf 16980599029) (lf 1004411581708681284) (lf 16980599029) (lf 16980599029))) (node (node (lf 1564823) (lf 963877534855512118) (lf 8560199067492894195748) (lf 1564823)) (node (lf 864795044787617948) (lf 837761897184313384) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 106390194929471084095471648) (lf 1004396184787566604) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3285391) (lf 1044956072647655516) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221568645) (lf 3227987) (lf 9002956938666584981512) (lf 13221568645)) (node (lf 32438747504683) (lf 123158389456992) (lf 1098993765584617528) (lf 32438747504683)) (node (lf 1663117) (lf 7896071250339426730030) (lf 1663117) (lf 1663117)) (node (lf 2056427) (lf 1004411579561197604) (lf 2056427) (lf 2056427))) (node (node (lf 11745222791) (lf 95668450738192) (lf 738671706507608084) (lf 11745222791)) (node (lf 7583670289) (lf 1008911876090232848) (lf 9003002014245277368400) (lf 7583670289)) (node (lf 64327672045651) (lf 9298167925027583557696) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986667575) (lf 1004413779524010034) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550627467) (lf 1116985077504344104) (lf 9002956945263654748180) (lf 12550627467)) (node (lf 94905178124558541550665770) (lf 7896134290838605381660) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956933029675162) (lf 630578720997998600) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056887) (lf 1099000917779185732) (lf 1056887) (lf 1056887))) (node (node (lf 15101075617) (lf 963877535123947578) (lf 7748515307749944885286) (lf 15101075617)) (node (lf 4362543137) (lf 9298113868637915480104) (lf 4362543137) (lf 4362543137)) (node (lf 1925349) (lf 909832137485139980) (lf 1925349) (lf 1925349)) (node (lf 3391773) (lf 8559919828922833928200) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208351879) (lf 3244381) (lf 7453223273088327909388) (lf 11208351879)) (node (lf 1417261) (lf 963856087935844368) (lf 7748569363040101335100) (lf 1417261)) (node (lf 114912858300615) (lf 1135002771931398190) (lf 114912858300615) (lf 114912858300615)) (node (lf 1957999) (lf 1099000915631702052) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 123156241842192) (lf 6936741465019331723284) (lf 10403094675)) (node (lf 1089973376418857106) (lf 1135023662652096528) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 117112149942421) (lf 9150566958536455831630) (lf 117112149942421) (lf 117112149942421)) (node (lf 13872528070710259417144) (lf 111057050353720) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 103914386186381) (lf 1116987276527599660) (lf 7231925407792333471780) (lf 103914386186381)) (node (lf 9224227823600260169882) (lf 1008892085954936860) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12839492372788973043740) (lf 1004406080123928584) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2056439) (lf 936859785985917002) (lf 2056439) (lf 2056439))) (node (node (lf 1026913085091496068) (lf 1008913531800387648) (lf 8560172049193664806954) (lf 1026913085091496068)) (node (lf 11953940565910645915652) (lf 783720900679024684) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047258181) (lf 738671709124853780) (lf 7047258181) (lf 7047258181)) (node (lf 3244331) (lf 7231862342004387381256) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1138821) (lf 3440961) (lf 891787497708126216) (lf 1138821)) (node (lf 31338833174565) (lf 963886881576763476) (lf 8560226096787239862322) (lf 31338833174565)) (node (lf 7047094341) (lf 8265069181109560524844) (lf 7047094341) (lf 7047094341)) (node (lf 16577798375) (lf 1004413777510744084) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624270987) (lf 3252619) (lf 891789696731381772) (lf 13624270987)) (node (lf 846771849111306380) (lf 837764092583575568) (lf 9002947964452679057476) (lf 846771849111306380)) (node (lf 7584096337) (lf 864793390553235514) (lf 7584096337) (lf 7584096337)) (node (lf 16443662515) (lf 1098969576328912934) (lf 16443662515) (lf 16443662515))) (node (node (lf 1237015) (lf 954852741669879836) (lf 7305757411287486660628) (lf 1237015)) (node (lf 7852236821) (lf 8264898035527627112476) (lf 7852236821) (lf 7852236821)) (node (lf 16577650899) (lf 1135023662652325972) (lf 16577650899) (lf 16577650899)) (node (lf 16846250203) (lf 936852082962071612) (lf 16846250203) (lf 16846250203))) (node (node (lf 778255) (lf 1116988376039227438) (lf 9002857874867945439268) (lf 778255)) (node (lf 8389107741) (lf 7084333443002902364200) (lf 8389107741) (lf 8389107741)) (node (lf 794719) (lf 1099000913752653832) (lf 794719) (lf 794719)) (node (lf 8657969217) (lf 1044949469739343952) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1409359877) (lf 3162443) (lf 8560172030501967134728) (lf 1409359877)) (node (lf 57728185999369) (lf 117658683834454) (lf 1098986069003108408) (lf 57728185999369)) (node (lf 14698504331) (lf 9298167914032467279916) (lf 14698504331) (lf 14698504331)) (node (lf 136904835899561) (lf 1004393987374891044) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10537246853) (lf 3359103) (lf 8560181039900245147660) (lf 10537246853)) (node (lf 7583686701) (lf 95665028186128) (lf 9002956972751445442630) (lf 7583686701)) (node (lf 133605361361107) (lf 8043735284817523802176) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104933028053) (lf 1044940128319766570) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1319049) (lf 878301994170105896) (lf 8117459186528457113620) (lf 1319049)) (node (lf 3825655849) (lf 9297942725255005323292) (lf 3825655849) (lf 3825655849)) (node (lf 2040033) (lf 9298276025712291807322) (lf 2040033) (lf 2040033)) (node (lf 17249050869) (lf 936856487451033668) (lf 17249050869) (lf 17249050869))) (node (node (lf 8191210140627507527822) (lf 100066497790006) (lf 8117513238520078680100) (lf 8191210140627507527822)) (node (lf 1135011022429847708) (lf 7822284270745919422504) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 15101304993) (lf 105012756152332) (lf 15101304993) (lf 15101304993)) (node (lf 3227913) (lf 1098999263142862940) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074183301) (lf 3424597) (lf 6051198665889813790732) (lf 11074183301)) (node (lf 90068884532266470469812234) (lf 136350381572208) (lf 7305793462074738245692) (lf 90068884532266470469812234)) (node (lf 14832771213) (lf 9298023799943902789678) (lf 14832771213) (lf 14832771213)) (node (lf 16040943787) (lf 936853736860024868) (lf 16040943787) (lf 16040943787))) (node (node (lf 1140957193) (lf 102265520603152) (lf 7453223277486374420500) (lf 1140957193)) (node (lf 7583834129) (lf 954876376337989648) (lf 9003056058540317540434) (lf 7583834129)) (node (lf 64327135158293) (lf 7896161339924160348238) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130743) (lf 1044940128856637490) (lf 16712130743) (lf 16712130743))) (node (node (lf 1286173) (lf 783720904101576748) (lf 747687701855387684) (lf 1286173)) (node (lf 103916399648939) (lf 7896161312436369653788) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332555817045) (lf 860277697908342792) (lf 53332555817045) (lf 53332555817045)) (node (lf 1007727) (lf 936857580520210502) (lf 1007727) (lf 1007727))) (node (node (lf 1351843) (lf 102265521045562) (lf 9003056034351061729318) (lf 1351843)) (node (lf 1153027620231151776) (lf 9298140890235679752232) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1925351) (lf 1004417075508805644) (lf 1925351) (lf 1925351)) (node (lf 3490079) (lf 6936642379230459625480) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13356032135) (lf 3375457) (lf 8560027917512914272268) (lf 13356032135)) (node (lf 24741897609229) (lf 1116978477548142608) (lf 8117513251714218213436) (lf 24741897609229)) (node (lf 131405532717255) (lf 9298023804341949300790) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449731119) (lf 105014500982822) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161207443) (lf 136352529055760) (lf 7231925398996240449556) (lf 14161207443)) (node (lf 3825623061) (lf 1135024762163740688) (lf 3825623061) (lf 3825623061)) (node (lf 14832803989) (lf 9298167932724164952142) (lf 14832803989) (lf 14832803989)) (node (lf 16712130793) (lf 122609505796152) (lf 16712130793) (lf 16712130793))) (node (node (lf 121508719730837) (lf 819750800632234030) (lf 9002812838871671652388) (lf 121508719730837)) (node (lf 35738222026781) (lf 1134992876326748188) (lf 35738222026781) (lf 35738222026781)) (node (lf 14832853205) (lf 891817738707189768) (lf 14832853205) (lf 14832853205)) (node (lf 2023663) (lf 1004418179181199434) (lf 2023663) (lf 2023663))) (node (node (lf 88859811084653856798556166) (lf 1135012670153392192) (lf 9003001993354556440618) (lf 88859811084653856798556166)) (node (lf 5839118407) (lf 7822239236948668891180) (lf 5839118407) (lf 5839118407)) (node (lf 6778560549) (lf 1004393986301149204) (lf 6778560549) (lf 6778560549)) (node (lf 3211569) (lf 8560027915313891016712) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 1098953083654176776) (lf 1138823)) (node (lf 7046766631) (lf 1008922871206674467) (lf 9003056040948131495986) (lf 7046766631)) (node (lf 1477237857751449608) (lf 8265096202707324796972) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 16040911015) (lf 945860935041040404) (lf 16040911015) (lf 16040911015))) (node (node (lf 7453250302387237781643) (lf 3449251) (lf 1098955282677432332) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 963864884028997648) (lf 8560280149878373056580) (lf 96218744414351)) (node (lf 15101206735) (lf 8265096210403906191418) (lf 15101206735) (lf 15101206735)) (node (lf 16846315699) (lf 122606955462698) (lf 16846315699) (lf 16846315699))) (node (node (lf 1499287) (lf 981870486713819164) (lf 8117414150532183326740) (lf 1499287)) (node (lf 31339772796967) (lf 6420241642551826022428) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116164807) (lf 9150566962934502342742) (lf 135804116164807) (lf 135804116164807)) (node (lf 2072701) (lf 1004423675799896124) (lf 2072701) (lf 2072701))) (node (node (lf 1319055) (lf 837769597188259894) (lf 8560172045895129923620) (lf 1319055)) (node (lf 139101174472891) (lf 9297942731852075089960) (lf 139101174472891) (lf 139101174472891)) (node (lf 1843423) (lf 860277698176778252) (lf 1843423) (lf 1843423)) (node (lf 17249050817) (lf 1098992666073096272) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2483134469) (lf 3293515) (lf 8117459179931387346952) (lf 2483134469)) (node (lf 128104447385737) (lf 1135024766928781398) (lf 1098987168514752568) (lf 128104447385737)) (node (lf 14027415749) (lf 7084369475098456277038) (lf 14027415749) (lf 14027415749)) (node (lf 1117020816129425576) (lf 105014366765092) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1171471) (lf 3506559) (lf 9002947933666353479692) (lf 1171471)) (node (lf 4362461201) (lf 100063074762768) (lf 9002947967751213940810) (lf 4362461201)) (node (lf 133605361344659) (lf 9298113881832055013440) (lf 133605361344659) (lf 133605361344659)) (node (lf 1135043461982863588) (lf 122607492333618) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 6107144219) (lf 878307491728326696) (lf 7748542319452104507412) (lf 6107144219)) (node (lf 66524279136297) (lf 837755300114546716) (lf 66524279136297) (lf 66524279136297)) (node (lf 67626206978131) (lf 105013293342740) (lf 67626206978131) (lf 67626206978131)) (node (lf 17249050813) (lf 1004418178778546244) (lf 17249050813) (lf 17249050813))) (node (node (lf 4362346513) (lf 1135014320695902262) (lf 9003056033251550101540) (lf 4362346513)) (node (lf 516151) (lf 9150449844055423057960) (lf 516151) (lf 516151)) (node (lf 843877) (lf 846753702135431180) (lf 843877) (lf 843877)) (node (lf 3244301) (lf 1099005867393450088) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1105927) (lf 3473751) (lf 7748299120674179547148) (lf 1105927)) (node (lf 102815948431499) (lf 1135043458626453624) (lf 8560172059089269456956) (lf 102815948431499)) (node (lf 1810573) (lf 954858786031042606) (lf 1810573) (lf 1810573)) (node (lf 2072811) (lf 1004418176631062564) (lf 2072811) (lf 2072811))) (node (node (lf 82209907356971112272592904) (lf 113260637044752) (lf 8560027921910960783380) (lf 82209907356971112272592904)) (node (lf 3959873587) (lf 113257214492688) (lf 3959873587) (lf 3959873587)) (node (lf 64327135043605) (lf 9150539936938691559502) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781943) (lf 1099000916571226162) (lf 16577781943) (lf 16577781943))) (node (node (lf 51131384569869) (lf 864785697394393132) (lf 765702100364902436) (lf 51131384569869)) (node (lf 138001394393259) (lf 9298113862040845713436) (lf 138001394393259) (lf 138001394393259)) (node (lf 51133398294557) (lf 1004393985495842824) (lf 51133398294557) (lf 51133398294557)) (node (lf 974943) (lf 990900776048754758) (lf 974943) (lf 974943))) (node (node (lf 1351717) (lf 1135014320964337722) (lf 936842186350592042) (lf 1351717)) (node (lf 614467) (lf 1116985074618597416) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 1004423672578670604) (lf 1990891) (lf 1990891)) (node (lf 3309861) (lf 7748299118475156291592) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11342520455) (lf 3490145) (lf 765688906225369100) (lf 11342520455)) (node (lf 4094009357) (lf 819747494782369808) (lf 9003002003250161090620) (lf 4094009357)) (node (lf 8781650092566125297862) (lf 9150539923744552026166) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040911023) (lf 882810541465698342) (lf 16040911023) (lf 16040911023))) (node (node (lf 7748434236364146507923) (lf 878294296783290396) (lf 8560090972305744085012) (lf 7748434236364146507923)) (node (lf 7852236851) (lf 1135026961187029008) (lf 7852236851) (lf 7852236851)) (node (lf 134705007206597) (lf 8043744303011894837332) (lf 134705007206597) (lf 134705007206597)) (node (lf 17249018089) (lf 127550328922168) (lf 17249018089) (lf 17249018089))) (node (node (lf 8117414157133615939732) (lf 864786796906020910) (lf 936838887815708708) (lf 8117414157133615939732)) (node (lf 8389107771) (lf 6862963506918730334248) (lf 8389107771) (lf 8389107771)) (node (lf 139103053766813) (lf 1004413776705437704) (lf 139103053766813) (lf 139103053766813)) (node (lf 1958079) (lf 1044946171204460618) (lf 1958079) (lf 1958079))) (node (node (lf 127005338443943) (lf 963883580894396494) (lf 1098976173398360114) (lf 127005338443943)) (node (lf 127007486173319) (lf 9150404810258172526636) (lf 127007486173319) (lf 127007486173319)) (node (lf 15638241445) (lf 1004400583371014164) (lf 15638241445) (lf 15638241445)) (node (lf 3408183) (lf 6936741458422261956616) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204363) (lf 3342661) (lf 7748479262460251439112) (lf 1204363)) (node (lf 2751766537) (lf 116561319690324) (lf 990895278289027128) (lf 2751766537)) (node (lf 12175256455500754599946) (lf 8043744281021662281772) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 9076870068535266164902) (lf 1004423673115541524) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9887652990688889487364) (lf 3219847) (lf 8117414146134136815628) (lf 9887652990688889487364)) (node (lf 855780147877691534) (lf 1135001672419213328) (lf 7748542346939895201862) (lf 855780147877691534)) (node (lf 63228026216531) (lf 8265105217603160948794) (lf 63228026216531) (lf 63228026216531)) (node (lf 68727597867093) (lf 891817740988891178) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12282159239) (lf 1008913529384468508) (lf 7674728321559367811092) (lf 12282159239)) (node (lf 100617327796375) (lf 8043555121041219354652) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711868629) (lf 9298167937122211463254) (lf 16711868629) (lf 16711868629)) (node (lf 114852675792889672658288700) (lf 1098981670956818492) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1269903) (lf 927841589735833654) (lf 8117459195324550135844) (lf 1269903)) (node (lf 106115557073053) (lf 9150404808059149271080) (lf 106115557073053) (lf 106115557073053)) (node (lf 1843297) (lf 747674510333100044) (lf 1843297) (lf 1843297)) (node (lf 1157563659344150720) (lf 1044950569250971730) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 4630814725) (lf 3457359) (lf 8117504215927661133832) (lf 4630814725)) (node (lf 1044928033423917192) (lf 119859854573658) (lf 1044949469739221048) (lf 1044928033423917192)) (node (lf 1663173) (lf 7084387489496965791790) (lf 1663173) (lf 1663173)) (node (lf 8255266891) (lf 882810541331480612) (lf 8255266891) (lf 8255266891))) (node (node (lf 5301723143) (lf 92369915805712) (lf 9003056020057410568204) (lf 5301723143)) (node (lf 3020234769) (lf 927847081589604368) (lf 8117513262709334491216) (lf 3020234769)) (node (lf 8929206032956583854226) (lf 8265123235300205346880) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1135043461982748884) (lf 882810542271004722) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 12550643867) (lf 963877533915988008) (lf 8117504222524730900500) (lf 12550643867)) (node (lf 66524816023593) (lf 8043645193033766928412) (lf 66524816023593) (lf 66524816023593)) (node (lf 138003542139035) (lf 105015977697340) (lf 138003542139035) (lf 138003542139035)) (node (lf 139104664395965) (lf 1044942872669577284) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12953329821) (lf 927848738104918074) (lf 936839987327336486) (lf 12953329821)) (node (lf 1564855) (lf 8043735271623384268840) (lf 1564855) (lf 1564855)) (node (lf 942183) (lf 1004410478438940684) (lf 942183) (lf 942183)) (node (lf 3490065) (lf 6936606350433440595976) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9597689991) (lf 3391835) (lf 738667308461096972) (lf 9597689991)) (node (lf 8633913991695816810658) (lf 837755296490422288) (lf 8560181066288524214332) (lf 8633913991695816810658)) (node (lf 61028331806791) (lf 8265123225404600696878) (lf 61028331806791) (lf 61028331806791)) (node (lf 16980418733) (lf 1044940127917113380) (lf 16980418733) (lf 16980418733))) (node (node (lf 5570224147) (lf 117658683621392) (lf 7231871355800711905300) (lf 5570224147)) (node (lf 133603213598867) (lf 981901273039798288) (lf 133603213598867) (lf 133603213598867)) (node (lf 14295916693) (lf 963883577471844430) (lf 14295916693) (lf 14295916693)) (node (lf 66528306077753) (lf 107758515421240) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 85837127663781805736230924) (lf 963877534184423468) (lf 8560054952304818077732) (lf 85837127663781805736230924)) (node (lf 7010609527555859234970) (lf 8265123215508996046876) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725987057693) (lf 1004400582565707784) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105591) (lf 1044957722384859206) (lf 2105591) (lf 2105591))) (node (node (lf 125905692598437) (lf 963875884313002048) (lf 7674692304856976687146) (lf 125905692598437)) (node (lf 1663171) (lf 7084333445201925619756) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 1098983321835044876) (lf 1990819) (lf 1990819)) (node (lf 3227943) (lf 6125057697579801018376) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2885787659) (lf 3506539) (lf 7674611223571009454092) (lf 2885787659)) (node (lf 11611234469) (lf 954855485616750608) (lf 8560181070686570725444) (lf 11611234469)) (node (lf 8781650092016033906830) (lf 963870383332311094) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584161873) (lf 1004413778718703654) (lf 7584161873) (lf 7584161873))) (node (node (lf 10537312403) (lf 819744752848519196) (lf 891794094777892884) (lf 10537312403)) (node (lf 4094107685) (lf 138546787516432) (lf 4094107685) (lf 4094107685)) (node (lf 1761367) (lf 8265123246295321624660) (lf 1761367) (lf 1761367)) (node (lf 8389615675) (lf 134155384815672) (lf 8389615675) (lf 8389615675))) (node (node (lf 270359) (lf 954870335063883822) (lf 1098968476816965668) (lf 270359)) (node (lf 4362575917) (lf 7895981175048344272936) (lf 4362575917) (lf 4362575917)) (node (lf 15101304989) (lf 1004418174752014344) (lf 15101304989) (lf 15101304989)) (node (lf 8658067577) (lf 1099000918181838922) (lf 8658067577) (lf 8658067577))) (node (node (lf 127005875364007) (lf 1008919577168183374) (lf 7674728338052042227762) (lf 127005875364007)) (node (lf 1035945575395639430) (lf 7600923344060025405484) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547845) (lf 846758100181942292) (lf 16443547845) (lf 16443547845)) (node (lf 3359035) (lf 8560054936911655288840) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155655) (lf 3350935) (lf 9002812823478508863496) (lf 155655)) (node (lf 8486322024707295297670) (lf 1135020366734786638) (lf 9002902918560800620594) (lf 8486322024707295297670)) (node (lf 7047094343) (lf 864785693971841068) (lf 7047094343) (lf 7047094343)) (node (lf 7047274535) (lf 891794096455729172) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476770955) (lf 3457393) (lf 9002812825677532119052) (lf 11476770955)) (node (lf 12684992677) (lf 1134999473395925008) (lf 7748569367438147846212) (lf 12684992677)) (node (lf 62128917192783) (lf 7822284280641524072506) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577896691) (lf 1004423674323501094) (lf 16577896691) (lf 16577896691))) (node (node (lf 14295408773) (lf 878307490923020316) (lf 1044916484390191124) (lf 14295408773)) (node (lf 7852204053) (lf 6862945485923151052828) (lf 7852204053) (lf 7852204053)) (node (lf 12618104422856248672278) (lf 9150593983432754987092) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980598971) (lf 909830485197799484) (lf 16980598971) (lf 16980598971))) (node (node (lf 778267) (lf 1008913530592428078) (lf 7748479277853414228004) (lf 778267)) (node (lf 68723839311901) (lf 9297933724652820332584) (lf 68723839311901) (lf 68723839311901)) (node (lf 16980353181) (lf 1044957718224109576) (lf 16980353181) (lf 16980353181)) (node (lf 8658034785) (lf 990906273606893648) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 7158066364012550996100) (lf 3375433) (lf 7674728314962298044424) (lf 7158066364012550996100)) (node (lf 3825541129) (lf 981902379597906006) (lf 945863679390810168) (lf 3825541129)) (node (lf 15772278987) (lf 9150566939844758159404) (lf 15772278987) (lf 15772278987)) (node (lf 7584161833) (lf 1098959680724262932) (lf 7584161833) (lf 7584161833))) (node (node (lf 10537246859) (lf 3473789) (lf 8117450174931155845132) (lf 10537246859)) (node (lf 3154485289) (lf 963865983540641808) (lf 9002947965552190685254) (lf 3154485289)) (node (lf 102158438020455122562727954) (lf 7822347334334842257472) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 136905641320661) (lf 1004418177033715754) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10805747849) (lf 1135014318951071772) (lf 7453376399873705295892) (lf 10805747849)) (node (lf 1107989974220062870) (lf 7084333436405832597532) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16711950549) (lf 9298167939321234718810) (lf 16711950549) (lf 16711950549)) (node (lf 139105067245757) (lf 909834889686761540) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1826967) (lf 981884785264377910) (lf 8117504231320823922724) (lf 1826967)) (node (lf 1135012671898730668) (lf 9150422822457658785832) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 12987084341976450596896) (lf 860285394758287372) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3318163) (lf 1044956066809110620) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000375941) (lf 3277139) (lf 8560280116893024223240) (lf 10000375941)) (node (lf 25841543503883) (lf 1117015865977405536) (lf 1044956066809086008) (lf 25841543503883)) (node (lf 1712325) (lf 8265006131814288850990) (lf 1712325) (lf 1712325)) (node (lf 1925323) (lf 909832139095752740) (lf 1925323) (lf 1925323))) (node (node (lf 13892706439) (lf 107214061027344) (lf 6936714443421567451156) (lf 13892706439)) (node (lf 4362412049) (lf 105560632983568) (lf 9003056057440805912656) (lf 4362412049)) (node (lf 51132995624981) (lf 1116998268758130752) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130803) (lf 936846585403932722) (lf 16712130803) (lf 16712130803))) (node (node (lf 14698111115) (lf 1116999921246863400) (lf 8560280123490093989908) (lf 14698111115)) (node (lf 94905178124558541550665754) (lf 8043708243428550230044) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029609626) (lf 1004379691844468744) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056879) (lf 909835982755938374) (lf 1056879) (lf 1056879))) (node (node (lf 303139) (lf 981886984287633466) (lf 9002893904764476096550) (lf 303139)) (node (lf 8657575993) (lf 963862686750916648) (lf 8657575993) (lf 8657575993)) (node (lf 1990885) (lf 909804096918732812) (lf 1990885) (lf 1990885)) (node (lf 3490077) (lf 6051198663690790535176) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355835527) (lf 3277149) (lf 7674584201973245181964) (lf 13355835527)) (node (lf 3020251173) (lf 981870486713761808) (lf 8117504244514963456060) (lf 3020251173)) (node (lf 114912858300559) (lf 7822284278442500816950) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584211023) (lf 860280998456541222) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013707411) (lf 123158389325840) (lf 9002776801278559600660) (lf 12013707411)) (node (lf 8929061901273685835922) (lf 981902372551442448) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134704470319253) (lf 9298140911126400680014) (lf 134704470319253) (lf 134704470319253)) (node (lf 13872528070710125199416) (lf 122609103093816) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 88521223348365) (lf 1116999921515298860) (lf 7305712384087305895972) (lf 88521223348365)) (node (lf 1548349) (lf 9150593952646429409308) (lf 1548349) (lf 1548349)) (node (lf 15101305051) (lf 882810539452432392) (lf 15101305051) (lf 15101305051)) (node (lf 2056431) (lf 936859779543466058) (lf 2056431) (lf 2056431))) (node (node (lf 1026915284114751620) (lf 105564055928896) (lf 7674737340853250474026) (lf 1026915284114751620)) (node (lf 14295801989) (lf 9150368781461153497132) (lf 14295801989) (lf 14295801989)) (node (lf 7047258149) (lf 1004392886789505044) (lf 7047258149) (lf 7047258149)) (node (lf 3309867) (lf 7305649318299359805448) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204357) (lf 3506497) (lf 936823494652919816) (lf 1204357)) (node (lf 57727112241189) (lf 981901273039798307) (lf 9002947954557074407474) (lf 57727112241189)) (node (lf 5436383241) (lf 927836088755142700) (lf 5436383241) (lf 5436383241)) (node (lf 15638257863) (lf 936853735786283028) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476885643) (lf 3375481) (lf 936825693676175372) (lf 11476885643)) (node (lf 1433647) (lf 864785690750451728) (lf 8117513256112264724548) (lf 1433647)) (node (lf 6510223377) (lf 9298023806540972556346) (lf 6510223377) (lf 6510223377)) (node (lf 16577880275) (lf 1099000915765919782) (lf 16577880275) (lf 16577880275))) (node (node (lf 5838921751) (lf 954870333855924252) (lf 7453331363877431509012) (lf 5838921751)) (node (lf 7852040213) (lf 756690506821730332) (lf 7852040213) (lf 7852040213)) (node (lf 14430134423) (lf 9298276022413756923988) (lf 14430134423) (lf 14430134423)) (node (lf 16846250171) (lf 1004417078730031164) (lf 16846250171) (lf 16846250171))) (node (node (lf 86441664369572614215221262) (lf 1116999921649516590) (lf 7305793448880598712356) (lf 86441664369572614215221262)) (node (lf 68723570745373) (lf 8264925063722461151272) (lf 68723570745373) (lf 68723570745373)) (node (lf 778331) (lf 860268902083624972) (lf 778331) (lf 778331)) (node (lf 8657838145) (lf 1044957723055947856) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 2483101701) (lf 3195211) (lf 9002893888271801679880) (lf 2483101701)) (node (lf 92919941079177) (lf 117660831318102) (lf 936857579513495608) (lf 92919941079177)) (node (lf 15772246155) (lf 1116987273641852972) (lf 15772246155) (lf 15772246155)) (node (lf 136355080093924) (lf 860280998322323492) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 11610988677) (lf 3383707) (lf 7748569336651822268428) (lf 11610988677)) (node (lf 4362461225) (lf 1116988373152940048) (lf 8560280150977884684358) (lf 4362461225)) (node (lf 120410819158163) (lf 8265096213702441074752) (lf 120410819158163) (lf 120410819158163)) (node (lf 136905641205973) (lf 1044928579018416170) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 87970997764232) (lf 837761900606865448) (lf 8560181044298291658772) (lf 87970997764232)) (node (lf 8120639543) (lf 7084387479601361141788) (lf 8120639543) (lf 8120639543)) (node (lf 136354475983060) (lf 1135030259722092640) (lf 136354475983060) (lf 136354475983060)) (node (lf 141304224719069) (lf 936856481008582724) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 2214830097) (lf 107214598438966) (lf 9002956954059747770404) (lf 2214830097)) (node (lf 1135012671898615964) (lf 7896071247040891846696) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 17248821457) (lf 76972189745164) (lf 17248821457) (lf 17248821457)) (node (lf 3293449) (lf 1099000919389798492) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221666949) (lf 3359063) (lf 666609714423037964) (lf 13221666949)) (node (lf 102816082665643) (lf 136352529055856) (lf 7674728343549600366652) (lf 102816082665643)) (node (lf 1712269) (lf 927837188266770478) (lf 1712269) (lf 1712269)) (node (lf 16846250187) (lf 936838888822538276) (lf 16846250187) (lf 16846250187))) (node (node (lf 44531361882121) (lf 107214866432016) (lf 7674584206371291693076) (lf 44531361882121)) (node (lf 11215908652483279650832) (lf 963883575726948368) (lf 9003056064037875679324) (lf 11215908652483279650832)) (node (lf 64327672045637) (lf 8043735292514105196622) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880279) (lf 1044932977064927282) (lf 16577880279) (lf 16577880279))) (node (node (lf 33537050976269) (lf 878297596391964716) (lf 6936723459416915230756) (lf 33537050976269)) (node (lf 103916399648923) (lf 8043735265026314502172) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725987057755) (lf 738665112055087112) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007711) (lf 1004417079401119814) (lf 1007711) (lf 1007711))) (node (node (lf 1368227) (lf 107214866874426) (lf 6936777505910978658346) (lf 1368227)) (node (lf 140750441922720) (lf 1008898683024703528) (lf 140750441922720) (lf 140750441922720)) (node (lf 1990887) (lf 945832893937762316) (lf 1990887) (lf 1990887)) (node (lf 3522847) (lf 7231790284410349322248) (lf 3522847) (lf 3522847)))) (node (node (node (lf 7305658333200028598407) (lf 3408225) (lf 9002749775282748817420) (lf 7305658333200028598407)) (node (lf 33538124898317) (lf 1134992876326060048) (lf 8560235109484052758588) (lf 33538124898317)) (node (lf 113813078204559) (lf 8043735279319965663286) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943823) (lf 122606687027238) (lf 16040943823) (lf 16040943823))) (node (node (lf 12013756563) (lf 138549404860432) (lf 7305712375291212873748) (lf 12013756563)) (node (lf 7852204083) (lf 1008926169741606928) (lf 7852204083) (lf 7852204083)) (node (lf 16443416773) (lf 1117005965339525198) (lf 16443416773) (lf 16443416773)) (node (lf 141303956283625) (lf 122609640030264) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 121508719730829) (lf 878301994572759086) (lf 846766893926121508) (lf 121508719730829)) (node (lf 68723839311931) (lf 9298275991627431346204) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103053766869) (lf 1004411577682149384) (lf 139103053766869) (lf 139103053766869)) (node (lf 2023647) (lf 990902975072010314) (lf 2023647) (lf 2023647))) (node (node (lf 88859811120682653817520134) (lf 1135014321366990912) (lf 846774590507515954) (lf 88859811120682653817520134)) (node (lf 47834057990151) (lf 8043600165833586163756) (lf 47834057990151) (lf 47834057990151)) (node (lf 1908965) (lf 860280997248581652) (lf 1908965) (lf 1908965)) (node (lf 3244337) (lf 9002749773083725561864) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204359) (lf 3227973) (lf 7231970428395444469768) (lf 1204359)) (node (lf 31338833174537) (lf 1008922875703066708) (lf 882808885621522488) (lf 31338833174537)) (node (lf 1663051) (lf 954857686519414828) (lf 1663051) (lf 1663051)) (node (lf 16577781959) (lf 945837291984273428) (lf 16577781959) (lf 16577781959))) (node (node (lf 1155085) (lf 3506553) (lf 7231970430594467725324) (lf 1155085)) (node (lf 131403384971431) (lf 1008900880973791248) (lf 9003002007648207601732) (lf 131403384971431)) (node (lf 15034097870) (lf 954865383100809274) (lf 15034097870) (lf 15034097870)) (node (lf 16309182643) (lf 860290894329774122) (lf 16309182643) (lf 16309182643))) (node (node (lf 1761431) (lf 981874339434151964) (lf 8560136008302017871892) (lf 1761431)) (node (lf 65424633258007) (lf 6715389547731715719196) (lf 65424633258007) (lf 65424633258007)) (node (lf 118211661586583) (lf 9298140915524447191126) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329235005) (lf 1044940129527726140) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1564833) (lf 878304194132918326) (lf 9002893903664964468772) (lf 1564833)) (node (lf 103916399599773) (lf 7084369471799921393704) (lf 103916399599773) (lf 103916399599773)) (node (lf 1827035) (lf 738667311078342668) (lf 1827035) (lf 1827035)) (node (lf 17249018081) (lf 1099000918584492112) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4630618117) (lf 3342667) (lf 8560181037701221892104) (lf 4630618117)) (node (lf 92919873962120) (lf 1008926174237950042) (lf 1098989367538040888) (lf 92919873962120)) (node (lf 14832771275) (lf 7822239238048180518958) (lf 14832771275) (lf 14832771275)) (node (lf 136355080093864) (lf 122606552809508) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 3154255887) (lf 3539327) (lf 8117513225325939146764) (lf 3154255887)) (node (lf 7583834159) (lf 1116992771199516688) (lf 8117513259410799607882) (lf 7583834159)) (node (lf 8929206034056162730178) (lf 8043744292016778559552) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1135043461982863572) (lf 860290894866645042) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 6107389979) (lf 927848736896958504) (lf 8560199058696801173524) (lf 6107389979)) (node (lf 4362543145) (lf 9297996768450533867548) (lf 4362543145) (lf 4362543145)) (node (lf 104576584825608357357961242) (lf 122607492390962) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224522429) (lf 990899676537126980) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 6509830161) (lf 864793393975787578) (lf 6936777503711955402790) (lf 6509830161)) (node (lf 516143) (lf 9298023796645367906344) (lf 516143) (lf 516143)) (node (lf 876645) (lf 1004406080392364044) (lf 876645) (lf 876645)) (node (lf 3293453) (lf 6051162634893771505672) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2617319431) (lf 3490135) (lf 8559955859918876213260) (lf 2617319431)) (node (lf 129205167038635) (lf 756690501989793808) (lf 9002893916859104002108) (lf 129205167038635)) (node (lf 990906280788394124) (lf 9298113871936450363438) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16980467885) (lf 990896932388569124) (lf 16980467885) (lf 16980467885))) (node (node (lf 1204243) (lf 113262784528400) (lf 9002749779680795328532) (lf 1204243)) (node (lf 102816619585683) (lf 1117005965339246608) (lf 102816619585683) (lf 102816619585683)) (node (lf 12544308438262509879316) (lf 9298113889528636407886) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577650871) (lf 105015977410616) (lf 16577650871) (lf 16577650871))) (node (node (lf 85835946946058649289785356) (lf 878307491996762156) (lf 6936741473815424745508) (lf 85835946946058649289785356)) (node (lf 102816351084699) (lf 8043744272225569259548) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718605853) (lf 860280996443275272) (lf 68725718605853) (lf 68725718605853)) (node (lf 909407) (lf 1004423676470984774) (lf 909407) (lf 909407))) (node (node (lf 3020234789) (lf 927847087293972544) (lf 1098971775351849002) (lf 3020234789)) (node (lf 680003) (lf 1134999473396514856) (lf 680003) (lf 680003)) (node (lf 1925315) (lf 1044940126306500620) (lf 1925315) (lf 1925315)) (node (lf 3326245) (lf 8117233999950018412552) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11342520453) (lf 3514795) (lf 6936741460621285212172) (lf 11342520453)) (node (lf 33538124849165) (lf 837761893560287248) (lf 9003056046445689634876) (lf 33538124849165)) (node (lf 8191291231262545068174) (lf 9298113876334496874550) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040714415) (lf 1004410480183771174) (lf 16040714415) (lf 16040714415))) (node (node (lf 1220629) (lf 878296495806578716) (lf 9002812830075578630164) (lf 1220629)) (node (lf 3422855189) (lf 123152819290128) (lf 3422855189) (lf 3422855189)) (node (lf 134705007206549) (lf 8265105231896812109908) (lf 134705007206549) (lf 134705007206549)) (node (lf 1153058410315284712) (lf 127558314950712) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 8117414157133615939724) (lf 878307492130979886) (lf 945846087204667428) (lf 8117414157133615939724)) (node (lf 33539064438813) (lf 7084324435803647606824) (lf 33539064438813) (lf 33539064438813)) (node (lf 15101305045) (lf 936853734980976648) (lf 15101305045) (lf 15101305045)) (node (lf 1827007) (lf 1044957722653294666) (lf 1827007) (lf 1827007))) (node (node (lf 100616656707719) (lf 963883583041880142) (lf 7674692309255023198258) (lf 100616656707719)) (node (lf 1035945575865442498) (lf 7084387488397454164012) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 2007269) (lf 105013293023252) (lf 2007269) (lf 2007269)) (node (lf 3424567) (lf 7231889363602151653384) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335435) (lf 3162439) (lf 8117414143935113560072) (lf 1335435)) (node (lf 7046766629) (lf 1117009268907638868) (lf 1044938474622779448) (lf 7046766629)) (node (lf 12175328513094792527882) (lf 8265105209906579554348) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1908841) (lf 1044940126843371540) (lf 1908841) (lf 1908841))) (node (node (lf 9887652997286160605194) (lf 3375485) (lf 8560136003903971360780) (lf 9887652997286160605194)) (node (lf 1071961176664260774) (lf 819750793317302288) (lf 9002920943954426413126) (lf 1071961176664260774)) (node (lf 50033618214931) (lf 9298140900131284402234) (lf 50033618214931) (lf 50033618214931)) (node (lf 8389599349) (lf 909832139498405930) (lf 8389599349) (lf 8389599349))) (node (node (lf 14429905047) (lf 89620667564060) (lf 7748515297854340235284) (lf 14429905047)) (node (lf 135801968418983) (lf 8264916049926136627228) (lf 135801968418983) (lf 135801968418983)) (node (lf 1761493) (lf 1117010363386036310) (lf 1761493) (lf 1761493)) (node (lf 14020102025499227422780) (lf 1099000917242314812) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1564827) (lf 927848737836482614) (lf 8560181053094384680996) (lf 1564827)) (node (lf 139101174472877) (lf 7084387486198430908456) (lf 139101174472877) (lf 139101174472877)) (node (lf 12987084341976450695248) (lf 1004393985764278284) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3162371) (lf 1044957723190165586) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9463472261) (lf 3490127) (lf 8560226073697495678984) (lf 9463472261)) (node (lf 127554691580040) (lf 1135026963804553306) (lf 1098992666072973368) (lf 127554691580040)) (node (lf 13624713357) (lf 7822257252446690033710) (lf 13624713357) (lf 13624713357)) (node (lf 7181262891) (lf 882795693293994020) (lf 7181262891) (lf 7181262891))) (node (node (lf 5301985295) (lf 107213658325008) (lf 6125057704176870785044) (lf 5301985295)) (node (lf 7583670313) (lf 954868679756480528) (lf 8560235120479169036368) (lf 7583670313)) (node (lf 8929206034056095482002) (lf 981890279399964736) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023543) (lf 1004410480989077554) (lf 2023543) (lf 2023543))) (node (node (lf 14698127515) (lf 981891932425502760) (lf 8560226080294565445652) (lf 14698127515)) (node (lf 1531963) (lf 8265006121918684200988) (lf 1531963) (lf 1531963)) (node (lf 138003407855819) (lf 107764958093380) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980353213) (lf 1044957722250641476) (lf 16980353213) (lf 16980353213))) (node (node (lf 15100813469) (lf 954865386523361338) (lf 1044926379994841126) (lf 15100813469)) (node (lf 1564847) (lf 8265096200508301541416) (lf 1564847) (lf 1564847)) (node (lf 942187) (lf 891817738975625228) (lf 942187) (lf 942187)) (node (lf 3178773) (lf 7231754255613330292744) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10134560903) (lf 3440987) (lf 6936714439023520940044) (lf 10134560903)) (node (lf 8633859947400709554314) (lf 864776894657298448) (lf 9002902924058358759484) (lf 8633859947400709554314)) (node (lf 61028197556295) (lf 9298140893534214635566) (lf 61028197556295) (lf 61028197556295)) (node (lf 1876141) (lf 1044957720103157796) (lf 1876141) (lf 1876141))) (node (node (lf 5570256915) (lf 117660831105040) (lf 7748380189865518874644) (lf 5570256915)) (node (lf 837769598262853778) (lf 1008922871206674448) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 134705007206611) (lf 9150548944137946316878) (lf 134705007206611) (lf 134705007206611)) (node (lf 13872528070710259515496) (lf 122608700391480) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 86322065875085) (lf 981891932693938220) (lf 9002776810074652622884) (lf 86322065875085)) (node (lf 9224227824150620029098) (lf 981870488190664732) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718556701) (lf 105012487716872) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105583) (lf 1098987173548294214) (lf 2105583) (lf 2105583))) (node (node (lf 774711505958748292) (lf 963877535526600768) (lf 8560136020396645777450) (lf 774711505958748292)) (node (lf 1728707) (lf 7822203208151649861676) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 1098955282677751820) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309863) (lf 6567779555349635563528) (lf 3309863) (lf 3309863)))) (node (node (node (lf 5033271307) (lf 3285391) (lf 8560054939110678544396) (lf 5033271307)) (node (lf 103915460059277) (lf 963862685005709328) (lf 9002902928456405270596) (lf 103915460059277)) (node (lf 1712209) (lf 8265123229802647207990) (lf 1712209) (lf 1712209)) (node (lf 13577380161132323209296) (lf 936839988334166054) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 14295408787) (lf 878301993364799516) (lf 909808493555810324) (lf 14295408787)) (node (lf 4094107669) (lf 1135043453861691408) (lf 4094107669) (lf 4094107669)) (node (lf 65426781003847) (lf 981901274516242516) (lf 65426781003847) (lf 65426781003847)) (node (lf 8255135803) (lf 882810542942093372) (lf 8255135803) (lf 8255135803))) (node (node (lf 270351) (lf 963877534318641198) (lf 7231970443788607258660) (lf 270351)) (node (lf 4362575901) (lf 8043555127638289121320) (lf 4362575901) (lf 4362575901)) (node (lf 139103322218653) (lf 990866691188293640) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067569) (lf 945870283775557712) (lf 8658067569) (lf 8658067569))) (node (node (lf 6715398561535624495238) (lf 1008919579315667022) (lf 8560172053591711318066) (lf 6715398561535624495238)) (node (lf 8486466157489704943750) (lf 7822284272944942678060) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16443547813) (lf 1004406080929234964) (lf 16443547813) (lf 16443547813)) (node (lf 3391803) (lf 7231925392399170682888) (lf 3391803) (lf 3391803)))))))
set_option maxRecDepth 524288 in
private def p38283 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x78223ec59b08f9096e0e8825a84bf074412f425d83a209722a0c5970a8110ce1ee84328d7b074c35e44778b3611da23ac59b08e911ee2cd847a86470ef41914327877a0c9a194c3bd065112de1ef84b686cb0eec1b2435f87760d7a1aec3bb06b908160e782048403073c1004207839e081a130c1d104c14be604592f885bf074c16f42e383a60b8a25fc3df097d12e61ef84b883ff073c0ff43fd87b60ff228cc5990a310c861de8320864b0ef419252fb87764bea173c1d305cd0b860e982e085cb074c172426383a2098a1fdc3db07f50fde1ed83f687f30f6c1fc44bd87be12f21e5c3b9079515262cb85488a8b165c2a245438b2e150a2a3c5970a8d16ce2ca85b287ff0f6c1ff41e38bf6078a9d2c3df27494e2e0e8938aa7cb17fc9aa5379839a4de29b0c1bd26c14cd60e99334a6570ef499553e382c206b29f0c5f10c624f7e2e786b4a7bb1fe442bc87710ad1fde44a87f6a38f04f40b850dda1ba471a9edc1bd07994f660e083cca7af186430886f687ff01b430d83fea7ab074c383870105cd4f4e06280c1004d4f461de86cd022a0c928e2c58d0f1e168a86fc2bd057e2b1a25dc3df0975437686e90df09aa471286ec4cd099243729e7c1b106da04cc0ac53cd899a4a3a948c4d5099a4a429e5c7870b224f1424d885b10ba22bc451886d10a2168c0be8506a79317bc31a53c78f0e156c9da81b310f205643e4c8130f914f1609b86ff093614da9e1c70706bd169e2c685a687d301141f453c18b32165429753bf877a045419053bd8272009a9ddc1b30ab64ee62c687870b461b7c9dbc8711127225444953b58b1a06cc2ad85a2a76732c465d849b197d4ec63088630a397452494b84cb259512ee34b84baa38f43848e584cb238d49c688c92710996495a25dc0f30975078e024828903c50d861dd8360a75f06440cd812e8fd3201c3f453ad8332069c09753aba7424ea60dd819b02e94e9e0308204a74b165c2cc84b6a747186430a8778a74306ec097539f8572312a9cec3df01d212ea9cdc70706c14e661ef84ba8f5f21ac3d75397822a0c9a9cac3db0c1e0fea9c9d27f250a116c9465391839e1844100436387760d8a9c7c3bb0e0e0d8a9c6c13d02ed4e2e329809304c14e263be869f0e390a8e1df82a2a70f0ee40de83ca83cf07342ff81e68493072c03e8248a70b0a7c9c1c6750ce2177a1e7c79b079d4e0606880d31f754dfe3bf871c906b0f5431f883526fb072c040824ca6f707341429372903721ac40d53798c0201440f253778bfe1ad29bac04903bd4dce02481e6a6e317dc39d86b4a6df1cf49b6c4eb0d6d1f0640387c0a09306fc3b4875b092a15f42d95043a0864124264902aa6d74dac26984c720894dae82184cd20914da62e685cf0e254bf630d92fca6cf03e40ac53658bde18449a153638f3607141e6536187421e541e6535f8f060f229aec58d0f16124c2d2535ba6861e443bc535987b6166c2cc83fea6af02041255355839a01340f2535385660b24551535181e612fa18cc3b506314d3e018802b21494d362fa81e2a6970f6c03380c907fd4d26013811905b60c929a3c86f268b228c3e253438e061c042ef53418c9619e20f1c1cd03c5080e0e78202a5fb073c97e533f87721e641e7533d87720f3a23cc59b019211e299dc80f10eb21dc43a53398dfe04dc1a353378b2e0eec3888778a66b1a5c07982e282f71a1c2ef86c90d7105e60bc819102f51eae44e87aaa66708940ec5331843e099c0ec532f8166057c0b381aca65b087c0ec532b8dae047c192482d905a226c40a5329824e04840d653278bd200ec26a83e4a64b1a5438882e4a64720b444d87b0a6431ba43778778a63f06540c982a30eda0c9a98ec7050a894c6e2fa81e0a633021c05953178c5e4c5637686f50ef14c4e2ef86790d121de2071c0e501c606b223cc67708f10a861df82a0a623166c33b847ca5ef074c97b48478b3611e2411c7df10d6208a40fc89b10591e863d0881e8fc3226c3f04821822e06b23d2c7a5108d1e8e3d18820a61f18049834835883e1f9e3d387e68fb722743ed429d877e0a723d3c7a710694c363ed889d0fc54c2e27893088fb3226c3ec530987b20fa23f2c88d0fc94c1e0e681e6a60b03a426e810aa60721cc3ddc8890f75046608e8119004d4c060898111004d0f361dc83cca5ff1c1409f8544a5fb01b410252fb872606f41e64c6b8ffa22bc44f46bd81ce0b8a35bc6bd0b8e1ada5cecc6b06720cac19b8b9c98d74bec635832d17694bee197833b172d4be60e7829504b54bde073868d05c54bd60c9819b02ed4bce3b0875f07b60f7423e52e7827a04ec97352f1a5e24bcc8f982f5247d4bce18082e9241d4bc68fb921b05de49aa977c1cf0036174410352ed832a06740bb52e9a4920c2c8bc41d9838e0762972c1cf0b9e0b6410352dfa5ca4ba496f52dda5ba4bb417482fd22d14bb68fb82eb23094ba6974918d05d647e2972d2e506020ba417e916ca5d71d8c3ad813d06c14ba6177830522c525de96d89e911a60ae44bb52dba5b6262c15a88eaa5bf4b9496f52e781ce009c2ed82e4a5cb4b9417a830b22c14b968be82f123e94b8e15b92e1859a2a8296fd16f23de0be491052dda3e645d4178921aa5b70adc16688c6a5b31d8c3b092d780ca01a40d652d5856e0b3455752d3808e042a968c1b90791) (ReplayFast.packedGroup 6 0x4c22a77c677019211eaa04c13b01865022a57c10f295d53b6317823ca9d752fc96f54e9810e539e324825ea8cb0e6ca3254e5827a4e6aa71c32b156d538634686b8a9bf04ac11e457f8afe06fc9c64639826a15549b346378c6e170c31c54dd818a07ec15154db81fe041c01354d9807e02caa66d4cd02860b7aa6bc5f70d6952c633b94b0a9ab0a740d18328a99b4cd4a6682e0a9a7171c9bd54d18ca20982a67c6fb0e3d533634a8544a64b1d949928324a6ff15649bf54cb88c2532641e8872a98f02c41cb938ca98b04e40808172a98702c40b854c185aa4ce2a5fc0e705bd4dfe9bf935f26b952f616582c5170952ee9f494b9a6be1c72a10c781284152de9e982a2a96b0f7c1ee8542a96702c40828178a96303241514be785722f9aa57c6c5063152b623c938b27d9529e1779338885b10b40a38546a87b1094a53483ba87a20eaa55c79b0b6552a63848540a94f1d6c3af94a58a8e528e0ce8846a9431a8c07c9140a93f4cf4a4ec75d0ebe523aa4dc79b0aee16ca455c1330dfa22ac0ad5499808e02ca3e2c55d0f89525e12882a0a92b0ecc3fe87a9068e0434a49c2d3064952460ce8546a91b07c414f829d0eda5232a47c1f1054652360d18326a917186c03683fca8a30e44a285489849e4fb606493eca90f1ee440e54858e1e520e12b836280bf010402f8026a9034d7c9f4547f8c2e0ff2a06c705281951f627c9308a8f704fc2b58176a8f317142ea86b883c317fc0f054778bea4dcaa3ac04328e717ec983547190a621c2a37c4550b6551b642e886ea8d71f1c407541b8f26506aa34c84f10da169a1a4c1330691519e09c813b004d0d261bd8348a8cb04f49c754638d9e1de2a30c6910ef1517e02681e6a8bb0134983545b8ebe0a8aa2cc80f10ea169aa26c13d2899515e01b80a0a8ab15743c085a4a8a71e549ec5451a7b2513e127875b0ebe0d8c0ce9426a89b093ca13944b8ece0d8a1a4c6fd06915126324825ca88f17f4984544584e641f2410c5991041510e43f880a905320a44395441820603f4013543f84663f0aa1ec8530a11500605a8185280150ee09f940ca87304fca0553658f164d949ae5437853a0a8c3388260a86b068c097543382320c9a05fc0bf08c550c63888548a85f0fb4a16c6c5021e1422a15c115064950a6385814105ba0d92a13c24f0541509642d87c291571c7c3e4c7c91155508e0308202a8434d942d2541f8c22080aa0ec1c30b65506e0df857f0b6550662bd85b2a6a706fc9a954178c1e11d2a0ac5fb03c1504e09f8546a82304d42ab85398df614e2a07c82b115150362128546a7fb06cc9fe540b837604140b9540988520252a03c42508f15016212940382921c442a354018692090c15053ff808607929fed35d27f74d1c0ad53f9a67616929fbc66707da118a9fac04326614fce1f68414a7e3017c03c53ef826a1bec24d8536a7db19dc15053eb808617ec0f253cb8dfa1c7a9e2c7a510314e5e1c882e4a70b1bec29b53658e3e4d7e43f886e879f0ee41e75357818606b29a9c57d0b654d2602693318bea0792997c7cd10d9017e02e805f03594c7e0e0933ca5cf063c43d52d18086077a86fc7810aba4fa245bc0f30d2e0b9245ac00b002e042a459c87f0e4522c6023932e915f0ef49a448ad8d824f2a451c3bd272d22861df93848b471e1c2d1489d83a64b9a15dc2bb21bd226e2c793c4906b020441a489585964d4a446c1cf26c922261d8935e90ef18fc9ab486b832e4c7a430c5e7266109360e5824c8497072c125442387aa108a2d2c58d0b490c6e1da831a83df07240f741eb839207aa0f6c1c903d9107e1ea841e868b0ecc1a2481387624b421e4c3b107910f961e883e4894b0f5c25243f187a60fc2250c3d7094112a61eb84a889470f5c25145398b1e14e2230c59308c11f2e40987ca9023204c4084805902620123fdc8130ff5063e43b818e8f8f21dc3e3483f90ee20fa415c87710c11ef643b87bc900f21dc4154009900e00223ebc8070fad1ee640387b88f6f21ac3db48879112221a41ec889107920a64448828909b225442647f1912a1fc2429c89510a521fe45188a090bb228c42e484b9146212a3ffc8a30ffd1f3645787cc8f5322bc3d4485b915e216a427c8af109d20e645788388ffb22bc3fe47f3915e1fca433c87f10cd219644688649063223441847ef911a1fba3dac88d0f691fb644e87ec8b83226c2e0479f91361e7a420c89b10811d6645b875890fb22c43ac487b916a1d623e7c8b30eb11f3645687588c8321f432045c190f617020c7c7cd031d1f2e3e7818e8f531f2c0c740098f5200223cfc79f00111f160d9858d0b4a21bc45187c50266056445086fd0e3a21b445787fd05f60d1a1a5c3b306950d0e1d98342868f0ecc1a3434987660d2229bc58f0a6d140e2c885028a0f164428345058b221412284c5910a11118e2c98462883b0f5420e442187aa108220dc3d50835129e1eb84a6a7d316342d1459f8b1a167a2d0c58d0b4147160dc91c4a7870eec9e143e987b20fa298ec59726390f3e0e283cea74f073c9d3539b87764e6a9b9c1cd26e54dd60e69374a6bb06dc9ae537d8c7e4df29a8c69726a14c9e1e89326a64b074c992533987664ce298dc1cd26354f9e2f9930aa5ff15d497f429f877e0a7a152c3bf054907960e681e483bf07340ef41e1839a)) (q (ReplayFast.packedGroup 6 0x560422d863f27cf1ec440f841e9aef0924acc956f1aee111c21e93e71ada102c2098f4aa7cf350c2058dbe9aef566c1244d719b92034caba4d6d83521dd423d8d6d1aee4f9c6b8558f9ebe3534124956f0eea06a472e8e431c7a3654ac2c447087a11ec7268e4727cf116c9c8c67d01a22b527afcd4d049255bc7af95992b093d7e6a682492ade563c6a682492ade10442028f589ea70924132956b04e6099cad884531b41362634593989abf17c427793089a9b0ef412483bf272208cc0d28197025e0ef412483bf272208cc6c48d4d1ea60c146af4f539b1235342f583bd04920efc9c88209005e3d4c0ec83052b493d4e6a6802f1ebe36242f58249077a0efc308820700aa4e44104956f0faa1ebc40d93e7080a56d41f284cf1ea61134ad453e78faa1edc01782492ade3c84ad884091e5a113c6dc80cd2b5e02727afc249077a0efc308820700164f9a6a6c249077a0efc308820700164e4411982312ade390c6a693e71c7936261de8249077e1844103800b27ce362412483bd077e4e441188e3d1db63d0497b82eb1d79362612483bd077e18449c882331ebe56cc6c44f5f84921844ab784052b663d7aadbc5f10c5d56d6202840f1e9535362028d4cab6717c4ad355b184ca099cab58e98ab5f01f403f8e992afe3c9aad6c28d2b57192413155a980e610140668dbeab4f1bcc31755a584ca099cab58e92ab3755bc79095992b3509363f0824cab475664ab78403082235b2ad0d58b1d9955ae1dd83bd077e0974ab5825aab3f3ab4acec27d1b35566e2058d66ab3308bca9c5597ab2e179c2f28e3cab2f3cec2f68e5cab2b0b3415c8c42ab2717dc39c86b2ab23175435a4ec1ab163b0471e8ebd05d63b6a760d56f1d82561672e84031c853b8634580e909ce4e62760d56f1d8256141758ef308063b82ac7cd83080635b2ac2d58b2ade563cac24ec1ab1655bc17c8ec12b1f100c766558d85f23af2ac5c3bb077a0efcac4c2e105be173c00b8206ab0f0eec1de8f4126fa3af2ac2c3bb077a3b049be8f5eab07021c131558180fa0272abfc3bb077e55f6329809304c555ee31f841e9eff116c7c285331efd55e67c281511c1d55de13981d8aaeb1dd423f81a908f6375c6df8dc52ae7116c33e8ad4aae31dac0cf84d909d21512ab7c3bd077e55b630d806d040d55ae2e68015040d51f603f947caad3142cab1c06307f95586040863f0841550603f80a0aa77206c1f2547d8faa1edc0504e8b8d161aca742c3bb077a39d6079869705cd39c602793e69cdb1f4c04e4e6987760efcab04e2b80a237a630093089b370eec1df944884930eec1de953b2a8238ac12480291ce207747428d9b006e00cc73a8de9297e39b473482ef28fa3a2a742d5411cf638aa738c24900525504a398e2a84930924aa08e2b07760ee47428e71050e0e9a738cde91ce20eec1de95629d0b37a4aa08e2b07760ef47428e712ac70c341798e8b1cd24df634682e09d0b39ec1dd8197033e0ee4143873f2ac539ee2fd828926e50926aa08e2b009a51cc1248e8b077a0eeca5f8e692a8238ac14382f51ce1399e03e80a09aa7033404e4249aa8238ac02685ff260e0a246cd827d1cce01f41248265013a03340958d5284935504715804d0bfe4c1c13283bd077652fc7348197033e0ee43d887e12ad239c413e82891cce366c1a0937d049239ec2208e8502ee055459782b7070219845b65569aa8238ac02695678bfe554614393068fa71ed43e95541aaa25502aa9c04f2aa555962f99308aa2717c435c416b82d64b4a9eed3dd2a25558e0b983a4aac3021c12d55458be606940cb9544aabf04ac11b555d8a164e72aadc50b2ab3183c1fe55578d0a038425255558bfa13bc1f455538bfa51f2aa8c3bb077a0b84a5f868d1bd20c3c745554f87760ef417082df0b8e003c0f2554d89f2552e0279308aa9317f41f455478e760e9aaa2d3092a86013c09755438be60fa2a9fc7630ee21bdaa9dd53b1cd2550c715953f1d160bbc7365543aa76550673482eb1cd954fea9d8e6927ca37a41768e6caa7b010c2ff81e4aa770eec1de82e105be52fc2e3868d001e37a40f28e8b061e38aaa9cc3bd077e01840ff553787022222a9ac3b30dfa1f32a61c195033a530aa99c36f021e1b1416a832b063222243f988088967173c1fd84b2aa6307440e7829e959f54bc2478481159d54be574848519b512ce2598518a8c31a54a30552da20254ae91f830f22e9525e01393d3292d54a615082a304a607d42ef54cb8d821b7a42ac54f0df61e040d99455071a52e241ec1b70172532c2d3474781722154427883d10da118c3a39514aa4f07041e5552582921c442a254bb8f0252eaa91c1c328331e4ca0c552182661bf41a3551f87324e3aa55c1c5295554763c0854f0b49546e3c79514aa330e741e655178ebe4b641515515836e123c2d355138d8a043c18d55118aba056aa87c7f7100154363ff887caa174d7c39148ab86f622aaa84d509045608748bd5509a026087c7f0550790e221cc44988870dca1d4c33f55058aae155468453fb836604d42a893fb27d1540e361831aaa0353fc6148551164953fe2a7855d163953f608f8518a8431beca1054fb8d821b82a7cc0f101da06b2a7bc177271a04ec13054f5877604f40d654f3827a0d8a56bcad7090a12446774ad795f6120c56b54f18a52) (q (ReplayFast.packedGroup 6 0x3ea45ad8ef7034e1dbc17f830706060bb478c8fb51cbe3b4435886a927fe010c0f3822f073256e619382e0aa5f3ea477b81052b762d6ca9784f31f6954be3b487610d3656e25add52f0b32165c5ad55bb820a3ea477b87690ec216542cc85971a222d642ab8d1d09e63ed4adcc741060a56c6ac28e5e969b16542cc8597169a33747d495b11a2256e4acd8f9f0a66130c7bb843d1e7d56e671193ad09a613447da95491e7d56c67d485990b2e166c2a68cd92b622b9c24495b5889e3e3aad8c5991f5215342cb855b16ae06640d081732b36040c7cf84c3098a3cfca238fb499bb112c66e4b4dab62165c2cc8cf50b2a33dc0cc81a11f5215445a695b52b723ddc2998f9f2b36113c0b955b9887256d62cc859519ee166cad58cccab6316642cd8ccd0b2a33dc22595ab89023e3aad4c5990b2e153c2ac8cf4ab4b16642cb8cfb0a9a345a5adcd170aa22d6aa97c5990b2e153c2ae8b56959f16542cd8599159d33767c785950b32166ca978f8f091a16642cd848119b9351e6a38ddaab470a440f655a18bf64d52acdc5990b2e563aaccc68b2749563e07484b8a6a30f7c9a84dc38e7e05b42c44d9f9b860ffc6cf5585850e560e2fd945c9a8f16642cd84110806351c6e1957980c60fe2abac7810e4555ae5aa95478a9e2d3aa9dc71102920d8aa9cc1cf039a08e2a7ed3b70dc14bbea7c84db27313e9602d81ec9f17034404e47ff8ffe0d1a7c2c5bf094d3dfe31f807d04da108441b87e90f721f5c125809d056207627b2c7050a813d4e2e782049e9701fc04e4f0b827e1522760c6d729f915fe1cd857e9d4709540a2835c9cd34f141f24e5784160762729c03d0bda0f92723c7891b7f0f2461b86e09b4f0eec1dc95469b1f0c5476d47779d320a44124416f9b7e05bc12287771b4e0bdc6c74e2f8d161bcc35c47779c5e1ddc6f9830f1da538be3bb82f905ee38926f1c0e10d0a129a6dfc16f048a36fc6fd82f71d6d36fe0b7824506120bc46f94d958e72355e2fb86ba986f204444c416f848a38f40b78e348eef0eec1dc87768d5b378c26a8e6082df36541dd83b90d5a355c6df816f1ca6132c6f18169075105be6df8d5707760ee461b83a902de395a6dfcdbf1c61355e7188d571b7f0ba471c4d579c62355c7298c371cae1cf41778e60986f13446f18047186d355e26484c31cc21cf472b4c3b8baa1aca61bc16926091dde39d87768d5b38c46ab8d951bc6092418a83bb077a0efc1dc82e905de38e4730816907520e9413f8e2f052230d461b83390d5a30ea6d6c60f2ad1355e1768e30848b355c6d682451b2935b61088d6c848b3a141dd83bd077e0ee416f94bf05c200742ea868d04c638bc6df82450eef0a2c1d342459ca638f46f184cb07761ddc1df83b905160e940b792ff1cae13ec2228e470a66324c6288245182536fe7308de3061a38e26d6cdc91aae36b46df4ddd84f639a26d6cd831cf637746d64e6d8fb207b26eec3071b1d36fe7308e7b1bb9355e1698d570bda17acac34d579b0636fc6ab8ea31b7e360c6ab830f1b1d355e6ab830f07760ef41818e6c9aaf0eec1de8d5705c138569e284a49aaf3a1470a8dc91c4a13242ea8d571bde00f4124820b04ce3a72751cdc91bb93a7662781d89cdb4df477c4e678bde18ba6e4c3bb077a4df26dfcd831b7e38026e2c05700e536fe18782d32b0d360e1dd83bd297d35b614883c3059d355e1dd83bf2b05353612481e9046d350e26583e4989f54ec3ea441f80fe14cc21042499d82114c7608d831a9a0924ab7877503520efc1dc8447087a11ec20f8dbf1b923714aba867d08b632a415a8c4e883f06a47608447087a11447a98e6d1a86360c2f382492ade0ef41df92ef039e067c6ab953900c20114104820703b217343e887d5103e1edc6b68095004e3a7403e95811cce03447a58f652af218fc07484211efe107a74ecd83049255bc74e84071d4535b6760844708a23d4c736824907760efcab5828104c601ec04e80a101a23c2a6abcec1088e10f47a98e6d1a86360c2f382492ade0eec1df8d6d044a03340ec87d50f6e560404e8d5700f656aa785cf8502aa3c2a6abcd83049255bc74e840b1aad3d4e76083e11ea6350a7afcdb904da3a62760cd4303aa353476082489cdb09246c18d43006a00f4ab78e6d1e4236e422784071e5939b61248d831a8600d4ab78453088e36fc2038dc89c8714b424b4d839a9a09247798d4305d656826bbc1551f16112c7d24d71819a39b40ec4d439aee3534124956f1a8639747218d710806563a6b8cd771a860924ab78e431a9a39743ba81a91b2a00dcac28e3c9a870924acc8f5f1ae200c66a18031005636e26a1cd67006e350a6b8c2492b323534ab78447087a35c46c18d6d1a8535c66a682492ade00ac6b84f5f88a60924acc8d4d1ebe00c4ad18d829ebf0924acc8d4d2ade359c790840b1e7535de6a682491ebe35dcac784532b363ceaac7c4531c7955ce1df83b91eb30aac1608c489d3f0ccc55a4d779ebe3534124956f0eea06a40cb819f1aee3a7c72e8e431c5e38f46ca957f2ad61144223847d1c8e0a0472b8e4d08b638e40bb867d02aa2d2a74fcd4d049255bc3ba81a92b32567474c8ead1aae3a746d080cd088e10f423d8ea32ae63a7a6bbcf5f1a9a0924ab7958f2b3235dc79d8f591b06375c223843d019a09ac03e8f8b1ee6) (ReplayFast.packedGroup 6 0x33946808d1507da03fc7928edf2b920bbc75f45358b32166c74783ff1ec50fbe7118f9a805302ec01484f107de02f206ec9151ead00a606e8029006e00d479c8de91cb503767d780dd0179127e3b0876f2b99037606e8f3908c3013c20cc5f92611037624f959b1f361a0c23085e31ee201fc1ea859709920f9440a881d0f72170431f80dd1d56127472d841904e6304a20cc59704ca198414080a11a060e3478a40ddab363e6c1ea85990b36037420c8ccc893f071c0e58e5b1d5612762fd827d28b911862cc859b0c0e1814210ce8707fe3d5a05dc0bd10c22cc46ff80bb07df3ce409584111b01037624f879f01ba3d5c02c812b1b01037602a85990b360fe205dc0bb01ba10841f784c3093a04ac59e8d6b0056130c24e807f08c2028224ec26528be09cc720446189861ec43db881f0faa107c2db863f1d363cfc720957704463b7a1f7d59907dd1086acc853307df3cd420880df825635f206ec0bb00fe566406e85331e6a179401b83e5103a1ee406f80a1029a05542ab8f110e76570206fc26528be037a13bc6490cc5037605d807f2b32037479a85e5006e0f9440a881d103e1ee4210863f04ee3a9c0508f3f01bf09cc72a40dd812e02ec0cc81a10b2e037406f81771e0605545a740df8b2e166467a8a0f0b36333c2fb807f07aa561439d8e410d7600d42e7868d1d7e3e7c0708849001201541f793591e4903762cd8597199e165467e80970bee02ec03f869b033206842c585e5006e0f9440a881d1032207c42087b910ce107c7cf85bf0c7a129c06e80df04ee2d3c2b2809b02ee1c543c080b9036e0d9c38d86bb11521a3469b818e84ef16542cb8cfd029a05546f8855d2b82099439d945f04e638ea05dd599012e3db47b88f2b0bca00dc26183e5102a21042fb84570176378c762868d0d761cec13b81551e1102ee23f8f712b323db426180370bca0f9440a83d70b2a16642cd85351f1e33dc6688a15093a127c05d8fa91e9218141f785c10f3e19ac03e8461107e19027d4c5990b360fe40318d75882235d27c7cf710bee025c0cc81a10a9e154413b8b5502ee561472586bb0d1a3b141758ee684ef025c0cc81a10cc21ceca2f81771e12392c13b8b1a9bff17f4aa54df18b2a165c59e8cfd182615743308d02967b16542cb855b0abe308c3308d269663566404b81990342165c70e8e0d02e638642998b3d16622d3a59ece0d1c3a566470c85330b2a165c0aa8dff167a33f42ae873b1a052cf6acc8e191663130c7028b1d8bfa0fa49d64861812e02f40cc81a1098213cc70e8e0d02e601fc7d48b1d09c638142f2803707ca205440e87b90fae02840aa8dff1f1e0a041438df110c2379a58ece1d012e06640d081731c3214cc58e8b311bce179c59e8f7f9bfe0bf46fc4b3d806a0a047bf8df0963b16542cb8b1d18460554a7f8dff0e7630a2598c7690ec206640d08597050e09f46ff8363079a0554598836916793ea62798e0d1f6a205470e8097033206840b9952f0e7609942fb84c1075a136c70c8fa91bea0d341358df09f5314cc1328de3108a20c420f85b71f524c1c014805107ca38127dacfb52a5f09d46ff4fb584ca025c0cc81a102e638347c78e1c9f5309cc6f34f9f8a66378a7c7c73b1082207c26083ad09b63864299841f1bc618fc6fa834d1be13dde3468f5d81ce0b9279fc27d28bd3c6602193069def1b7c44987ce9da3161c0ba4e898b2e166c22d8533168d397e9db86e49c471374acd4ddb850a54ba6c3c06326b12d3625c93a5001e171c9844acf89c6566248ac5990b3655e205ec0bd1bb62b3c7da8915098202f46ed84f31c4600ec6c383e50bda2d326c3c9151f6a136c7cf8e5f1eee13ac7d4853309e6388c01d80db0a56130440a881d10821f0425380fb0d02054c9b88f18922b02f46ed85990b2e24547cf84b9274a005c2e793591eba114c2278f3f08023e3a48ac0bd1bb611547d480bd1bb6397c7bb8533122a130c567c4531e7d245605e8ddb0b2a165c2cd8cfd199e113cad540bd9cbe3ddc0d385990ede165c2cd8fb52b623ea4ae78f3f017a56647cf85332b96130c711812b1dee361c2028f5d07fe3a2419392f718de0c5476840bd817a136c7cf40bdab62573c2798fa91cbe3ddc29980970342502c2608f3f006e01fc1ea8acf0b32165c2cd8e2302a2036c48a8b4701f61efc1f6879f017a3d72ae7c4ef2b623ea42fb8e5f1eee56647cf95cb2a96388aae5c097033206842cb80f702a205cc29984c7169d56c6ad88e2309d636543468ed105da3bdaad8c4511e7e112c7c7812b081e361a7dacfb52b9656c477b55cd8dee4f02ad8c305060256c2ae5cfb51c460c1c77b55c9834e16643b7859b07fe0fdc19385cf05c5571e2fc930b809e4c2aae2c4e52b35570e26c83e8ab8316542cb8b551a06154468455bf8b2e166c0498653086556f639e8588ab771a3417255b1ab623c6272fc439087a3e3c79f84011cbd02f602a83f8817702ec05e879eab6b06640d095851cf605caa97c5ff26e53a762cc859726a1397e7ae85990b2e166c1fb83f90b9a00542194cdd869a0e925adc03d1d392d3673d8e5e959f33745a68ef70b2a16642cb8fa92a5e388c5ad8d11159e2d640a8855702a6376c68e8f190cb64dec1818e5e959f2d340d08ace96b72d340d08b5b159f502c56795b496b72d34a9793ad1c46)))) (q (q (ReplayFast.packedGroup 6 0x485418790f4aa5f0be417b914aa9ff104420292a4a06f104c204927ca06340dc81f8403206140de2068401206d4fd611a93f4a90f06840cf93fba8c20b929eec1cf07b6186c9a153b38aa24fa29c8c8651089346e2c685911a354d6633785dea667159c212932da87a16cc0c881950a8e1d9c4234fb58172122c33384629f53021c1304f8f8f324c7a7c2c1351f09168644d946d0b413e2e0db84892a393e160d9815a9edb0b0c1668a969e571e1ca7d4b1d861e0bec71944bf8b32165c34584be8c8300a430f863d163a190450a840b025635aa320cb1d0c7a190472083031dbd39ae34686b4963b13bc2fe861f163a3556aa58a14963b13bc07b8b1c8c83187c6a580f71d0618f46aa80291cd6190278ad56b16a13a0e2778b1c9d0336640a88e5a9cf3213c4474e77889e3e0a739c44f1ca102262e0863b0111388e3c393fa9b3f334c682848915c135560148d9f1aa936960069306883f14cc7c2841e9b3f111c01484071d0135562018e769663093ca8f4641881635aa31ec4030051127e2e381e4805300a430f849f0a6a3cac6a545358b32166c598449f8a6a18f430f849e8a6b18f429a80291aaa187c208864109e20c3c50a463d8c3e3c5406f8a151b3e13cc31e8ea69b0f0e6c3a046418b32166c320463d808e0bf4175863d1c4605a4627c0e702152cf626d95988a0b4f74282463d8b32166c7394029922a2cf472285e70c7a3d3c30f844f0896111c21c8d9f1eae3c9401480331bfe13446274b3d922a2cf231ec9150c7a3c1473c8d871cd6391417e8ea68c7b245433e861f1cf2361c31e85cd0b2e39ac722821f1eda037c50a8d9f1b4a33940448e831eae3d242998bcb03f24bdc75382eb1c453db648a8d871cf239ac78a8e449d3705a4a4c4d87922a2cf47228535060a3a9a59ece790c7a170c11793fe8c7b187c6c38e791d4e18f47228d4b1cd60c1c29a463d8c7a388c7538d870c3e3c5418282fd01be285429a8f051b3e19ae073816909e64b4a31ecd871cf201840d3876f05a63a9c1928205045e0bac72246058c7a187c30186070c0a19ac6aa8d871f16352c59e8a151d4e3db417e85351e0a1a3474d4f8b8c0e18143358d551cf23c5459e8e6b0a6a0c1c7534f1586063a9a735c22f2a79388e2cc859b1cd519ae71184110cd5388e03886050c0e180c78a8ea71eda14d42778f2b0c0a181c30f80df1a9628546cf8b3d05d60bf47618e231e093db630f8305060e352c59e4e739e0a0ffc7394e6b9d860ffc7354e838b32166c74183ff1ea13cae07b93ac9adf018411780788c7b35bc31e81a70ede0c9430286070c064eb448a8e791d864e9c11782f7167935be30386050c06187c07b80df1b3e04ac6aa8f150822104c795866a9aab16642cd8d6f07fe3552795c4491e9d3c562cc859b07ed3a9e2cc859b1dc60ffc7374d9f8b32166c6cf4b3d8b32166c59e4ea1810e097a74dc5f70e763a3e27986ba9c47039c0b492d29b6f36dc17582fd1d7536de76c82f11d69339e667855919cd3696273959a9a8f351c6de4d93843e02f250ac0df017a364c50a84531c0902262cb859b011210ca6a5cda508aa352a6d2cd4b01be351c2288dbc89c313845b64d4b81be352c73d8d471b7a111c6e64d4b81be352c73d8d929a9717ec3b487612b0a352c324827d1e7e1d043314d4bab0a02f43b9876903561d842cc81990342165c1b18e231d1e571474d8e7b1b4a36dc6e882a1079a19f47508f7709f236ac6a593b306820ad46204ea19b6e1da43b085950b361d046f0871719e334bc2408cf09d37114c6ea4e8f9cf636f2711ce7b1a8d037e05e802901be10e421e8e23087a10e405e8e8f169a3cc2747c43d0872110405e8b4d012e06640d08e411e725614781817702aa034405e867d14d539f61378e2d82aa0282711ce13081a38126f8c6a11a1934ae24d8cd0942b28542018e0889c334ac2a88d2e81bf00d405e80290b2e166c1398dff0faa1edc3238439087a10cc5a6807b1f163cc2014c02909c2037a6e1c14d014135662ca85971b8513862768451017a13846ac8df11e6937fe01a85e704e64cb26f8c44b1e6219f40688d4b8b32165c6a54ded991a0ae461e4d7587ca521c0504d59817a112c5a64d4b95c22bc424d8aea9a6f179c9994ce582da16542cb84f72b792d3e3248260969b1044201840d1e9e24546bd44e189c2566a59ec6070c0a2cc671683ff1c89212634684f71b29037e0148e0d01be112c709845b1c2602f42cd939081bf00a406f8e09142a02f206fc4511c0900a605e802901be38144248e09142b24542088d4a9093100c702463d8b32166c30386051bda0ffc70440df817a111c70984071c1224542098d4a817716642cb84d9169900a605d802909e2127a014c029017602f4711863d07a2179401b884901be3db47be84c30d060f9440a8a150b82071c0e58e4b093a3a8250ac5990b36181c3028e7d07fe3d2206fc0bd0bca285420880de942b00dc261841f105a0f9206fce2301bd212601480bb0c7a02f4424812b1ae9212601480bb0c7a02f44248411141f04ac6c64849817600a431e884902560c1405e886188223582424c12b017600a431e80bd0c7e10446ac849d1aa118f605e8f2b1e8a18f436e8ede8cd716642cd86070c0a190673b83ff1e4918f67a28e231e6a131429987610ede1bdc2cc85970b36) (ReplayFast.packedGroup 6 0x17bc2fb875f0eda5afcb6086f72cc95b0616282c3158a0aa433b8abd090e125c31191a904ce08e414b91eaa3cf56c413391e70806478ab5fc5ef0bee586c33b875f0cca1db467496bf1eda5814b5e56bf8ebe19943b68c05151e06dcb5396bd8dee588ab5dc48d17c619dc2418c0cad7356ac94655b1ab624642b5bd6af2bc95ad60cd8328ad67151c2a081432731581631181b92c095ac655a82c118d14fe63c793f910255abe2fd85ef04815ab61f69166ad571e2c2d3556baa5e43528b3d56b22cd5aa6873826721ad5a9e3119604ad4b15a42a356a38d421b82b50c37f2c515a7e0c48462ad3b0aa4b0d960195325804603569b87122d02b4cc4110816463a7f4cfe9232210448d45697890258a2b4ac03d07c95a4e1ab81acac0b1e2cb0285a6ad2303bc0d6568f86fe4ceab46c60907e15a2e1488876ad1305240a084bcad0f047c19348279072209ab42c48d152d39b673687d0900f201c445568397fa0b345485681859a2ff460083ed1f694c0e0db85a7260603527d2c6091f4959fe2488483152159f6912900f080a48ba7fdd1e323ce10147fd567b97d60b34545564381de590ab3cc1b1070e2222b3bc583281559d601a95810fa71f4c0ec56739f1e18dab38c0f9278d59be44f871aab7b1574a2a935f2b79584e07c8b7aac17582c15f9612ac17295c1628b0096e30a9c5b88b8315320ac45f255e58576582c5c195e515311f163c087c4acdb0ffc9a5829cacd70fec062829cabef594403695f6acd30cbc559566785860b1455f566585860b14564566397660ccc5cd5661845208448a9565f98c60aac57d565d950a0b145ea565b950629ecb2cc48715010aa615482c3058a0ab4551565780d208128d0d1a1202608547f851a18456084c8df4fdd844e08447ee50c1852243028b3d1a121960bec8b3565598ca0aac57e530d810a4c32b07cafb0582331a153c2a7058a0ab415f8a728577583c15d82c3058a29e2b29c14906c959460368202ac9f3f7410a8fecac5b0304b16564d8ebe4c7ab25d64b0791466e7f4919b2321592e61b86e4a9fb1a7ca7e85a69be31a7c6f856498582330c6548cc7036e02e4244878708c653242d35635833a58d414e5647a072412c201902e854f591c54182a71559591e15582bd17215916035851307f9590e1a782e49eb332c465f855319910aa67ac8ac705522ab2b07d60f05762a0ab20c2d52bc158fe891902d229558f63be869f0dc158ee83380cd1fd158e68d582ef22d158deb178bf506563022986c16501652dc65b882b305962a220f6d30d03d92dc653882b916e1466e202919a905320a42d356078f0a581ab1ac353011e50dab19c35304c142f685e80cd209558c640883c8ac5f0cbc19c8beaac5b021c14e562b87da1422a5ed4bd153558a60dc9458a677471499d8812a8b31e3ca2c8812ac4f149c24b56258b52125ab11cc092c430b3454d561f86722a6ab0ec01d0165586eb0d82b9056e2a3ab0dcbdd059a2a22b0cce5f0b4d585e0f88326ac2b07c4451561385962962051c6c30dc9027e0518001013d58460319394ac1f0b0415e8bb2ac1b1224607560bac162a3c1648a70ac170b2c1668b76ac134edc2d351cda39a084c82556078d8619fc37288931109581643988870cfd580e19c8afaac030ad45f255ff8d3e0ce491055fd852e19e2af9d5f3170557ee07582e2abf3018c1fd55f78cee5722afac4692b9157ce3118b84abcb0b1c60355cd852e0972977c13901e92cf659e92eea92f54c4a4b5529a70654a2457c5db115d16862a685a08a0b043c2824e7d80fa39f26a1c03b1a85085e10b8dc4a843153ca104747890a1d1a41ec489107956f63bf8722aa2306cca8847c586ea1f12a7fc60b2b9940c6a7f9030a90f03bca4353b383664eca7c2c5511f0956a601b83e4ab4b56a4ad255058aa25412a8bc0c52a2d51361cb944ca7ef120c9fb53ef8aaa4fba2d1c58d0b4555ce11995e4823b0474ade4d37805e34daa90c37b2a41557626e955ca9370b14ab941c5838a526aa3dc1bf28f551560d99454a81b15c4a06543b8ae650ea43bc1cb10ed204e3c78812a69b010c9a65333892a4ccaa74c28329d14bfe07b8d4a93db165c97f49b784e2099c8ef4905920a26dc4e9836d124926de1b78387120124164db89ed06f62412af8c27104ce4772af7c407081a463aaf6c1d303a257ae1d383af027a0d92a84d509043608a47f655e981c6042aaf3c429018611daaf2c5f10de64ec2af1c60b0c1a1de2a8cc1bd2a3157863618318abbf08dc2fa823eabbb0e5c127953aabb7021c04182a0abb31694a648462a69b08d49a655d7abae123c2428ce2abaf2bbc2408ad0abab0c0c1838feeaba717442e4862e89671c2425955d180d60fe2ae7c19b032605ca259c13f096215cc2a2411b802e046c2594ce9ab96573c242849119d1573eae58ad309062bda325c64b0865573632185ef0bbd572e247848d09022b52ae4c61307f5571603381acab7b07dc1935037844e5422816c4cf09aa451a812d025205a53fc2059036a05b40948189027080e40b2812d02529fe56f481b5025a0624092aded4ff082649e281bd037251553fe20794feab63100c206919aab5756ac2018401258d56ae959840d254d55deabb82f7061e483aabbd14105f243c2ab5d56b05f20bdc898556ba1de0c3c903552faa5e)) (q (ReplayFast.packedGroup 6 0x5cd6658851f19755cce23f9522ae63081c0059306abe357c48c2826922b55cbe0ce8364ae5b15b42a0572b8ada5492b94c3df2a4a2902a1bc015018a50da98cccc305822bda024c04926315c9e3b3875f08aa1d02b92cc3710255c8eb9188e90582279ab91c2c3058a2342b5bd6b713d20b0447556b785860b14469560f8a9613eaa6ac1d1039e074ca6a560bac165adaab5d56b2c1d0af615e82bf058a2a1ab90c37f0c715c7e39d86baae3b14b461540bf89020fb405f85a6adfb182c31954c9adfa3db205fd4c9017d5c6e24796e0ad7306c41bf83c8ab5756acb5c560189621a62a84c4810b3d0616a8481850ebe4c7cb00568f86725a3ab8cc1b1070e222461b967aae2f08e478c823eae2b173c2ea8678ae27572428c571183220f323e4c55f0f915bd63be96f4ae1f045c297570d8d865a02b80c5052d855bd60d996a0adbf04cc1b99366895b12b42128540ad87190c33156bb8b0605e2b51c1cf03a60c8ab50c38d0aba1a7cb6f93e8ad0716449f786fb10fb217443e56818c461b92b06c60b0c5d54260c2875f263e5b029acc67326b1061633b81850a0a25844b193832e0e1d7c3b69509263e58546038bf30a3e30842958c2f2c1a14a4615560d953206d4b06878f0666169c3738870aa1319dc0c28c0f153202e4b8386650eda5424b0a8bf30a461214b80567b8efa1a74370562f890a20eaa84d707030a542433b8c2b2c1a303c54c80b90cca1db4b0a85252e022fcaa84c6771856583454c8c17185e06dc3c385a710e2224c3af876d263e58546038bf306661b0cb514185830a14b4a845623888e43eaa84c1852e0e19dc3b6964d2c465854b3d86c30f0a188cb41962f0146225c42b883f2d023db42918a949edb043cb1546e791261b9c34d94fa830b59340c28f6d1809527e0f9806e92a30cacb50434387be0f6c4ae8ec112a1061628286750ce25934a848677092e0a3cb5d97070eda5bd416681b92d5621c443688530ffa20e4b6181850a4a527a0c2d68303e25c3c191948d07ee2a54169868d05b2090c1f693f7254e2a34917818506020d0ab61c28f2c9a5aecb7a81b92d5621c4449878b2e0e1db4b1186232d865854b3d56f5ac9a19dcb41878b151e545443688391f6a5bd4b86570f83e25a1ab86d64d151e19940db8be32c455426a8482cd12aa255c2ef570b83a60f7c34b85deae130da4546549f95222a2ca178a9490d7527c0f8886a92cb25944b385deae0f5934af25705907e4fdab81c5670a811b9e362810f0ece1db442987f70dcd5c0641d8c20adff467c2029194adfb213c44786e4adf7188c3148b828dcf141ca57849905a61a62371c6e70e8a1b8ab7cc73d0d6d542646188c10bbd52f6a5e8c2ea06f40dca8456f7866e54dab7ac3ed0a4a3002b79c13f02e55bc606581acac0f167cb03886eadcb1a7c3c396e4addf06cc52f56ed8ae2151ab75c8932d455ba635180f909ad5b9e350869f17895b96b6f859eadc711fc2cf56e189022a42b6fc87110de224c43f86e10e964e228f5c08b04bd479e8f396bd04ce47aab6ec5490336146241dc10f10755b6e37d81350f931c743e48158adb31bf41a25481a9024f2ab6bc89310fe5a9e34f96a690770fb4362883aadab087c1058ff2ada748f4917840324495b461c09696ab5756ac94c840724fd4726b6891a904164722b68c21f042a45428a9c22b042608748a954138aea504ab67c7870b4d55d6a409574ad9b1e1c34f950a8a0b593428256cb821e141aadec3892b79542e2ae9455071a542ab64c48d2bf15b1eb169436ab7b1a7cade56b7ad6e2c3a15ecbd7057a2bf2b62d5352cdd457e8af826b20dd5836b068a98ad6f2c8415e8a6aaad752f415f965caa5f1e1c5ea516baa5e55ac8b591b4aaef55dc8d590cf05f645a2b53c71b0e961b82b07cbd5057a2beab03c87f2ae9455685986dd216941d68aa905d04ce41d28aac27304d64552afcc6232c0d546e7e190b308224292a2cc06308ed45ae17d830f22d54c0e15682c5155d3a7e200919497c71234b53488191020b1415c8be291032aac1568a968a0b57942f785f70ebe1db437b85c32d6e546c15486772bf222042fd85ef0bee1db474f960f26060b0456a9615156a0ccc09585230a5208e45758ae103d20fb42829235099a43f2981c6770cca1db46548ac72c2a02e42428c690d86148c65d83ed021e20ee41d84629d3f170c15486772bf201c42fc85fb0bde1db4b07849719d25af4138827326060b0457b961503723a7ca2c530399d2330c6548ac70f0e02e498156bdab6246a2a8dc881180e5adc2fd85f70b862a6415a8be50cee57e43b6961517e619dc607951b0a5a5af41998c2ead7b04ac2918c2107da48d48b8830f21f9546e3b6961517e62a6433b8c0f090a125c615951b10e2214ca178c210256149461783332a5922162ae83872675220644095e4900f120c3c286230cfe201c9f948818bde17dc3af876d11020b0cb5e88812d821e3416186770cca59fc311867f110a224cb5f967b2d870ccc05156bf8eda5852440c5ef0bee1d7c3b686f72d8219dcb5f87670ebe19943b6865b2d860b14b328abd15961e143118593090658540e1867f156622041da86c30f9a54d437d8ab9158605242b38547087216cab61c6770cca59fc54796230f0a188c33f888b107e5a062919680ad830aa4b0d56bf8bf6) (q (ReplayFast.packedGroup 6 0x3caa3fac19b034602549804759a8722cb41c6977083174b54bb294e318720b543ac818b030e1fd4af04805ab2a32c23acc3b30d860cbc16a87590ff62014bcad5e12efb060c1a3576f8ece1dcc3b681bb027a0e5ca79817106c2095408180fd28824c04bca94f4aebb0ad416683392dea2caaa1cd77d059a5dba553c75f263e1ffc62392d502ba5d741ba86fd2f2e2a9c44f93890a9615642a78abf28722b0a553c75f263e1ffc37e83750f0e16343b386650eda1ff4a9a86c10d862a9c61c81172856047416988b726720d1c28c8ac3026257242368548af2f1d7c98f87ff0dfa0dd434f8339037254dcbc9880d2d42224c795851f154d5e5603280c711465c54171575da5aa1a7c62387872eba51bc2ae838d2ae951bea378a6aaf271a742ac94ba8fff1ffc55d4c378a32277a371cc370dc55e4661b963ca7034e0484780cd201d5e3e0e881cd05195e2ebb39789871a2b2a0f7c05b03dd5e0e1c0978aaec32b0c15b8aa8aeb707e432f85dea8df5dec52f47ffa5c62ae23ddc7bb14be0dec55c47f58ffe1fd261ccc392ec129761b9837516851eee1b7838714b905763dd875f263e311c0e1815d08fe51ba0aec17f0cc205fc058815cae971a7c3be81b5067254dca35cc3729f505760bf91d30ebe4c7c3dd8c4725aa025ca3580a9015e14a435b97892e965df42918c4502ba1b043be875f0a52070c98f89770cca0ce41979539168231246588c39076e5a0cbc19333197d0576360977d0efa37c4a7d975b112e0ad43e3815caf130b34311976f0d3e5e22a35d1d30ebe4c7c3dd8c4725aa025cb25869f0a521adca3586232f1151aebb2964b14d65d2c5638ae1067206c4b5c80f90abe51aabc4c44f258d5e162918aa6aeff0c248a0570dab2a5c34658577daede0ad4632570d856a3152b50cabf15c20adc5524c6d865e31b2626cc4d06ea30f2457d0f923de0bdc8b748738372169a3ddc17f016222bc24788af036e1d7c98f977f0f0e474c04b85a72d4221cc3dd977d0672312405b80d500e25c32bbec8af0ebe4c7c8e996a1036e5dfc3c385a710e61eec43c8811012e5c3403880d5016e3124b5c8b2aae1b05fc1448240ad4322bcbbf81b72d4122be0bf80b1115e1d7c98f977f2e1a0ce4563570d8ebe4c7cbbf975d2d4319945f148af8ebe4c7c0bf97850ebe4c7cbae977f0f0e169c43c88112ebe1d7c98f975d2efe1e1c2d388791022474ca9c897702fe1db4b86977d2ec2297c08e88a32d4222bc0fc97892c955e1624686612f095e3609e839706c1592eb258acaae1b21c4449970caf170dd464657898c86197632e85deacd321fc38c4c39acd20b3461c57878f0e5dc4b50976eaf0b2b1c4428aacaf071db408e942b019620a40135781848208e403a8206aeff1d7c98f92d4aefb5ae4bbdc2b714b522beb5180a9015e22babbcc0f309795dde80a840524595dd68cd83052ee74a34953840520815db6a9186b6acd35db463454e3a9c659a456454e38672538abb8cb41164f0ae4593576f99920ae4626568d80b65a32bb0cab32ec22ad2bb6c2b9186957663c095d8aed71a7c3508ae4aed306dc3c3848f2c315d9e1c0837f14dd2ce62428b38aecb1e243c28ac6aec723a415b88d098730ad461c5761856e2a7a0aecb41196206bc07c855f02b95d6e6248b2b18ca5c6462a4885ac960adc4428a6aaeb3279c15c8974ac972ac415b8afca73f06c4b254c45988a2a9ebac8aa6988f311cbad4c45988a0ae415a8cba988f4e7c1668c46988b31141668c5aaeb75d6c57b575995820adc575539f99860ad463052d5aeb24b5466382b518c54b5696a939eaeb35d6457d575f958e5ae45354c478572311abaec1b92ddd592e1bf964aaeb72aac15b8ac4aeb34b545645757a67a064c19357558522296ab6ec7670eda5b72b48c40321f552062ae948090531dd43b980eb2d2110564148414aea72cfc645837b19895d4690782f1235547de8c291f705f249aaba7c68d05c55d2e596974aae9b1e1c3c48cc2ac971e24b254c7d8d821b0c63e574b99920e345a057498be65832ba3c61307ed5d1600c8015001607dc08c806eae870bcc8fa574199922d041bd8c8cae7f488487c82fb23dd5cf608e88aeae7727ac34f89eeae730da41bf8381166d51aea35815ca3a717bcb0650dd852243728ddd1bb0522474aaffc3812bfd2cb6b9b82b706fe0e04596573786fe0e045b6573586ca0ea2b83d297259e100c95856eb8c46411cb58d2af080a4a52b4fc085010606b20bfc17f2e0d5926077834f05bd58c603383faabf31b041f6969f0a11532616a94ae9edb12d42a246e7811e06b20bfc18529920b0c1608afb0eda1d7c98f82a92c2a2ad433b8f6d0a0a5c8cb5b93830d860ccc3c48ad50ebe1994291837d15d605fc373847f101a5ae49a98a6aa9933db40c2875f263e0aa43b696152bf20b14b328ab3058a0cbc3618785055219dc55e85230c46532456055f99eda06143af931f05521db4b0a96b1158e0aa433b8ca9017219942918485107632ea7b6c1850ebe4c7c154876d2c2a19dc7b682c105862bec55a8ad526320ccc1be96969edb1db40c2875f263e0aa4b0a86770cca33a47b682c52cca2acc19795f89edb1db40c2875f263e0aa4b0a86770cca331c66196b1158e32a43c386c3065e5924a8a83ed10e25bacb9a417f90763db40bf963110b1) (ReplayFast.packedGroup 6 0x2b42ca817f277a2b546048bfd12ae2ffc60386230d42300256ad709059a0ad44b18961100a2f920b2c5290a4614b4058816528d6580c54897bd152b2b841618a9295230f3c291852d0162029c05688971132215c40883c902fa2a4454c8afb15d623ac47482a92c564c04a4d8ad495230f3c291852d0162029c05682c31182230c54a8a9b2c364c04b15949b1521580eb0182c32c3d5ef6bde82c3152a2a6c19c96818d825a02bdecafb15d60ce435094faa8d70b3416081b51842305c61783390d4251ac1e44805877e53d40d688052d8d05960b28bfd816a5ee41e7852d0162029c05681bf0b2a05fc9de895512ae2a3c603961b260202e4a4d8bfca77b5c8cb5b82a926020efc15181ad100b07cc9de41658afa02c42968529079e302429180a7015a06fc2ca81650c3e574cb3386a1180232ec60389e729960aa4980889710ae526cbda8ca907da4ac489884c71009526e0df8595293530061e785230162029c05681bf0b2a5ef44aa8c012c364c04a658897107e4fdca4d8bfcaf7b0f3c29180b1014e02b40df85952e460aa416293011582532c44b883f27ee2af4a4dc495019253d4a564165816214a41e796670afa02c42968529079e302429180a7015a06fc2ca86a102ca12ecbde93730b8e4e6425b801702724ccc1fc81752b5610eca099403074d059635097870c46301c56389e713d2526c98081652ccf2ffcb338cb082cb1a8493891cb02ca06b4bc386231976301c15480c919525ed41f69131098e4ab2bc3d78725315ef60df859522d655dc24a97bd0c463022bdeccbb180e32a41f682a92f6a459a604cc092cca331a403c667100d58ae360962aaf4b173cb184067814e57441fc80672f495eee2e185cd0cc55ee6058857d2bca113ca5557b78aa61a748e557b5ae8e522c1fb95d107f2173403394f504c20a92bd9c3fd00ce211abd8c06300f15ebe5e1862317815df632286628633203440487f70ffa5df418c57ad873e514abd5c0b102f15ea632080bcaf4f183c31957a5816222c2ad3c60b2b4d5e8e88e840322515d4e1ed97a2ada72c245db837b173d2db61b78b6c8fff1ffcba955fd8f161e0466451dd9a4634bc2ab8b64842f5b4c8ee922b080248ca016c02d042d22b62a688ac8c9b1934afe574d8f0a5d32b52c7052d49573632695cc82371b3c08d54138e0a504ab43c6d72d0d594630d9650a9cb0e6ca72508ba1264234201908aabef1854afb4e158d06036c70a57a38c26177abd0c5f30c655e7e5178a3d09362872bcec0632b915e6e6578b3b0aa232b2bccc401081a4972bc5c561102f219440b5787a59a132c8a5575faf0a5d7c86b57858992135486842018c2a0802b87d70f176557f630a95fcaef3182c2fa86329f8b112c3a04fbb9f7610448454fc19f82100c7e2577188221014959557b810255eabb7c891180d46b68d690d3099a46cab6ac2b3059225d2b27d0fb221213248815153a2a65b54b2757618c2a080a822d04509aa132c9225045a45a13349135029a0523f3c7ea84c91fb540a681484d509964112814d02f099a40a2bafc4cb235d464e8c990c9099a465abaec60b2eb317bc319570f974a0db458756c98a5e5b1608b8518acc7598c5ea56a7a44a403c208923caceb448c2078fd8ac0b58148109017081a406ab02d605082610449275605a4aa103c934534188da4d02a37c6972ef14d5eb87812ea3bb5b4c20684072445450ea7c84b891232244590836b166942b68a184c9224137b62469604966710148564aa7a3b23fd420791dc9167109423b489187060db45fd488584da59d2402c6c10a051ffe3ff836f070e2cca3ffcca306da2da21a3c24f027a0e5c1b142d781d21a620c5c69f0d4232d415a8c5682bb05fc330875f263e4b54442864302ba1db445181f90cf2148c62286c10b22062c0e1811528565a8c4bb811d02fe474c55382d70cca50e43be869f2e9637b437e83752d8905760c588850ebe4c7c0ae817f25aa30e4330875f263e50e434f877d065e1b0c4bb86650a4631142c894fb2e96223cbac83472a6a5dbc6f64347a8721df434f832f29f6224443f974b0eb25dc4391855f0a5220120c5c18b0eda50ac16988a303f25a8c08e8115110a070c321875f263e05fc96a897723a619e455382d70ffe5b241d997650cca1a7c37e83750e36227c3fe8347030e1f34360978485af1dd43b982d7004e05149ab418b910a1d7c98f815d02fe1d9c96a89772eca30e436194e30a463114087818b0a525a8435086e1112e223c44c88570fe6204428394af09360b4c16a87ff2f320e641b0975f02925d820c5c75f263e22140bf94e325aa30e4361976512ee0574332964b0d3e062c29487ff2d425e64b1e946f11225e2c2af88b283171bf41ba818a954f076c03b8240910b1d7c98f817f0cca221455386612d4e50e2badc5f71cd55a9e96a869f188e06dc3c3951517c621c44379783112621fcb53871b06721bf46f64aa7910a1d7c98f817f154e5b22442c75f263e25dc321817f0eda2214451942b05b25a8cbad48858ebe4c7c96a8c4712ee05740bf8c39110a0cbcbcc8661036e50e4bae9786af331d9cbb7839703a253ca442c75f263e30e4a718884ad931984b2548858ebe4c7c623897725aa05740bf86652d9223a45638aad2ede19844425797a02a033484a54fd8f0e53f2596c7872c12))))) (q (q (q (ReplayFast.packedGroup 6 0x47368e681ff04064e8c36a872b264a50ac1a89368a39b47341d195e4a39b18dc8e656ad8832115a49dc1650196019402e857d0a46019c29692ed12760e8c1e78165293d062e0c5976aacff5ddc91a51cd8d6e311496a901d112a18a46f891cca93f0a1c11b8637259b454c62292d5203b29cc5d98a832e962f5a539d01d059a0adc539501d971a0ae453c493b879e05940658065033a01742be81bf00ce05ccac1889d846e57920b2c57d0a5a019cb3f80fd0206059444e92ed018224ec2bf949e913b59fc0918523037e14b40b281d1020a40741df859529ea06b409d8161169e2274b5f894b00de07eca5f827d0cc21adc96f494ba9160a8c33b9746913b058408281030b92006c2ed889d0d7209f496f493b83a24bb49e98281293505961e7901d0a4606fc03396ad2cfe040c07e83bf0b2a048c966828d02c20e8c32f81ad02ca574c1209037126a22fc4a589472e9624f20b2c0c527a6525c0e781652dfa454c49d52cdacfe5ab408192cd28d7197c0f252cd839a5ab40ee92cd2ba618bc11885cf11414b36b3f81032d5a0774a7881cd02460f3c80e8523037e019c2be94c7020a165411f948b03e65afc2ed86b90cc20a1ca3d96e72eca5cec966946aae775e0c52952cd87be188cb75973b0986133c966576594460dd44e0573ba4564a641e1973aadcf0f7c402979f28d6188c810925d080a4952b5fc10301fa0efc9e996bead5b59fc08180fd203a0efc0df8595024614b4b5681cd28ba077c2e485f5047e4f4c0f996bf835a04eca2056adacfe0f3c08180fd203a05fcb5656b78b92176ca4d86b90e815ab6a9882a127a6574c12095e4acff06fc2be8067203a573c097561f892a53baa4fc3a30caa098280ec52902564072a35c9eb059a23b295dd531004e4f4c03082a2a03b019c2be81bf02f205cc0ce813d027e04ec09c946b26a612542968523293e0e8c80e82810541407699e9579097206743258447050e0a048e9829d039e01844a286b72af212e403b92bb004e45ac80e961f140a5ab4518561f8c46294cbdb8a3ca03b28743118a1e928b1adc4a2901d2522587c65982c91a15587e19d924b220e0c3c8bd5291af0e4a44b1f501d8d6e4074677d6e717861a8c5ec49458d6e25146779603976a57fe54282cd17a9251610f8629045225148b854ed8416086c8df549f827604f40ce8b4f02fe0a82a35c067037e15f40b9819d027604f40bc875f05420a045a753bd839e0a92978c177027610ca95dc2df2d7e521a92fc075293d4076966914b15d64b3c2638bbc99df188cbd78bd72f6e2f2a4a2c6271a3e0fb4677493b929222f44a289332e9624ea643c3750702321a654c37507022ae2575d2bb259e14cc9664a9189360fb49544969822a04ba458c49508f12016928926f0822407221fd7a3227d05960e785d30b960734a7640678a5a5ee405880a7015a06fc2ca83cf02ca03f40918a9102fe10fc033896b12d230c4bb2961a887f5c8cb5b8ca92779019e0b2812301fa05a440283cf0a52148c29680b1014e02b40df859515d657fc033837507162fdc603895512ae586c9e994f480cf059440281690b2a02b405380b10a5a148c29483cf01fa048c57595ff152a1a8c09590231e3622c497880d3087e49ac033844924be101492b52f1951e234c4688ca9a7a60aa2575c17f18124b541c0961f077e54c4a3588b111da4f4a21fc80502ca05a454880b1092a4bc4a4d81d3087d2a460df844f28310596402845302c92016bdc83cf0a5a02c405380ad037e16546548a91033606740bf93bd1532230446188052c352a46058852d15d606fc2be97b90a4659fcbe08ca902ea0d9cb0f97bd2c062a42bb2d3d3100932a657580b12f7214b4b3f82cd1951544e2e786b897fb17c431785cf2a252bae05897b90a5a59fc5758449092a11fc34d83cf0a462ff455e567f8256517c12082370be259fa55ecabd158e2b0456486670d825d9431186df112e5ed642b883f2bf12bae294852d15d530ee2fb8c3b0cc5526e2eb85c90cc510fe2be81bf0b661d8c3af80a7015a4c0429485230162165421f81651162031ca20443fa61210fc2e18cbbaf6611d2654d7b90a52148c29680b1014e02b42be81bf0b2a587c16082b512c625845f29301100a06740ba836728d52ff6be083cf0a4602c405380ad0afa06fc2ca8bfd1976301c4f389e926020aa4a4d97b5195212141f697c3089e4a8abe1d7c3089e44a2be1c4d1089e49e2600c68b096d2ff61e7852d0162302431181650d360f3c058878517fa0b144ab8c00af830f3c29497bf81622a52b84c2372cff184431756678b9e18ba575d41b0d6d2ad6307862e82cb0f3c29480b1152a15f40df816508fe16cc3af97b9079e02c405380ad0b2a2ad4248848515d6301c65482a901924ef2575c0b1014e02b416082b512c625845f29709181d2ad605897b9079e15f40df816508fe16cc3ae877b2836148c29696672cfe2a6457d8aeb15fa0aa436083852c2a2ad41998a912cf559fe05883cf014e02b4161961b2cfe23044619709a602526ab33c0b1079e15f40df816508fe16cc3bd941b0a5a30245fe8ac711a62b2c311869d18012a5654a9667059a0b0460b4a95952a2afa0b2c1650ef6113c9a9561f8f1a1e2456acafb058230ba0b2c165037e15f41b38175027a06740cd97b9079e14a429680b1014e) (ReplayFast.packedGroup 6 0x16342c984250a4627f4bdb86db0882178434f8ced2fae1a8466857d789564c740cd8ab50a315f56a0c87930e0a065c55e57d395ce5f3e29197ce9eb73d6c2008f3cafa35d142f08ef50f4a10f422288191e7a37642f495a8af9f163c2c697cd9a46124457757cb87d239c46a48e170812142c7034d139f4e133c2698f3d2a963882573c58f0b22344c2c7859109222b9abe4d60d0c5e183c23d57c78eda11b428c57c5abc6177abdbc60d0d9e177aba2d7b70bc2103420997451ad15f0e2038f22af8355742e79568af6f114c228843d1c4e5edc26083e90bc25f0c26984132f815f0e2098d7eaf6f389c2f0847f2f6e0fa4be184131a895f0e1f497c30c6a104c6b957c387d220cc43384131afe0fa42c7858d0ac60544be0d54b1a915ede2c7858d09e21364bdb88451dea373c7cc8f6b1c2e18d4bdec15110665ee64338562af6f164c2c785910b1a20c443297b71ba6371c6c88563083a02040a9807b1b4636d414094e7169e11e4a018ce30a363362bdbc8651062163c2c686351ede5e8c70557af80964c22bbbc6450c8e1502211c6470bbd02062c9858f010218fc21157458256380c1838edc9c4f17e471346358b26163c31a4e279c4e178277dc12b1c413bd62c785910d061282713c5ef1c4e103c2068d85025638841838ef49c4f17bc2e18f3d080e104c7918d692ac6142c799858d0256149428f85231c063b7426686dd1a0d18d603f841c8bc35d147138efb1e8600ec207840d0802362c7d98f610c1e558c2858fa109965e1c3d2881907ca17842f68e63046a149431a4efbae8a389cbbb80511cc60c0c77d539182a25e1c9c88562af4705442b157878b1e164406d84a2aeef164c2c7858d0bf2114c9848ddf08a210f42608fad1ef6054403f85632ecb1074ba5c81f10c55d16ba2812b1b155d16209840f1f6639c47a1573b802e07dc16f570d84fa539a72bc5ed1cad5bfe03e8885052216dc125530f80a24c3ab5bd3ff0b86508a9fcc1b927f135be0218d6ead431a943559358a5af0ef43668778a3cb01b4b5b515f8d961bda840d15f04e6099c84051e1a5ae081a864d0c9061e0be48764ff7a3c247942058ff6ad335a84b4c96fead6f186c1fd56a19fda3f942018fe6a2cb0d54a6850c9a1920bec8b255eda8c20b8250fca1f14461a8452a4a1f8d461a7c50f55df8d261a3c3bc54b98c220812635c77d0dfa0d24635871ca93f1a243438778a8f717fc35d44ad8e1212b2989c70706c9473637d85530e3141263c085590d461bf4a5c859ea03b1b2436385de8cbb195c32e4b918d9a5852539c78b036e124c2d349458e7e05ca49dc51700d60ff225ac4b50a91159640b8564913b29cc5c88a83056a2eca033c52300cd062eb8696a080cf4074033893b02ca06fc2be852d0b2a062c3c9857f26c214a444e817902e60e8c4a24de98c2e1de255ed5e30c5d2516af293af00ee412244ed3610256048c4a28177035a0e8cac1824903d222724a2c1610cc2067cac189450e821d9c6f449458cb6195439286b92d6e173c2ee86872625062e80e893b00ce15f40df8595128a0f3c0c58529157a16bc1d3947b02ee05e409d8103239951ae2e985cb281718bca9c52f3ae1218da978c611046d4736b568f598c8e10ca0c5c3cf0afa019c4a2949b203a24ec0b281bf0a5a165429486b7157a0e9c0bb8179025605fc0c58de9a90e4b7a55ec13d29ea048c0b9418b839a06fc294852d0b2a0e9ca3d817702f2067c09d810316e22af4a208de92e8a062a55ec3f72e8e185c9b48778928b25143cd9518928b251455e857d037e531c033893b0a5a165429486b71eb205cc07e8123035a0ef412482df03d208dc5ce8e351df20be47594f59928a2af42be81bf298e019c0b2819b027656b40b0812e928b2af42be81bf298e407403381650a5a55e47ac813f027604e429484b9217a19642198263051a05848e68077128947362be80671eb22af409d81bf298e059429490bd0cb2098c1468161203a04fc2198139097214b4abc9049128b18dc4a2504980ea4124ae98e670ba6519a824d539209142f60228418957b14a455e93eb0afa019c55e8f59008607340b28075209325dca334f59837e04ac0b94abd82ca14b455e8637046217d40ed862f2612183430788a30a5a062e35b92d5031630e4197967e957b15f40338abd28d601348244abd80ce2af4143947a957b076c0ee9309037e15f429686b7203a019c0b2823f2916473423f92d503165c1cb3f83391eb22af431190bca59b0cbc61c51cd83b65ab4323828725e141261438178a03b019c49d8165037e15f429685952666412424a94ab0b66506c3ae875f25e614a423d88472916109c80e800b0032005c089806307ea12e4a7a91cd259a17ec317823f03c94b3632f862f04764b328e6c6b7074e05e419394bf0d32177caef81df25bd407624a893b0afa06fc2d9875f108e10a4979847b07fa174c033944102e604e40138165027a05e4294941b0a5a170c2e786b30c1e52acb2183a7087a0a1c0298077188a4b5480e862922d524ee0b281bf0afa14b4033819d25da05cca058103079e148c49d9049092a030c063941b2d5a04ac1ee9441039e527caf6493b8afa148c033819d281606fc0b9810312760234b568015079e03f497681a9034605942968595025616bcac291cd2dcf090411b86111ccd)) (q (ReplayFast.packedGroup 6 0xdbc5ab92eb193511c62c684310b1e5f32218c42b0d16049c3af875b08fe109423a8cd5108d049e215858d08fe049c21884710aea1c342e386890d1622cc23c8a4913da335442384eb1a0a569c71349ed8b1e163499648b388e210c4093858f0b1a1094996470d8aea11c421881270856163423f870d116613ac50b8d1326b2109469f48b387be0f741ed8cf28e1b15d421881270856163c2c684eb19f915d621885750b1e049c2c68cfd0a3e11c22bac47108fe1094a18850b292111ce21294a488e311c409384310b1a164467b858f0b1a164468884250b1e16342c88d11085611fc26d943088e310c42c8858d024e33dc2c7856d1a2110c621885770a46049c2c78591266633d2218c47f2839049e23f8431283a049c2bd843088db0cccb8c41278856130409386db0d6d10c609386db098210ac35b858f0b1a16442368d11085611fc2b8858f0b1a1644688870509821094b59868b2861049e23684c108561a6c3a7858f0b16061c0c087490b2216342398d11145628a468d857516b203e409383670f92347438296a10d4a1aac39e870d2d663b842188d3508e11c3638296a10d4a1aac39e931d2d66067c218847182f61de2093c4730b2211b42c6857516b203e468d858f1a221304215858b0e1a34f46fe8ee111664f4423880e7024e4b4c5748d63019e36d2459c58f0b1a16446888c7b25ee3ae416a8c9d02921c441b044718d9a4f4408a868d1eba05246a0933708e206b2386c37f27b232e22bac4c108da11cc2c685910856163c68881bb0aea344c35d86890b1a1644239846d0b1e50ec688466f8d16355a2bac13f13da15d4770873b02e911ce99984728bc3183cab1447388da163c2c88ae688db5f3c23681a90b1610ac239949f033a163423f84252666503423a83db07e6178436587790e1a17dca5185de8bc3130435b842a89534cf41d444738a4a1db423681a308e61464215868b08fe11c4a4884c12b2511b6254847f19be12a42f0850b085611fc292846d286215c49b645e188fe22ca254c47f0952178442384770a4619ba69cc5fd261200442ef466f8cde10ac2c7858d146e17dcba945e187ba12a423f8eaf098210ac2f08d39097a142c011847b26b217c469d4d398a4634e2757c67307e611ea69dcf5b081a5f0a69cc42b095216342c78a3708fe045cbe3847b07e6108a254c4a908561a2c346858f0b16163429181172f8e527c1de82491a7231fc18a8d3a895311fc23c88470856171cad3858f0b1a389c69185210856171cad38eaf08561a2c346868109513abe21585c72b4e389c2c78d290c5205745e54e2788561a2c34686810cfa12a62c785911eea3b3c7ce80e10952211441880810c6a3abca748dd88bc30f742fe930900221782211c3dd0bee108a689c5f7085533ae0a1802699bf10944234cd5833a11bc2a44ae78a5a34522f0c4270bbd10ae2c7858d15ce10ac2c88d1119be178435085251a49292623a84770eda068c28c442b99d62b9c2158e270b221634b6e974507be5edc66a8d1d1492344a66acceb085611fc66a85712921335657397450b2216342858cd4af6f16442c6847f108e11d40ce850b281a3472ba2c42b08fe33ac57396dd28621634ba284910ae22be2ba2c42b19d62b9cb6e847f286216342b88d2eadbb337c35185e0a94723942488a42a92311d423b8767292150c62a085430ece528a6a0c149286133ae5738cdf0bc216342c9859119b614943508cea99bf2b9c21585930b2216346a096dd19be336c6688ced095615bc7b24cdf99be5b746a08ae70856389c2c6851f08fe285c50c8d091a7e1c149ac84b12e5b15c42a056dd95ce163c2c8858d1a224cb628f8cfc9a832b9c2f0858f0b1a337c6a08cfd0a3a1a7c6924d4195ce337c2f085930b1a3504668851d0d3e33aa6a0c47f1c4e10ac5738cdf0b1a35044238475033a0f6c2858d3f0a8615b450b4d418856337c3b38d4109565cb26a0c7670eda389c2158ae719be1d3c3a4858d142e28649ac84b10a823c2c2a486990a962d440a482d3192a54841bd87fd113e1c7a689c4b126b1337e2c8858d15ce335657484911a312b9e29685230bc22b9c2b3858f0b2234542bb857b19ea1a7468b4ae78a462b9c215847f265a11fc29197451c4e17842c9859119aa164c2c88cdf0b161304689869d2faa338269fc475108e142c1f9819d0a7e1522679d6dd08e914fe384870d0bbd10ae22097451c4e17842c985910b1a5f4c212842b19b633cc29f8cdf0a4e344c666453fafa610942c8842b0b2611fc2c68cdb0a7e1782679c5930b2210acbe9842519e6337c23f858d19b6389c2f0858b2faa338434e8cd499e716442c685930a5a336a29fc53f19ab14a4666453f8b2216342c98cdb0d3a548c670442bafa6109471385e10b26162c23f97b72fa210ac28d85212faa33543518cf288575f44bdb97d3084a10ac2208e270bc2164c2c5858d13fa33ac28e86f519a234fc6a0853f1f3213242668f371ce2386a29fc3dd0a7d34fe2c9858d2fa61094bdb8ceb0a3a3344be886f513fa10ac1ee8e270bc2162c26784c509a65f2c69f8f330a7f14fc25897c4afa35edcbe9842508825d1471385e12fa25f5c2c985211a263352bdbd7d3084a1104ba28e270bc25edcbe885232fad5f46ba284c109565f447ce57d78b2616346898cd0af6f389c1ee97d30856) (q (ReplayFast.packedGroup 6 0x177c32482a096db1a7463c431d863a5a4a59ad74116da2cd41c38ca496db0db45b64f3b8b8a564279ccbbb09122f3a796ca6b056a2caa793c6a50d56177a790c39d270d3bfe0ca82a09de30e447bb4edbabb65362767c4930f893b2e21388469813580c60482cb05922b22604cafb058e331a56acc0915aa5994b104ebd95c22f041638cb09d730b2c1668bac9d5f0e346474b9397260ae45424e99ad16478a72dd701054537563248e5a955b17546ea4895912a3a645564eab832a0a8a74cc2b1055e2b1a556caad058e312210ace87229a08548bd4e87843e53b2736ca79066629d272dcb4f04ba022c1514e3d88aa05d2716c64905063ea2713c1b72d9d38761da86c310f53806291948b29dd37f608a9656911322248cb4ddd838225a26eac2531141370e1ba82d52982543ca574dbf8b9e171c3174db985f20c2c18790ea9b4f369c17b830923f1369e88c82f121ed366e0f882a29b270e3434f872282b704cc1bd815a9b1f1e649ec4bb79b1e2a1c1668bb69b1f0b241658aca9b030a1c9874d71ae7229745974d6780fe38b24a2c3bb032e067c1dc8287074a25141d34d3f899e56a269ecddd02dd34ee1cf83cc9a730b548f74d35a8d250ba68dc59928c53456255972a9a271574679c37b27950d161218344895f050c257854299d7038c085812327c5337e2f695a89097212c437457fa836113c2bf4cd58912515265cd7bb279132de6f38b1d1cc932761ca83cc9937170c2e786ba98f70dd43f946e784b6022c373453b8a7612da619d0452c9d2d36573979924d12b9e92a924f080e493241dc4830cce20ea551c62b0c5a177a54fcf5908ad22260ea90c924020bdc89246318ba2172431847e38ba6172c31847db8b9a1714317477783a24ef2188c33907021a7c18845b58d9a0c92125c6cd114507aea33817080630eec1df83b9006207ac6cd8e990eee09a45ee836917b507ae01881eb04fa3a643bb824b1d7a37246c18f41061a3802125c24907760ef41df83411b1e30ca0f5ce3d00620bf476d403184923bfc1ea8e990eee07ac6b380570426092c132828b050e36e40188ae71c79092e77f83d51d3216d4133824b1c7916d612481eb1ace084c02b8eff07aa1ddc74c8da71e82092c71e802f11122b9c0b7424b8776065c0cf83b92b0a0e9c1d28e7b128907ae77f83d50eee3a641df83b9153e07ac9a68e3d04ce586c5f241eb87aa1ddc74c824904ca0a2c1438db91c7a092c01a820b1e4e21dc3f187e10fb61f440ec85b50bd607ac6c79586953f3bfc79d8a9f04ca0a2c1438db91c7a00d46ff87d50f6e19846dc95af07760ee46e183a8953f51d477f8e3d1b4e3d04444830f1c0122261dd83bd297e56321eac2811b35092eabf80971c7a3d7c01a95af0492092c02d8f2107aa3b6a125ce9904921ddc105824a87ab55fc3bb83bd077e5844307806308ca0ff479683d51112034454f83330a4a2aba444c4451b710f5612483bd077e0ee461a8aa3062a03441228ebc81c3183cbac40dd87aa3e242238f3901c202f464d80dd1b01077e13e81de81c3111c79c80e11cb64fd44444acf8de614ba210c5990b361e6a070c4211e72114c07048899936360206ec40301b910862ca859b092e2d32070c0e11b26082421086330be23ebc1828ef0884303846c9861104163a1a1eac5950b3633a2070cdd501c236041ea8f39084255541878fae8843387473880de87ab03846c08dd5006a31ec2f681d90faa206c1f285950ede166c26083d51f5e56647cd84cb01be58441f7c6f32d910f5626a84c907de3872070cdd501c23ebc2f584211ee208741ea95bf1d5610d444280cf1f1110860708faf0bd6375410e807f006a31ec6b840e19baa00d463d81c7043a03340708f5707a6102c05e85f1159e3dc403f8c9b1e72027421087b10f3e2224aa68e1c959f56fc75588850bda10f479c40e1843a108401a8c7b0b32166c1ff8e8701c23dc4adf8eab05222b9a070c0e107ab326c79c40e180fe0f542cd859907fe3a1c1ed80cd043a108401a8c7b038e2b3c7cd809d0f621f843cf96ff111203847558e1d01be3b2c32484f90c1e1a3469c44218b32166c02b80590841326e2cc859b0822101405e879b1ead2d362cd8f89169a100420780bd1eae58446c04c7b98f6099c7554c7b8ee606ac2cc859b04e63754a7482a308a6113c1ff8f391f1210047ab488981b603647658e9d1f35202e3c1833911122034b6b880a98f31e04aba44a781b6133434184a696af2d5c87b84c921e52d5e26a84cb24212b9e03e824b95ce16dc2da81ed83da092a573c1d913da1f44514c5bb0fc2092a4f6ce6d03b11fce19782d50dfa1df434f87f32cdd22ce3df80fa8fe71fcc3fe979490bb594406491e490a315740d994ba902f154c44d46398aaa18e4a12889a8e8b064c99e45078e8a1d0c24d85070a6e1abe42e88508d4f1abc35385de88570efc33a8778824f11fc0938817085614b4bb648178a52049a3cdc60f07ed1d560a38cea8e5f1bcc55a4127824e33a2386c8170ac510c67898f0109a237f2093c42b0bee11fc09397d3086210aca1e872f0ada1aea2bacb65092229a2238c5f70d6510c609384710f261e5c215869b0d1a10c43cd85750a361ada2bac75d0eaa163c0c087490b22345c65b8d150aea36fc2c8858f196e0ccca158c788aeb163c2c88367070e) (ReplayFast.packedGroup 6 0x23d4165892093370f741ef94b50a8206743b382a092af0f741ef94b50a8224d60c8875b0799241e2a88a4091a70f741ef8f64914f272409894b4910f51a41ec83dd08ae216e1e784968f531e5498f434ba8a20d2a29bc5370aae157451c4537923a153c48c434b90d60d2c48e890311fe153c63d8919124652d40c8933e8697155c2ae8a39139626aca5a8c7b03224cfc5234317862e157c2ae8a18862f243c2ac891c82cb51a41ee83df11a6276418b876713d20b144ab834b0a8227840b289070a6e279433089ef0efe1bec2ab838d13be1c7a29bc3df07ba15044f089e9058a255c29b8097114e27a43c58551035e51a44ec848b026a16944379345071a544229bc3d907ba1ea422b416587be0f7418b8767069615044f089e911a60b144ab946913b2122c332876d017202c41a38661137227bc1d986ff026e1dfc0b289e5036e14da0b2c34b13d2234c16289570cc2059229bc59307b60f7ca8e854f2bb25084436836710b61f3497a853709fe30da1a5c31713d2234c16289570ece1db4a3489d90172164c1ed83df0a960d2c4f281b726ba21b443c885b110e241c2b98583068e27844ed89b9076604dc44d899b0f95221e4f488d3058a255c44388a78cc227ba443c8d30a9627a41a589e526ba21bc43f878b071a24d4a6789e0869727a4a3489d9091615f42bd8577120e0d2c22689ea869716a4443431791a627a41628957062e229c330844b02cb27bc0b2852913b505960b289e90efe51a44ec83dd07be0e342af89df0e3e533c1a549df91a602e4454883f27ee148c4ef536581f21a8c3e452ed8bb600942e483d900260f7c08586b9252122ae3bf855f115527ae4ed89ef0bb600942e4816b0d765282453d4ed13d20b144ab866113de1dfc443809708aa4ecc141828b120e0a840ce8195296a16cc4f0944f0aae22ac4dc488793d20b144ab866113de1dfca3489d90cce122c1ec83dd08ae152c2b3857d13c2241c1c694cf114e221c296867f0c4627aa18bc9e911a6543ca3489d9091627940db878b062e241c97689ef28aa21bc43f838d126a50844f052ed93d20b1433089569337043461b493587ba0f7c6a08d1313711ea60db89e9058a255ca3489d909160f741ef8661089627bc2ae838d26ca50841a5c6f929510c5e0db89e9058a255c49a946913b2122c05c954d062e152ca3189e10cc2153c4f743178f1651a44ec86670b4a21b43fe80b128d227642c98661089627bca3189e10df650841b392ed284e0a8c15089b903e2090c1d981372a6a0d2c4cd83170f5155364f482c512ae02c43c581b709160f641ee84570cc2152c2b9858313de16944f089db10de1bec43f86a30e3115ae2b59462aa1f27a416588d2a9db06bc0b2c165120d52f61ee83df0e0a5cb2a56c57328c551a633b9468a95315044f054a387da1d1ca17546987b60f74064847ca2430f641ef912d251e1334890512d87b60f7ca3484032552132c8965469a592132c8a343ef87b60f7c1f75463827e52d2a1ec3d907b64a548159431881649eaa12c3db07ba1994333847d13e5256650e82c512b1465e1ed83dd016e02e48cb53b38162526a988c0c926214bae97593daa70f268c7608a0ca32f27cc988897c9733443c88a85332225056609981b30f0e4ecc438886d10de224c3fe93452672056417682fb29f5217697e94b0904306eca7a46d783765bca215c36f2f250d3e91f91ab05fa49aa18ed48b296255e208fcb9926da0efc48a8063023e52c49c3957907f657240ce81950b86173c14f93f1001e010418e824f05ca1494291851f092e33a435c9576863b24540318b99270e52c4ae4829f07f6185c06095e5063a10ac8b293d8863b57943ca97ba823f2e641df891500c621748f295f725fa4fb436b8079001a003c08f834f284e57940e0831d28550d3e8f2842508ca1b5ca4583bf122a52b4291866128564fec292879d025a549c410839d0295047e5cc806300f2003c006948b25fa1b5c8f293ed2bee186c42e81cf077e24541ed8479023e0704a93882128560d3c17285d505020982258d197245a0c0c892411f808200fc007800d077e5794a13811f08960a047b88179029612c4a54411f823e04b40d6540d859a2ec29f1d3e30616369a9f1d3e321ae0bd486153e385e60c348b653bd8b0213ea9c3d4b12b920a8a9b6c0432f614c7639987290ef13a1e2fb8ca49733018cb28807900862e6444a8f8f1d0e0852908c2490422082c71a4b9997323e3c44e4b9997322e4e5c98bd497332dc45cc889c97470e5c8e34b9980c601e40218041007e00340e08b99073a4c740b84b99af5a48445d1839117320f3c5e94ba3a6c62e3e5c78bce973348445cc83cf17452e66b28932d00c601e401f800d008656b41b387f317314cb608a86d7064d2e6690883cf1731484603883eb265a484499bc48d15054cb6bd6807107d606dc247841517ae5b34587521194ae4844541531d827a56b236bc6170dae558a969d32902e548460d984158f16188c20a4b05960e2c4c63d8b04a1e7450426592c0a193148cabc4faf86de4f2a743c60f27910856743966104293e76292956291134324444492b928624ac15b8932971f2a0415c8b8e9f37190c32287789f135a7cb784eab9d560f327b8c65f0cb2177a7afd56b29793d6e57e82c719913d5e3ae933c9e830b2455f4ca5a706)))) (q (q (ReplayFast.packedGroup 6 0x23ec23f8875020a583c2cf48998d3e1df41c0889928d225fc4c3972529f522664c788f5145627fcb1e88971132215c408962b02fa54da4c7c3810372202a4b7c98f148e51a40ad96d11409251e2ed802512de263c0ad83370656251c4ec89b092df176c0128339065e056c3fc896f272f24fc9cb952692cb0f741ef87cd2a6a1bec4b98d4113050d0e2ed85c90bae17444b2834312c502fe33680bea7fb1b04bb488f09def23d494d91670c463bda47ac3db07be1b0436188f4933f16442c78a26929f0f6c1ef899f1d8227da483c3db07be241a1a1c94f076e19a443d86c10d860d0a9f7c78707b60f7c3708f2b12cf1b0c4b3535d8c4626ba992c3db07be25bc760897e93730f6c1ef86c10d8626e297ad66910dd4bae9b087f8a57f1e5469d52afaf5a1fe294dc3b1076e056c4c3527d947235044e551678cce19a44ff9469130d3e7e16682b902b61fe47c7898e9f170b3415c815b12fd3e16a34897c9eaf19a45014e69a2fa475c13690949cbf27146a08a269c3b1bec3c1871c9b730b34517424d80fe00d42f6826d0c7e0f9412688149b4f00f42f68e691f3d344e366832299ab056c4be4c37827a0d725adc5ed16b527be7c787f893d73e3c1d449e98cc2257a4f2c963059a0ae40ad894e93c30d9c1e18d8f0ff1277e49e83ed126d276e2f681d883df18240f749d983e252349df824f05c9274613e8236933710148554967936a3b0451a48878a9615742a788868ff3056c4bb45698aba06cc3c093ef28da4fa22a4c903124e31ec47f4537a2ce2224201916a862724fc1a683ca857f3e3c0bf41658ad2234a0adc16502b6152429b87f91e4206f42ed8313004a0b8c15f9361267e25ac4b38c7b12a6255e1c992ea857f161c2be81bd057e15cc2c182c514a6291451e8a1d07164cfc0db86fb2f26293a491cdb91b4d1fe615f892128d2242c245854b0ff2249c39f94528ff30f3c48e81c1267e0f2c4918367065e5b9229bc54902ca056c15f87a90a6e176c01288ff0ff2514447bc2e5127d1fe649082c511ed15260b2815b12ae526ca2882bf28d21fe405c8a09137a3e3c2a48c7b14091fe6a34949b28a20afc3fc8549835e152c2ed80251f1e0b942a4893f133e26c44da89970efa1a7c37e837b26ca1c744d188a910ea15b42bb89a91f1626aa49fc1c1022a3d5c1924549804a0f741ef8131026a04cc4e489970a92045499247f9a8d2200ca2883dd07be1fe40988135026627242a4875b263d200e2c685910b2627fc29189f68ff351440d79469127e21e444c8f8f0ff2043408789d113b23e3c4cd837b0fe6291c66a8a048ff322641da818f0ff2200c4ed89d193aa274419786c32c79276e4ef8a55065e590249fc3b528a206bca3487cb021a043c49f499b9f1e043c9b183670a4627143f98a30927f27644cd83db07be0f3c98f893f145527661ed83df146a24fc98f499b87b60f7c98f89d90eba14643e289c4927f1d7428c49319262350449f49578f52059247ac9ab1d8228aa15fc2bf079e239a15fc2bf11d5229e1ca9452857f0afc7c788ec87df0e546c742bf8f16152c1f788bb036651a446b84870b4a21d4333859307b60f7c45388cf07660afc46188f510f61b0c360890791963b0446f48f587ba0f7c37c86fd0dfe23c44718795073e5c442a442bf914e233c1d9878b0a960fbc45d81b328d2235c24385a510de21fc43a86670b260afc45f886b1196344c36188f110f615c437f88e2914f1e2c2a583ef117606cca3488d7090e169443a86670b26514446188a7057e22fc4358e1d1195229e1ef83dd1a82238c09a86fb11e20e24b38858111b50fbea3488d70b26152c1ee83df07de232c1da834b11da1e1c36188eb0cce121c312886d0f9a1be478588e30df6161c47846258f0e167a1f7c1bd07de4cfc47643ef87b60f7c76088df0d821e1c43588bf28d2235c19d88eb090e189472f859e82b705940ad946907de23b4ae988a711b614a4475862311ae120c1ed8497254a0fb428f88de914f23ac31188d709060f641ef87c307da237c2918497257e4a2c26192c28f870f641ed83df255e49f426192aa87df51a43e1852d11b623ac46b848311ce125c1f7855b0a9a221e45d946311c50fbe1ec83db07be4a2495e92a30806132496192c50dda0fba3e1c8eb28d2235c24183db07ba0f7c28e88df07da0d2c45d962729564a8c94d92a111ce14cc2ae88e31eca23c21a5c1bd267d056e0b2834b02b518c63188a470f16293a318c7850f0e291229bc1bd079617242eb839d0cc50d2e79093612935056e0b288870042004c05987c3079e23d41a5809702b614dc3308907149514de0b288870042004c05988f506960f3ca3489db1f1e18c424b83d907b64a2495184032585056ea3489db28a214dc0ad47c392ae09fc4cd415b835e1f0c0ad89310596273a3e1d34510de51544a082cb14890d2e1e79451012e51a44ed834b0f86229cbd689d4914f5154437934513c254447c288a68f8751a44ed886b02661f141b989e50aa23e149fe87c30ffa53044d749e587ba0f7cbd68a41263e1d6c2a049e186ce549a1a5c86b035e514404b89cb13565eb4525834b02b61f0c3fe89df85aa54824edc9d9148a122c4ff49d98912124c50148f58042004c44380b311ea514443588ff120627647c7892293b35eb463d8926937323fc760891291eb) (q (ReplayFast.packedGroup 6 0xdbc199933a82fb0eb42c2863118f626aa09bc631075a161409b817d145623d451c89ab0a731f2c357881682fb0eb42c28631026e174463d89a4826f267c2c283ad0efa1bf41d9856f118e28645098a0d134619a409b89f302fa203c43d866d12fa056c1b787f282fb21d442b882b27d2167c29c817d08b61422334d46912fa236c50e8a730cd24cba318c3db07be3b042b7852e8ba30eb42c28375115a1bf4bc981b711c50eb60868317124e221c0868317124e0eb42c288990ade288c1d9858d0f0e226c520854d0ba221b43e6894f141251a4318494f8cce294a44dc10d062e52b4493488780ce292a3f9c333102518c631889928ba31e1c443859e875b0f741ef86f90dfe3c2c5204317862e04342c285d1149606cc3c383b30ade288c1d6894e8c6319a452945d18b0a043418b86310ba21e14529463187ba0f7c37c86ff2e0629022e8c5850766043418b856f14460eb444c83db07ba0f7c2e88a0928d21254999899314a629244cf8a410cd218c451a45d1821a0c5c529810d062e23c42c98585021a0c5c44c83b30cce21ec41f80b90a464fdc51a43ad91320f6c1ee83df0a9615542ad8a41149652d42a0933303361d9437c8a0911e2294c28c85930cce122c3c28a352f6a21ea18bc14d076616142b783db07ba0f7c37e877d075a152c18b85570abe284c46388db143a52d42a09333033606743b289f3232e509428c859310f65c1450643ad86f616143be86fd021a0cfc2b785db004a0eb44638a1f05ca1c743f988a51346224c3708339127e1fe21d6c56f0bb6172408686b30dfa16141bd869d18d621440a6833f00360f642e883df113649c41d483ad0782056c4b783cf040e43744c3489b8ade0534502410da97a043243ec4cd13c904362b7810d0f87236c50e8959059a4aba318c87d1135043608686310f8615ec461c5552ba615bc2ed85c90d72230a3e1c967021a16142b7857b2ba6262c033890f1242244c31183ed0f85262e291810c92cf259c086898b092a242e033890a931718c408685850ade0f641ed898b13e615542bd8a032ba6188cb759295025644b24c5c967092a04324bfc49b13ed259e483810c918f16142b783db07be231a4b1d0a512fe42ba4a3c4cd24e118c60868631120f0f641ee857b128e115a318c585147a15bc509810d0af61254ae989fb0c461f0c1f68523144d04362c2856f07b60f741ef8631021a28745228a3d115a15345178ec1135e241c33289e902b61fe44c587950cda280c23e88eb032a34ec9b0896312ce24824f4c33326760dac3308962920f0f6c1ef88ad145e3b044d786c30dfe16342a683b30f9a21b42d181b711d50436318856f021a284c51c8907123206cc2ad894fa76a21bc9a296de920f4bac16189e8821b1bfc086858f0c6216142b78a190d423bda3e5c49b2d950436318810d0f95231e36086c3270d1f2e37f858f076616142b783db07ba0f7c46d88ad0a9a237c48386c30b421f34436862508fe121c52488d68b43199c33488d728d2231a086c1370dfe163c1d985850ade06dc2498a7310da043436085a10f950436539886d0b1e16142b783db07be04345068ec113461b0c3e5c7cd0cce19a47c289f2821b163c2a68f8b14e621e443681b707b60f7c5278a550f9a1afc28c810d0f9602dc05c894e94ab199c334894f929e51a49924a4f8d8606dc31186a12771291e333866d131528c685390b7099242ea502c0250026042a4f2c3d907be4a1c26a92c0936306ec0b8497f899242d24a3c0210026506c476c6610165230e1ec83db07be5c1c890812b208650f420884050f851ad681590350806411a2b7c56f0b0b23b47cf8a4e8adf147c2b788df0d6a36e40ad87f912fe5eb4155895c8adf1614294856f148a239c24b94690572261a2c2c5290ade2914473858500360f6400983db07ba574c3119025254a01e41f689ff28d2057423a45858a521244522456f8ade123c24688ea8adf1ad4294856f00420f6400983dd118609944a385810b0a02cc22b849728d225ac15589830aa2259a4b5c2c51241259e04c968f07120aac0ad8e231305251e35a856f11c6161445d855102b25a3c46788a70ff1161635a814d0b0a4baa461c6b5128e198446149478d6a234e33089e490e712042468a028b0b1e1c439887111261ad419c88d32d021a6c49083d907be04142c284fa82b30dcc2a8815891a706e419c8b2c8adf15bc469489987b60f7c3608966912f0e4c61b46b58d6a295444b8899065e26d44b7896b0d6a294c16288f09133147c51a852914964ff43118a52912f1fe419c87890a3e28d436083d907b614a452581b9110e58a4596961906fe0c3449381052d2243f2443c48d14a51ad6a4d88990a3e14a44a386b5110e28c436289b112de1fe415a88ec910f147c36086c3134a225c4438879102227644b787f893b30e0419c8812912f123c46f46b5a936226428f8529128e1e042ed85c90d6a281434f89d9112e21d4443847f07b20f6cae995aa910f1e042cf8e27110d281644c88ed0572293a4ecc69f2c7a1b7c19c832f0ff24d744b7c5db004a4e5a4a3c3b7148e28ac47a877d0d3e16444a388fb111e1b7c3118a44928f459c52248fb87ba0f7c3e695350df649f244cd49b0bb6172435a83d907b60f7c28f8529128e25bc3be869f1132056c4bf89872ba653ecb7a95ab112e) (ReplayFast.packedGroup 6 0x4342c2856f0042004c1d883ed141a1fe44e286610af6257446f857f2ba628bc48980b30c46155404c90b887630f7c1ed85a925520d0c0b285850ade019cae992ab0c46287451e855512410d0e086858507b60f741ef83b10dc2117c4ea8d4114820d0c51a849b14a6574c31183ed25550d0e22f83430a46292a22fc3b1021a17442a4855f0ad6117c2e885490762157c03389188a93117c2e883b10b0a1a7433485db0b9215bc35986af0a46205a22fc5850dc2164c3be86fb0bb617242b786b30cd20ec434e85d10aa61f2c8e6889f0d5e152422f87cd0d861b0433686310a4626922e8c3b10b0a1a743be83430dc2164c33485db0b9215bc359810d07b60f741ef89cb253623d46a08a390aa64734312889f11f6117c2e8844b256915ae1ee83df1a8215ac481471987ba0f7c4718d41119d19b62ed85c90ade1acc33483b10b0a1a7433686af0a46205c37d8718902f1b8408683ed0ff30f741ef8e5e8e3319b42ed85c90ade1acc33483b10b0a1a743e585490dc21abc22f877d0b261c7444f87190f991f2e7d585a91f211c661d886690bb617242b786b30b0a00941ec801307be019c08589b9239603e42d491408d5f0f6c95885a9254d19b61d885850d3a1df41a186e10b2604341ee83df13964a6c47a8d4114721bec38e88a5113e224c47d967b0cda261c19c815a8c6318c41b3838126c61fe2312d2b108964a9a1a1c5850cd20ec438c85590c4a21e4408887111261abc08685db004a0f741ef89d90ff20d0c1718751132e35044d4885512ae23fa3a8c6c3065e59ea1a1c5850cd20ec438c85590c4a21e440889d90ff2176c01283dd07be0d0c6a088f68687161433483b10e3215643128879102227643fc815b10de21fc43a886d0d5e1e1c370859306861d2c3a687510df625944b78a3d055a257a1a1c71d071625bc1a147198d5e16741d886690bb617242b786b3021a16141ed83dd07be27546a08a410a9a1894438889327de0cbc19c89b50ff23b04a938a350726126c2c492ca8dc30ec42c286e10d3a205c50446e18dc21c64a3487cb130e239c15c8a448f971c6437083b10cd216143c388170ab21894438886f112621fc39183670f95205ea34899311e20ae452947f3821a273c4b982b9119d1f2e2c2856f07b60f741ef96c90a5e1afc3ae876d1d821b7cb3d847d26ba0ccc0ca83cd0ff11c6637083b10cd204342c283dd07be28244de89ff0efa35042ac862513f621bc43f91cc8dc31b841d886690bb617242b786b307b20f6cae990252b5604ac43e843e8dc30ec42ed85c90ade1acc086858507ba0f7c24a8a032ba628244de86230d3a35044fd85a915d50ec62b783b113e651a41dbc97d11b60ae450e43b18cd215bc51183b70762199c50e43b18ade0ec41ef83dd021a27046a08a130df6163c2c2877d118e21ec42b883f2bf2148c50643b78ade0ec451183df07ba04344e08d4114261bec2c785850efa231c3348a190a9e1894436887910221f34336897d13b2056a1d8c3b1076e3352334c56f0cd2287424888da8cd3176c2e4856f0d6619a43e587190802132c1ed86e08e3319a41ed87cb0bb617242b786b30e311f2e33483db07be132426a8401081e44ac09590328e330f7c20092ac8dc3103c898812b207119a633486e10ae615bc50f85db0b9215bc35983d907be4a4c33486e107ba11fc1ed93930f96126c2be856f0e3221cc4ff471988fe0f6c1ee83df1492237c38c8a2a8f9711fc2b783db07ba0f7c4fd857d149228e4471871989265e7a370c66908fe0f641ee93b308ad19a6334847f0bb617242b786b30b0a0f641ed83dd07be1b8438c87cb0fe61a7449397290aaa4a3c93d849b08b628d45248a088fe70f641ef9297252614cc48c855f2e511f2e2ed85c90ade1acc086858507b227544e4869d0aa64a5a38cc5db0b9215bc359810d0b0a0f641ed83dd07be3504a4889d5137a1a749c946e18bb617242b786b30b0a0f641ef86e125261a74478849114a51b862b7810d07ba0f7c37085891a82272c4678493139d1b862b785670a461c6424d86e111c51c6646f86e189225e7a334c5db0b9215bc35983d907ba19a450f92848d5f15bc50f466987b60f741ef86690992100494e46698bb617242b786b307b60f74200929e8ba30f641ee83df25064adc26492b88a930f7495a85a92571146636183330dc110ae2ed802505c653921d6c25f28c90c5e92984c924d905f63b28740826f3ebc9af91c4821b04340338136821b0eb42c2856f062e243c34e85db0b920434359833f004a0f6400983df02160b941ba854924e224fc1d44137875a0c5c086833f0b0a15bc2ed8025026e2474487842b0ff20b9449f8548826f05f409b83ad0b0a15bc28c863118f6268a28cc585075a1df437e85db0b9215bc08686b3067e009401085d707b20f741ef869d0ab210ac8e5863102b60b9c131921323da0d0493a871d02d222a422b88752dc504de2a58585075a1df437e83b30ade18c409b88c71432268c2c685d10cd2056c4f9897d0cda21ec43a9508826f152c2b981370b0a0eb41ed83df02fa146435f96c48a33152c28c858d0d3a1df437e83b30f9a227c38c451988561fe40ad869d0a961df437e83db07ba0f7c33286af149211f423f81a30b3e1464437875d10fe1c741b393da8d5f291c7ab897888571bf40dc842a8ba3))) (q (ReplayFast.packedGroup 6 0x58a41998a4d0a4a528c516472387ba0b340e981cf03a254c414e87672e5e2732390c02314011c6600c83dd148654c4472875f059a4c7c4f146e187ba008c37087190a0223a42448a008e33172c2e98209039a073c31991c88dc3006452182cb11c9140600c83dd00461b8428088e48dc300641ee80230926122c4fe4639a2d245d417690ce8a0f2344466836d1171140624388d4831f063c51b891b0aaa285a0c7c18f122e1534486418f8aa2156c50840b592c2279c1b589cc8047032433b87768033019c1ee953103a2073c14e819d0ece52c42ee8023003e176429480190866159c2a28523273100661ee9531039e52c40e8829d016a1db4a6a8529034606743b385dd004600642808547097a1b840c788d511d2232441d88dc831f0f74a98875f03a2073c14e81950a0216cc00c94b10ece0674afa8547016a1db4a6a852903a60d94332818f0b2218e40d78719133a27c44dd89f9076a1b1408781330aaa1bfc28392e68e33177401184bd2c5e269c4d08555152118e6484962f11f914e61628184831f0f74a9881cf2962074414e80b50eda535429485010ece067400c81a30bba008c2a384bd0dc2074c1b2866513ea282c4888a2d144a155429c818f0cc20b144ad4539922206bc1ee81cf03a228b40e9829d033a54c43b383651386007c0088097016622ac3308a328a030f74a9881cf2962074414e80b5032a1db4a6a852903a606743b38365034619942ee80230032152c2d494190ace12f437085010a7211540c7453991de232446688e111b214e446e4501940e26744f889f5137614e44fc418f8e32063c47e8901122e243429c8924831f063c4e38995137e27344e983b50d8a1dfcb41418f839a172c2ec81d10cc60a341b3818f135a28ec52885391435063e0d7818f144218e451f418f82660ecc0d785930dfa1dfc67988a9113e20fc0c787cd0a023ed229cc6c50a711c665058a33138624445168a250df60dec3bf8133035e4d92370c76d2e251b6e0e681d10cd21abe82f826b22ad19a6133827320ed18c6058978e87bb26241ee8975059a2312191c32306421d743a243dd83a6073c1ee93bf12d90f767c786690c620f744b885dd03a6263416a832f23ea4dc48f7466d8fc60852334c3dd12e20dcc1ba899126c223e2318c6310f522642318cf8f0d3e26321eec1d303a20f741ae893506bd0f761c8894d072a26440e981d1112e23e42ee8023039a172c00883dd12f61aec08580f90d465aa21eec3dd0a5226121eec39513220f7434f852b13190f761ca899103a6074444b88f907ba260442a848d13110f760a483dc8c4b1c8c3a1872081471e1c05145db8c2208cc9d345d78a16522a2e8c36106ba194475045c98dd61bc43bc45a1a9164cb22c2c4d1099649022bfc6c90c3915be02280788ad715542af855b1a4d118e84d926702a244421eec1d303a21c441b243db912a22721ecc38106fe2d521d6cebd06873ae47a08a7c804b009480b840b24a9009620284032041004e00983430a5a0094246856a86870d0c23183dd075a004c1ec83db0256085c37993f52a5915ae24888e688c70eb41ec8463080a48921a1c0130a5a125ca3492db068515262059222804b004c4f783c1004a004c4d788eb0a4a14b45178a45294615244bb43dd875a0f641ed900b07ba40322a4d4691405140e13f916488c70eb41ec83db2446103c917442ba01a100c80943df880a104491943dd8802403a012c42b07b60f7c760802507b9117e119863287bb0eb400983d907b60f7c295812b143a5e7c6199231244e1bcc2019242804b004c9e885db004a0f741ef845e8857004c9e883db07be3b042ed802507ba14ac215979f08bf3504172442b875a0f641ed83df2462489c2029010878f11340b843c588fa125a1d8c55b2dbd0eb600989ef075a0ec445f82c911d50ec61d692db28d2200c1e383c5002627841ee83df058e24dc292852d0a56121405c89df127a250449c87472946169c496886d0d9a20e423187530e9a142428181830936525449843ad875a14b400943ada5b651a41e383c500261b6c67483ad1f3e280c2928b9107610eb6a348ce90026235c47388eb0a4a2e44b5588df075a232a1dbd7a90ded0ec64d78a451a6a28ba1d6d471285d0d0e4f7801282cb1d9c3a0415b882247a2086c6cd064d00863c093e880371e641c893d8802705942b783db07be0ec4009852f1d820d0c08686610856254a009c26502ca0d0c08685850026233c4739465004223aca7485a11bda056a009c2650686043400d83d900260f6cae980210b0e113c8128079075a0b144e743ad868615bc2e4870707365194a72842b29d25854a70875d0e8100860b283430042175c1ec83dd0b0e115c24b9469075a1fca1d8c3b111760d0c469896b11750ec60b2856f0a5e0ec422595d3076205941a185850ade176c01083d900260f6c1ee83df149233a41db80b32b261cfc81295ab0256085c21f91550dba053c5a643b78cc20d0a1d8c343076200841ec801307ba23b422b43b1868652f40b2856f092e51a41d888c3076d0ec608689830e320ae451e41658a460d0c48383b108be0d0c0b285850ade0f7c24a857b13e6242c4fd8a032ba6155431192c888bf0ec41a181650ade12544f9897f13f50ec61a181650ade0ec42bd979f2ba6019c3e185850c4615bc97643b18686) (q (ReplayFast.packedGroup 6 0x24d62ca876f06560cdc6388bbf2c2a314c15a8ade8633152c0cc81a10b2e05dc0588935063225044a189459836153c60949438ab2153461449418342152c0cc8177126a250418c8943128a15642a687610332165c1be83cd198125160d0854b033205dc49a89410632250c3b089450a9e0df41e68cb4928b165c1c58d029287113c7874319928206842a5819902ee02c42ca8597128625244a28f0f089210ec78183191e1125262ca85990b2e307c611849b1829251649a8943071624f24a1c9410a9606640d081752b3639dc0bb4941926a152c0cc81a102ea566c0bb80b10b2a24e44a08f11128a250c60a838b1a1125162ca859718460e2c69349438b2a166c2a98ced090a2be24a0c935127216542cc85970b3625046718d2b19b5250649a89390b2a25042428ade928324e449e85950b2e166c2a995d6927b16542cc85971a3a349c24d8d089273166c49c854d0a9e335c2448ae49273165c2cd89370912339a49bcadd0ab22bd249ac54b033206840ba959b02ee02c43b487610b2a166c3a0844f088a114ca2f8ce90b2e3c3c7b48f311f06394429984c304e2304a18cc533098633f216ac6c506560b5418c83c8926751742fa92fe92633c24762816905ee3832497ce4b0a663952496c5990b2e566c74e8c01196d24ae0cc81a102e6351c07b80de8acb14cc2b249279f460c3c72a4925924238a46f382f91be9248658e8ed505ee399248fc3bb0b2a1e4c38388f28e3b1a8c2af871c923b195432d88dc923712242458d04917b538412592f68cdb030c06388cc894b036c26584a48bb34cd46a045cb87fa4092155c30f21d102d605a891b0b96174ca0581cd039e19b445e40b58556006415c80b513590aae48d801f0032176415c82ab149a25841cf839114a231ec4e6491b9f1e176248cc0b12ced245e0d381ab00dd244e2fb971e922317c435d490f8bde198a035c06b2b89243646f81729217024c329825e921306ec0ba4907a31a0bec8b14905818e009a481c1b72f250cce37e8332920311e48f248ff8916596247ec5d30c22183c037802691f71d843af81e9049206b496c8115118a576c10348f98eda1d7c37b48f58c22073c2f886ef2642527c32885de88bf184422f48f38c2637a2411c60900b60a441f888231f4923c61c5938891df0ce4bc895368027004c65248ed80263a1a475c0131e4d23a60098f7091cf004ca5b48e580262ab2471c01315451a9e00986a68cbb004c32e453f802614fa3aac0130ea907ae00981ea91c3004c95d48df8026519a46ec0132039236e00996be91b3004ca1947f580261fd246bc01326b1235600994fe91a7004ca4b48d1802654a2467c0132881233600994da9197004c9c1405f8026017a450c01311412236009888c9193004c9ad417b802605ea463c013268504660098118918b004c98040278026009a2efc0130bbd230e31194ca870f0e1cb3c94430c4923061ba94c0917f4c0cb2f48bb9176099ca2248bba2b609ac83341378f0604da3a3c1b30e8d0ec60d983b09173130c6d348ad86ce4f8a189c1c1062522ae73d8944913b00f472b489b818a497a44cc5f12b4d1c8e2ee8722912f00f44ed453b8d2614ea443c7052dd921f62f48d3e896b08bcb5b4143828612d243dc78f2bf912b62b684ac90e7554c7414503810e140a42bc1271c2121560938f2e907f049c6bc483b824e3e3241cc1271f0d20ae0938e7e902f049c7634803824e3baa3fcc1271d491fce0938e4e8fc7049c6e547cb824e3d9a3e1c1271f011dfe0938f948eef049c7a6475380260a3c00c93d28e8f1e04a4047458aae5b6a3a1c339273d1c8e368973c8e431e04a854719abde56c2370c2691ad91b6e3458b3c8c630da452e43dd83625c82157d3ed2cd9007e00f82af26c20f722ecc0190bb20ad415c89e68bb35d8c00c43dd8bb25c8c00c88c10572258200fc2af28a6007c00c85d907ba25522ecc661055d007e00f81d303a20abc9e180190556233200fc2650032007c00880b30bb222e415c891e8bb30ddc36d42af8b96176415782650cc5141e1b4832b1a710abe157871900320f7615a88c0855f0abca93801903a6073c0e8978f0dc20f74390946b0c622414222844f06be0d742968767033a211c67491bd052247521eed52707ba141a390c6e10e320e0419589b28dc31b8439182eb003207340e781d10e411c8e00c81cf03a246ea390d1570522453a38cd5270032279c15c88d08dc300640e981cf03a2473c14891b68a73049c78645078c622412280c0b105190abea938501055e279c00c828f2da9140600c828f12550abe157801887bb074c0e781d106be0d743b296b4866704cc9b240b583a6073c9df4023832a4cf200cc3dd0046006424b83dd0e3202d42808721091223a205ac71907ba02d40e981cf03a254c414e876d0ebe1d9c474819d29aa0d9498f88d106660b0c460433391a22324199832b2c510cce1b386310a0d02d605a87190dc20f740e981cf03a254c414e875f0ece06740ca83650666250c4978933079a14e4a8c839f11e61f144a4433387ba02d4a98876d29aa1d7c199931f13310cce1ee80b50e321c8c19995310ece1dcc3af83bf0b9654e455e94a30a4a2772391d64d2a610ccea98875f00464c7c4eb40b58e320f7439182cd067e0f04390833306de02d43308a50866754c43b694d5135a) (ReplayFast.packedGroup 6 0x24542018ee286230c4405d85950b2e0ffa217c91b19a10ffe5858bbf0aa22ef2188c2d50b2a166456782d507fe17f418884c71aa90ffe18884c3098e0b540d3876f1c0a3b7c1db97a91a9607a4720832725ee0bac75f43b7866e0b52188c2d52b320e8479a84d11c3204ac6be8311082202f21d0c87305a90c667408de6817f02ec18c80bf2b810c662ca85970ad60c642a6855316d10c662cb85950ad62d8c2ac8b5c85ab02ec2ca859705aa0c641db83a107fe10bc2ad8d22885f16542cb848116b90ffe2a6855516c90e861d085550b2a165c2cd8b470ab6338a1dbc2d5063216542cb859b076e15542ad848319c50ede16a83190176120c1d0c5950b2e166c5a4854d168d0c661db83192b360e8426983fe874338a47cb84d107410ede26284c31f2e0e862238f4486333e8c7c184cf088e3cd216ac0bb0ec216542cb80bf2b82198416a8b5306322c6a16ac761017602fcae086610b2a165c16a8551182633fc18cc2c3263e5e6a16ac0bb017e57042ca8d050cc230541628ade817f02ec2ca8597017e551c5a840bf8b2a165c2ae855719f902ee05d80bf0dfe3df4217854b06320c3cada8e4a817f152c0d0819905aa05cc18c8ddb01760d9c222873b1aae392c3468930817702fc2a581a103320b540b98319076e0e8405f80bb082e152c0d0819905aa05cc2cb859b09fe24bc6678add091239ca27fc54b2b6a0c621d0c0bf017610bc2a581a103320b540b983190b2a165c67e853307420edcada8926876f16642cb84b729a624b205dc42f0a9606840cc82d502e60c6426380bb2b32376c72a43a1817e105c2a581a103320b540b983192b32376c49740bf817e10bc26384d309fd02fe05f8319076e0e842178533061e13fe1818efd2b323bba1dbc42f0a9606840cc82d502e602b405380bf063216542cb83b715be33f418181d70a662efc27f82c1195d13fe2cc859519ee165c67e8393192a370c6388723274a3bba1dbc715085e066405f85970a9e24e4ad28add061e0c0c0db8b2d076e0b0499f8cac8743165c56e8d0307420b04656442f85aa13fc70c842f0a9606840cc81730b2a165c2cd86ff1c1a14cc67e8ccf15ba12242278e128dff0b542a581a1033211140b944ff8a9606840cc82d502e602b405f82650b32165c74e8c01096e171c9838924885f152c0d0819905aa05cc05685990b2e10bc70c8c0107fd10be50a84c5098638a46af8e04876f16542cb83b681770b541ff84d3098e13447d180bb1e890ffe71484c5099e386405d8e04876f341c680854f1a1d0b5618c816905aa11842a5892a85ab0edc05f831902d2099449982d50bde0ffc3318649085e11762ca859b092d10be49c88ba87ff0c641d080bf04ca2a5216ac59505aa0ffc657876103324cf21ffc59505aa02fc1618d0485ab566c18c816901ee0b541db80df1ba2131439d8de0876f0c4426284c31ce23d1419bc6f327810c46acd833727810b56acd831902d203dc05f826505aa24f46e880df1dde0c44acd945f1222395434682eb1d910cde37983119ce23e8c2678f3485ab0c640b480f70d460c441c982d52b360cdc1d18fa3098639c47a243a38de61ada19bc0f725fe037c6cc8de105d63ddc6d543118b2e16542a98a37063205a405f82650356069c3b081a10ede0e9c65e845d06560ce419b8c7f1a4a2f241928327023a0d3416c81e9119e025421788e3076d0b561ff8310817f0e8c16a84ff0aa602fc18c854b0b2a06640d0817301622a5c61683a10b1730141668c2a874702fc18c85950ede566c37f83a3074225246028eef06560cdc5f8858b17011bfeacd831905aa13fc2a980bf0b2a30b449e839d1dde1654662876f06560cdc6418bd30b17585462344ff817e0b5418c854b0b2a06640d0876f0b2e308c058839d074605cc65e84ff06560cdc63f8bc92c2a317415a8aee89ff165c2ca8d2708bb1a8c18880f707ff36c477e86f301bd0c4635b8efc817f0b5418c85970ab2153418880bf07fe30a41ce8cc087ff0e8c1d08c02862316642cb8d170746307205fc2d50a9a0c641b383110746165c2cd8c0b2d2e165c2cd8c0b0f1e06e43b7832b066e2fbc5bf9615017e2f82188c2d50a9a156418c83670b2e24e4b148337179a24dc188832b19010c462cb87730ede523c15a8c5e85ab0c642a585950b3206642cb859b05aa33f46098ccf19ea531c1ce83a3192632b468181b92a6631bc1888bbd066e0ca4680824b03d20fb4753432983721b0447743118b2a165c67e859919ea166c667876f11461e3c0dc81f1017e314216ac31906ce152c2ca859903321dbc188832907fe306c67d94c7073a326465a86ff03721e3c16a8c7708ba0cdc5e296150315117665a859919f61e3c37f81b905aa31dc0d3876f102620243fe949326710ffe18c83a306ce0e845ff85991822165418883290f1e0e6c5fc86ff03720b545f68773034e1dbc19282d326721ff44048c1710260adc19b8bdf291e2dea194cc1507463422188c31906ce152c2ca8599033206842cd854f0df630546688cf70162531c1ce8173192a32bc07b959b0f0624d46e18c71062207a419483b3034e162c3b78eef064a3a9c169845d09fe543499c43298b32166c1ff959b06523d447a7853308723d22194c5990b2a33dc2cd83ed19a10c460d385950ede0ca4169933910021fc4188824b1a0d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbfc2ff80bd03d2002406e84eb0176035c75d8287260e4c3c0218ebf0822357206bc00901ba13ac2ff876f034e0c9c0e687730ed20684346947b05c60b8439e800f06c64c1c0f2825711d608fc48a857e8177002406e96f90d721a3475d4089801202ec06e40398012037401c80d7011203ec07381c71cca0c0471d816d09da04ac085804f0901071e06b8089060a0bf478f800901ba13b46ac40fb8fe2200476a40d78072002406e97a9017713ac19b40398072244400480dd01121cf49b784eb0de6285418182ed1c661a346ab4089811239941838de681130c0c43940398ede069c0f483270012037401c84ed01120c1417e8d591e3d022601c800901ba39941808d591c7500e600480dd25ee33946db8e3305d238ea004c0bb01f613bc0f780bb0982035c16a80bd01f65ea4107808905ee3ad407b81d50bce165c2cc93511dde036c488876f034e07a4193868d05c20d3474a83d700720c646b081c71dbe5a5448a8815103a3b8c3ec87d700b63e940ec8247001102260f7876f034e0b5407d97a903d20c9c05e80d70bce071c30280bb0982166450a80df09f23b8497b8db11dbe3bbc75a83d12d2a22e4342881501123b9a0f7c2d501f602ec10c84f3142903ee06b80fb060603ec06b831905aa28541828a0e81f70b5418c8d6101f604ac50a40fb817603ec2a580f7079a13ec74e8eb481f703ec48a863d05aa07bc50a82198606035a0f7c4f1017503ee06b83191ac20c146c640d785aa069c0cc84bf25fe04bc16a84ff2f5202f41d084bf1a961f040a895551dbe086405d84c10ede069c0f483270066035c3df87d9122a03ec79281ef1d7d1f0627f955505aa13fc25f8d4b07423b7c6de8ddb05fe3c0a27fc2d5097e352c1d084ff124a3b7a27fc7c1122a0b546a58447060e3d8c27f8f968f83245431ecee309fe111c77644ff85aa101c05e44bf87420c6416a8d511c6e3904aaa8e6508a6366418380de87430c6416a80bd074200ec6a584be87430b5405e8319074212fe6a88915080639121d0c2d5017a18f416a8d4b25fe02f405d83e10a9607a41d084fb1d3a4eb448a83cd08063b0a1e6c2ed05f63bf21d0c76f034e0c9c16a8d4b017a179405d84c107ca20743e0831901ae05440a980fb0742100c1768d61122a3b8a1d0cebb1bb636aa07dc5ff0ede069c19381cd05aa02ec3b985990342166c34682e305c2003c00b81e707f218742ef82572a3e14ac73540d781f6035c06c80db097e5d3c76441ef862a07ba18cc2d50632285405e80bb09e20e842088ede874302ec16a8319142a13c46a580bd07420c142088e4087430b5418c8a15017613c41e683a101790f3627980ba863306640d3807101ee04ba16ac0bb034e066416a84f1025e02ec16a84d9079a0c649fa8e54879b0f340ea80bb05aa13642778319124d0f3605d82d509b213c427f8e1886330c6405d82d509e213bc2a587730ed206ac3b081990342114c21e8173101213fc49089171c960d9c0a9934d046a0f343a0827d1255248618c880909fe24842a581a101760b54278819908a605cc223877303561d847288dcd269a08d40a8866104fa4cf4495cb1305422252490c5330b2a165c2cd95d689ff202416a80bb09e20f9c27f8de690130b5405d84f109de20246fc8873860a38a2404c54b034202ec16a84f10332114c0b98447087a13bc210880902a20c3c7b18f7d1d123e5a404c30f1bc10c6616a845310e61c5c40480bb05aa13c41f384210a9606640d081731242245c22384ff1c8a0c647448e5089ff4d3411a828709fd248621e82d4922f392c7848287269921ce40480bb05aa13bc49748099012114c16a480981760b5427884ef10123bf41818e289013152c0d080bb05aa13c40cc8173061e02ec16a84f1084216542cb859b1c1210f42238e0d1c2614cc22d892b1d11107e40f8841083d0b56439812b101202ec43984f31e8a3b7c16a83051c810b5605d887301fe041c29588091ad63b7c21081a70ec206643b781cd0bea24c4a2e8327122e009c99e80a905aa538a404c873025624cc496887310120c044908d512b0a3592498c5f504624d52404c0bb10e613cc4988808926724b405d887309e62024182812b126310146c6492d90e624840958d609243101440448738176152c43984fb1d3a4eb449693f5124124be9fa8e64925b3a746fc8e2905de37d2495c55d19c524961838f4490e721cc48886f30be2249471b8de705da246c71949258de617c4492830305ee246c75a49258de617c46fc82eb1bea246e39d8e6a922324447bf830306123b62488ce371bce0bfc71d4873834e21860cc93f5025d202621080bb1012391443084f30de64eb411a863690c310844048e451dc63d8c43083071c1121862108ee306025614782480988423b8c05d83031c120c142798f6290030c1471947f185de0bac73246ff81625a7229ac6110c6513fe3b981ab0ec206640ef83cd05420f6a240c5351aa2101472043b7876e3cc42028d7a87ff192439d82810cc50ede20084091ad50e862088f44862329bc533854f14d10b560668dbc831f188c3138b10817f179401d83e481770b541db97a903d202f41d08219062202ec97f94de81770b541db97a903d21dbc05f85950b2e02ec0c787730b324eb448a861d0a5e195447543a187423b7c1db80bd10c20edc05e83a11dbe) (ReplayFast.packedGroup 6 0x4ac8288303211125de13982710806104484c811f1f7925d639683188cd309c4133866908a647644ad93ed089e57c420689b7081e10047fa961123b525ceb61861511d65c9a4b8c51307f11abe357826904ea416a4b7cfb70822111c830496da30a104c7f1496b801e236a4b3c4f30d6d25967f184112315257e223917e92bb0c1c8c6495baa4e0aa24acc8df1c79255e0968955824a03ea4a9c8df01f5253e07380268f3f0174a2c464f8a7e193a298c79f0a612536395821892930a7cb4e4941833e065c0b9493d8a7e150249cc11101e924ce1a694cc8f4f045449740d981b21e9c44682351266111caa184ef126b0c0c18391aa92672484aa1492f821a0c9c306862e8f3f5c6c2428c0c8a635b8454b43d38ed6151a06cc0d90393082444640d9887a4fd449787a701b20c3c223917481b3114449789310f4e584449980d9061e45ca06cc45308b60f4c07b830f229a417441081c900b61824019807f01a2026c3d887a1103e1e7c1f8841d01b6036427e853122ee4d448b04933861e45c2497d3f5087a24ba498c61104665e82497c045125e357c223923e925f01144978d5f246d24beb08804508a6357c91a917d126242523d3d543008a1e9c49784f11abe4422498c45b124d24be3d39543125e111c2789100925f1e9caa1892f09e210f487f492f8f4e223411a9543125e13c4862492f911a08242f589250f4e39c4495c453209d249e13989268f4f550c2788447111a08d4104954309de1364497843d0f4e451486891350bd624942299054924b09cc49547a7ac22550c4468209046a08cc27484d9125e249421e80b5008a24c486990cb217e433422d853308a6474c82680d100fe2b443d384af0a86500cbbb87df11ce051c13190c11f4924c6b089543111a0824277892f087a114c4988273060a4162498c931060a44e2498c3052262416422d8927925616dc493492f911a08d4867954309de24b61829140925703443e9c0350fa6248a493c0d100fe4f9c49149258a4e33a23d3c45b0f4e107429984d921a1248e01a8f4a924314a46744917a2ea082c8de49158c6e24467c783da920f084410d915091eb29ec1f68a7e91e70c3c88848db83de0b8a327c64f0865232629f8546917322dca019350911b550c295863690e70514013486190c20c0c17590f090c3440417b91f2904341748bc815121890836839820d211d20260a288018282009a3f8c02b1aa51f060ca94348f7f0ef408a80fa8ef3248c48390c68ee7533ca0793848edf09640a2944b05411da62fc801280d301a403280fa8d071a0c252476189de38aa39ec15f01f51b9e373873d228a133c88f473d8986131489246e7a15a4522342d32b2ad919061a9808f169d18f604780fa8c671b3437b461d8dfa0dec4284605837a04f41c981708b9317bc446977c8b83139c337406bacce1aca004c00900d5166e00488f48b3300244794597801217222cac0092bd915fe0048f8889ff002496944f980123e6a25fc00910411276004931c89030024675445d80124c52210c0090dcd0f5e004914287a300249fd43cd80122af21dbc00911b50e86004969e866f0024aef43198012527a178c00923c10b5600493f084b7002496b424d801257a2123c0092651086600495e283df0024a3041cb801253d20d6c00929f1017e004805e835700249d141a7801223220d0c009262d038e00480e2833300243bc40fb801206b206fc009039e1c9439686552746177a06ec0610466507a05ec493177102ee2e785c70c6502262748e2a807317dc1ff40298bca350a004c03900521da40d381a10ede3ad40448efd00123b64185830d1c6e37e46a58931064e52fc24e836280131d840cc933d0052037c74a800901ba022477e80bd1c6e0c3c6fc816d0e7e11046ac845101760ea477384c11dbe36c419f824c81bf00a40448efd017a38dc1878df900723ad41a6800901ba05b43b08199267a0a041d240bd817a00a401c8eb50ee606ac2fa80df04f20d3498d930704620034151825a81bf00a405e85f526f63a5414380291b624fd46b0877303564c6c1188e6f05460a4413580d7819a2a2205ec0290b2e166401c8eb526a23bbc0448efd0d060f5c00480dd017a18142f180fb01ae037c71b8d4b26f613346d881ef1d2a072c22082871dce4c3c31f8edf0b822054ad441ef8ec2066413c834d267a0e9a06fc0290112037c77e40fb8bf600a40448efd1c6e037e18780df017636c2044c02900723ad400480dd034e1dbc04497a903d20c9c97b80fb12221cf42fb868d001203740e3c4eb0d7503ee01480391d6a1a343b781a701125ea40f4832705c6003c17080bd03a617fc98381e501f61dcc2cc876f0b36071c2ef823f2af218720e3c7690342520a01cc03905e60bc401482f51dfa38dc6a58df90012037427b8336807300a476c803905f600a477e81c7011202f20e3c02905f63bf417b8e3701f7190407d80432acd03ee0f4861f005235842088edf047e4de201cc029007237e401480fb2b0a38da07dc2f90012037467280291df9035e004873f01b902ee004845501b900e676c8029807200a49fa80bb0b2a166c22e84211ce233a41db8f4e8177069c01c8861005300e405e8d4b060e0bfc05d97a900523c7c143930f08063d1205dc0391a960c1c05d82ff1e3e0a1c97f9475275902ee01c8d4b05da)) (q (ReplayFast.packedGroup 6 0x7c2fd930700160034021970d094a09a44cc899512ee10144cf88f3132109a64d0838b005209942fd9307001a5c34252804300164c3c00f826904ea36847dc9079081e101483e907b11e7183cafa88059cce06843228898894b0e2c01482650bf64c1c006970d0086268498784a5132a25dc2088992894b0e2c01482650bf64c1c006970d00862684987826904ea3ee483c841120fd0e2e252802904ca17ec983800b046252c49ca80432b0623cc987801f0f820a8c72d875f0ece05fc33888cb0d4a1d041c5857b1309129601482650bf64c1c021823f03ea002cac188f3077e4c3c00f8565130200942eb83fb291620149f680c90a2219244ac849d094a251a479c8f3005209942fd9307046252c44bf80432b062684987801f0f820a8c72d875f0ece05fc33a867111d60e2c3a0857b0b0233a44ce8a9491e700a413285fb260e010c11f81f504ea2684987801f0aca26044ad88f3130e0f0c1c48a5e9303514c4c049a19cf600a24cfc977132a2a9c207826b213526761348275214a41f485a8fc3080a0a6426490ab215e142c4a549999b6609ac74b499796820ddc6464995a12e09ac8ec4993a13e09ac8ef4991a13209ac8ed498d95ce5e64934840324b1056e7fb898d02b63fe24c6c403080a3ff24c5c8dd0ded2626091812901f526061e589591dfd009601289812499251e27d8a95128e1b9a4c3cfbb212525fe1e593d9032a516a4b9c973213523ce16088f28acb19d42b249779fea09ac7de497381a2033480d495b803e00a4132895b0aca0a844ac85872b0605e24adc19d032a560c0b849598bf609da479c2c52d3522660d386628d5f07a412481ef063e08ee27c85de80bb005c47040298052256c13286af00ba113c11d405dac5a25644bf805d053908ee4b985ef0d5e00a411d895b04ca23cc14f96c311325c9a479c5ef2962114c13b88f3032a0314a0c939519d2466a4b9c02908a608ec4b246af8052113c357496f833a06540ba49318bde117a357c93100c200a44ad82650d5e576c4ac496d8eca1d6c37b4959807e007c05981bb119e2562498c9310c2217bc014895b077e099435785c9034125967f489651fca104c8ca4965881a103c7f649318052114c4ad844508f2479481246af803e14140bf864312e519a649a90ce8acb1db43af850502fe190cb6188eb0ded0e2e00f8e5b05461d7c3b3817f0cea23ac7e2402984761abc324895b077e007c132838b0bde00a433186692962125c3c985ef0c92112c33185651baa1c1c10c81a08acb1d9c44c8740805308ec014827512b60e2c2b29061126217bc3578649003e099433489869263036449894b08acb08ec014827520ce15942078fb68acb08ec014827520ce0e2c357895b04ca007c33494b12c221004831438b805209d411d906d12ca0e2c4b744a5877e12921c5c965047600a413a906d12b6111c830840320c610e418e90650256142c82690690996112c05f906b07120e2c2b24965847600a413a906d12b6419c2068407082641848318fb70bf20fa428f831c894b17dc47689750cc500a611d86af0c92256c13280292962453c25285ef12ca198c24b8447089625dc3c9917f231208244b691812c2208da4b6c23b0bde1abc32482650cc6417c4ad83bf051e3e943ef881b10fa463437987250799259611d84a50bde256c01494b10d5e192400f8265230a25947f1840f081245fc8c08ce90cc611449ca860f0f26002c4638d5f0e812596b0880d9230210048bf44a58476259425289650476462c223917f08064604031895b005252c41fc823b12ca10e48c1918b20be1794095850b218e461c06d84cb1a86205420f844b2311259611d918b12b600a4a58918512da1034203917f230217e41f4895f80c6147c1fc402984761abc4ad801f04ca00a4334c5ef0c9219a2014c23b2316262401491810806257a014c23b2316262430d948b09fa00a4252c96512bd00a611d895f04761abc324801f1316177c340812b2ad2431c8c38029278a12924c5c23b0bee17e48c6917f025655a486391872f0a38549934989847646144b6840d080e45fc8c085f907d2147ca454981a4ba104480c497ba4420c3c87c46698cd2198a479c01f130119a61df82970c2225f216ec2dd0bbd09c6479926a847719a4324827112b6099411d845312f6113c4bf96050bde261e331823712ed26166748983a4b2406c202924e92ff021c716801f29b204f422a897f1303396c151865b02fe232c352972692ff00fc0ca875301fa05d24bdc6690c92256c1df801f04ca0a5c4bd85ef0c22198c4bec62f034f23740d3497b84ca08ec3348e2d010e256c14a827108a6007c4bc844f2c0925e601f94d9117b231425f423b8cd21924139827112b609944bc94b1047617bc3318977117a425c06c8236917b17bc138827320e2082c4ad94b1051e25ec84d844b213a422411b961121323e943ef881b1ca60c0c26084cf05d6414485088bd210525ee200840f213258447de4977aeba0aec3ca8eaa8477256c4bc94b10cd21924139827104ca427c4bb90970bf2198c223909b19d24d8ca0c95e5032a101c11d82a32f3a42624bbc27104e6427c4bc823912ed25e6334827304e2256c1df8265052e25e484f85ef0b9218440d0497984e609c44ad8979212e111c21e909b08f24794203909892f309cc13884111f7a) (q (ReplayFast.packedGroup 6 0xffc39a873f0e5608644eb8b910a5a256c44c82c3046e52c429582991312572c73d8497152a38ac22b80930c9624cc4ed88fb2201276e4ed82ef060e43c24edd14105da483a4ebc0f3005209944e989d5877e1c3a4e9c0f300520994b4e83b91f1e1c3a4e7c27728920e54b4e49cd91e650aa4e5c08f2c65272603383ae938f0a644ab49c58bea4d34118945d13871f0415149c1827a0e9a388c711046d253665c87352bca0ee44a68cb893771cacbae8198933317bc135494d929a4f224c8c5f10e4e0f3245fc64506c922f62fa945c8e2318441784267a336099c7fd470f8bde399cbdd87350e560f32270c297046d12c6270855d0a9e2d7a252c70b0e1e238a0e2c70b06c903ce07981c5054d0d4e1a98420855b489436e928c852b479411c40f3838a09940798f8f2d3909ae27c866284bb1c44b2940f3838a00a4132969d1322099414a807728e609940e2969d2f7603cc45f9781117609ac324831304b903ce13281c52d3a00a44c88265052a00fca398265089e5eec0e282ad00520a54b4e803f08a61154a7488bf016a08e40308207117a24fc0418e9b0e46009c9b880f309f61a7c25296a909620c0c49a840d23691c6638c96bd1d3e467a45dc5f71e76198a236c31929ad09ae840826b0dba41d2214d32b291509ce19b939884d709ac133827320fd0b162148846855b595416282ad15610a5614a87a91176071415382652f7611b245dc295038a0a9c12080292b0a3772236c241047e17ecb9842bd8f3218ca154c00907f9032e00e80ca852b071415441d78d8611b20e2c295038a075c13289bb1f1e05fc02e829f00f235bc01f83cf1175071614a826503ae07144dd879500521cac4e082bd136d071614a89bb03ae0994b80829f0542065499f941503ae4fb44cc8453038927063ca81d70052099439d863302fe008c15049479d36251a4dfc8f3033126e63b28351064926de1df829f054201944dc49b380ca081202ec01500b919c68be916105f64312282c9b31f82104459942bf8b9e4e6212dc79104b50af633a867083af00a40eb872b0e6a099432482950cb626ec1ca8b4f002a030415f828f00320efc0cc82a311e6186410241d7937609940148641052a0efcbdd82770a0a07040eb8393169e37540608dfd01f5075e14a82bd04ca26ec7c78f5f0d3e09dc2fb89592c160f3c4db81d7067645f24dbc69f00520d9c4db89b5137b157463c49bb84ca0a54af249b9835608124dbca81058a2f3a4dac1b3035e2a024d9d0a32152102c7df49af89a21b9a4d6c6e709aa472a322c6450e16177a02ec00b00b91b4e68d86d30bbd26ae361832f29f922268b58889081a55da4d4d3cb299e32224d3c553197926962a68559198124de49b854d0a9e2b92338c28f003205fc33889a391d623e24d0d42906ca1c4425b499f959a121c56f499d8a7e58024c3c32f0672261a4aac1ad273123ee47d84d109a648b247dd22909aa49222b2c4cf22090a5614a828f003200a4132947511f625542b282a1032a4cf439a899c92ab17ec6d28954933b099401485fb260e00344aa95852d861f04150495592b20e545a748fb84ca0a54a3a80292b0a17ec1478019077e4dec9879307001e23ec9f68565047e523415091e5033a06548128955089605ca47dc29504ca17ec987802928ea5614147801912b20ffc39f8565047e07d44ad838b09f623ec56a49858b320fea4c0c98122463f64202912e9303260420884031fa126067e7840b223525e6807923d081648ba47dce2b152a30cc94886e7205223ec36e8411098e4a4a4aac3a5075e1cd446d93129203441492484cd248123ee61992910dba472a479c6d50da2177a45ec03f261a4c7c0e088fa894b1adc2528980863b0654a6242c3a6320b0c4c24295851e00641df802904ca090418e82390aca0f3c45e88bb0c820a540e08954917b0994229844512f2113c480899c863b099411c81f5063a22f42fc845312b6238245ec31d0472099414780190aca090445e93ed23ca2674470c52d117522f613283bf0052190414a8956863b08e40f981f103ea099414780190aca09041df802900ee0c742fc8453088e0fa4294843d117611e43248641052a09dc1ff89210bbe091c39a81ef2aed0c76132828f003215941df8029117a1cac39a873f0e76066418e93ed054247940ca81a311c20e942ca83b70a6d2386150819d077e00a4132839b11e63b6c29188ba863b0efc3208295048e25e418e83a509ff06ec27f431d851e006412c834d118a238407a85370a2a0c724bcc295051e0064aed89791c5922f6132828f0032159401483a7075e019c45e93ed117647944ce48bd851e006414a8259117926769f682651db6113c0338ce923cd071622381c493334fb48f2969904ce056a4cacdd5053d264e32485de93231cd498f48bba7da33a424b88ba84d74574135906c930f2acc1628c68930b0b145624983a2ea099c8ea4981a2fa099c8eb49778b2a03d24adc28f00320efc32482971131071601488bb19d252ac39f81c5128f099461d84a5210123ce0cc836503de1b62252c4a511e62b8c1628d0a91e75dac1628df0894b1a8c3508aff058a34ca1a9c35301f50e2e1478019077e1cd432a865b066e177a13ac72b0e6a0662134c98304d24064200901684d31024207924c805309940149415071626841328029261e) (ReplayFast.packedGroup 6 0x47e2556c08b131125ce0e1896881a725cc06880d31f792a9e47988a2954750b45d74a91877609cc6a0466d8cda1f0231ec08b0c79291e007961c87ff291c1ff8fe4948f10042078fe6865b0cb45234353a3d60d4a056c0ad014e231253fc123074252622a4c0e707a110ae5318add0aae2b921efc54907be10aa53eca7d099240ec200903294fb29ec82046c988023f422b6c6c90ad91c9e2609399186519463938596878f0f1c0ba40218f024bd4010435986b2194253dc401207129765408a57150e1d1c53b4a55805229c247dd7672f12297a2b2c8fb21f615948844549a4561524805409583460252529c2f5061a43a2358c5571a491aa635486b10bbd294680a830f1f950cde19b84b6949f293c18282ef1fbd293e80382eb1fdd014e0578052949b5ecc3cd47138c4e30ba328c6510e2528fe8f28a3e949727f46ab4a3b947647ca283c02916ee2dcc2838b749493183c23e4a47970a0cbc5b94a459cda2a12521c60f05510cb619d832d17e91acea5c853d8d6614f47ee4a4191e60c9a51fd68707ee574430b832686af19dc1ab456d8d960ff21abc0c905490b9e07582e682970d5c0a544738ada11ca51ec30b243528ee91f82f922e928e60b08068946b155c5774a338be65e9a077c0ef06c525ee4bd916e945f03ac172496b91ae11d21b5c56b0ab20daa1ecc3d912d528b690191fd080648324fec5d513f928ae64583751989289e2639250944b0c2cbbf427184e24612511d75f232528866788a2115f2122c6764a21890e124c56c49978b864e9a456c4bb0dcd1de6456877892e31cb439289be925300a4494494d8b864f7a499c2e52e2a0f42494c01912520acc4b040eb81d62532448c891132e5dba373c9330dce134c4b84a1f8f2e1e4c35b4a1d8e0e08623f7c7ef059d2826ad68357051918a63148a0894370e740bc4a198bee13e4392866292b7256c7604a17ae9e1a341bbc0ef01d60ddc17046f78f221bda503c73b28a5279eb1f8a0713cd285634686ba94275c5418c4a11977e2f042498a7c941f10048974a0d85ea0c2c8b4449d8cc2061424e4a0b8cc20ea24f4c7990d9a5d5a314c62913d2331a504c9e91765281eb1f902d09a24b3a502c791131526fe1de89be9407499c858814f2279217642e94ee94034fb49c5931093ff1db43b3869911ad27f62e38662831f063c5b58629161d27ee47f8b9293f3108c22b49f785722e224fac9f505660b2c55849f595fa0ac463249f3969629ac2448b6493e32c3c5eb8bcf0e8e2e9247fc8ff05660b2c55748ff98c60ac457d40bdacb63ce4b2d88ff017927be90c921f0806485a4f4c6270c462ed24f3d29909a64a524f2c8f311b10abeb28861b055d1f9e43b87e72ac112c62ce84b08ed302d43b440df8cb6037a4f1c55f2dd10cce1ba83328e3b0e3438e4013816a004a476c0b511d907ae00f81ea876f06ec1db45198f121462461c7851185239ea9888e691cb171447248d1816a2342450c0b511410b3e01482ce85a300a4168449f809a127a116c6950459012613d804893c306cc86f495984fa25623b7c0c10edd22aeac288aa913b00a444e489b8226226a320c2810c81050e3848142835707a40d549df8f0a541a4eec38d26c91056246841493af1df46c949d586ea41220c2c0290309274e184830b2211095e0a08256938f54ec9a849c5801e0b52133c2672a5926ee935924f09aa44424c3d2252202135491f46698d1a19a24c1cbaf07da2eaa08cc3252d46046224fc49f1eb925c626389af252525ae65a838d1675256e34b9689116d2366b5188d884af007c12b8362929b03bc07d41e592d607923a1d21f0456402216ec6c10e85046e16f811b05c1095e12b82dd06c118c63188eae928f0cdc49e4935811e098a499d1cb135a4f34373492dae725b4a48bc21d23611be63c086f925ea1692483c6a12cfd2386204922291bb08e4a3a823e8da71b4c0cc46e38d3e1b8c4ec474786f61d1a405c381101520a641482de8d6714f47f08213229919a634580f48a7b082c10e821b1fe108b61a882e0844b241c48b420380d2080a111c407207108861128223231608848104223844608b47f14225a43e45bc112900887ff10248c743d3aa4a12ec12e41ab849206aa1c7c55318450e163aa8542828f067c1e941458b9e051429e802702824da204ac19b012a04620a2c147028a1c4a1c1c2e32bd50de618c86b286ef0eec07d436b8a9a2d8a161d6a70586104c207922a8587402c20690128577555437b40f389de1ada049c09301e62cbc1bc8b42854f00244b880fa82ff183436c40f386d60e1459b409387060e3c1bb8c8e805305fc0498265005203cc4a682bb054e1e6499e81952eba0a820bfc09304ca00a4079894d05761e6415383bf0bde02d4324827711ba26ea049c0f30bde02d4014826501264d3411989d3296258d44ea862b02fe0a7cb80873b0a5a125c674812b1306099e3348935125905fe1df8649138e2262049c0f30bde02d4014826513a6024c98f8f8f0ebe1e544e28277046e0a840f980c10f8223344a3409393a603cc014809302fe099c47082312b0a0a663e0829c84cf03cc4e993ed0bde00a49bd8453089e14b411b8ce923ca099a0bfc9d301265234079802904ca05fc56a89c5054203043e08e9b130e41d2049c9d3077e03cc2f780b500520994320864904ee)))) (q (q (ReplayFast.packedGroup 6 0x9be0ad826f0a0932b611f948b00492386202912890c32384805463990c218e2389d5f32df61c4a1abc3df2d320c1456242a5a9160a941ab974694331d943ad8a18811f0ef43df80eb011d2e6e8b58229043e19c248bc4f1025d08f6a45823c82972e6c48b408f811e052a5b3d50116cd32960d180f512092e2e5d28b8b057229da2d3c7810b4d328e0c28d9b2d392c1e0f894b095372c1c54d4c298caa1b4a5f3c1852d3a0efc0cc4b0780522f9c6174a25a85a39e479548db9852236a1c4c4f914490dc61c48371160d32664308c99219d327e263922699330bb48b44c958b1a16442c98cda94cf45f410f924a922f245c8234257803a095c13145538aa6299a649ce7503f25c2a400c35d1d462002638d01f019a4272243c1fd1a2510be243842e92f731c44bd830105fa46ca647d2a3207a102c9614c8992ba3d7496f41458ba605121ffc3ff233526bea75895c935b26b42a589ae934312ec4d04b6f814e50224c9c4f72df1239605a88e4929f074c4a7499183a2264a0f2d54f03c905162e681448e631cc44c84b1b8f32262a4e7c281139d1abe0e986ae80d717c403546e386721b8a4d6c3e1135926be1f089ae934303c44d0436b9e2a0dac58d4b67985a308c2ab8b1e933f1c8c0fc88e8885f367c217899e96c3500c382842d169d24b649685c727391ac63588b6716de153c5b04c8792ba288635e92de812b025452049f380522fa454e82b918610c96479832489170594b614487890e157c510448793e6122c2498486990b31fc0aa8153209d121e4f984870915320e1518995033a4e6a217c493085d3206bdd89fd00252c561b98b748213237c0bb41018212040401346b18d6215742a88d2c81df0b8c07782e0940700a458a82b91641118e2318a0298ff43e490e815121110c9604a832498fb2c645908c77859a29624a4c1851291162e2c58a96975307c4b434b478ea62b6646582a08f0f1e1c91f4ab3a9ba07ec3b688d893a70ae455c497ba3120c1493a495d92f62acc4e9895d218d274e18082ff21ad25ee4bd89d322fa0c348624a3d8eba2b621a7ca3d069e0c04182918496272d1c5d4837316251a7634e8c08947b0d3c51e917498eb06dcb774c71a5d24872637c64506c52ace18182fd060a4462156c2ad25152abe40f841c928f2abcb9f433d8f0a19fa19ac33d066a2aca3bac1a90eea211a0a3c5cf028e251a636c84708ee19cc1fe4c6998d2134c262913a964f0b345934bd380c215ba100d2fd2622080259ac4792ca22cd2566c90511ae211a241cae109062b32231cbd308c52ede5db8f5b17ad133663492bd099a44f2635d1a7258a0c3c89e4c69a2824b0426392c4925b563c09f892c98cf14cc5784bb983e6234a49bc93717712716b2489c505bd31962d7879c96c7134c5b14c63a4b649cc2019252941f10345074b55853e0a8c1418b5498c3241423d4c5f891a12c2628c927227130a61dd82de983b09445de4c1b8b9e558a162c027120a0b1257ec75d15fa51fa575c03707ca20743dc87d7013a560444b8aea9827184cab14c11823e5e74a58815c980b00bc0394c03929655b25ffc40320012e564fa8b9517ae0ae45434b4b8f2e4d4a530ca6116961034207904a97f31a8c5b4d4392c9522e627d851b1171252e9f68b68818b252c06280c907f12fd6450942917792fc688e913f08223f4a5f7d75b09f52da65b491e50b8659aa5f6c2d911d117662ec82e097c317bc4a6862e97a7054c0aa9052961b1c9439683cc8a13002c99840a38d86043c2848e7901452c165828b10905356242ca829b10512c2e5838b0b162627545864bcd82a2055488b4bbd8ea60a725dccbb915bd1ac63588d3096570b2c5954bb995f2154c5774b9b8456087c7f549f793ee2e6a595cb2b05622c3a126c2cb05623182065c8b5049a032c0854b89a6960a8a3acc75911f524d60bb938d12692dfe0e881f5052e069a518d043019a28c2055c0c7040d029605280ab004d284e50986b886d30da45834b3588ee11d40639760925b4e74ac785cf11911eee59a892d176e0b2c3dd4b69a7da479445097a505392d8e267910a96bf134492b4b55833a2d460ca817085af0a7c450829d0eda1d9c3a980e705ad28e60f481ff049228e445a4b4d8ea60a825a3c38d168d2d2e8178413253118c66b897390c610806b2881ff0402019423e4b4786ea2c1a5a1c48f266d2cf62c194b28cf319e40cc490581862412530d2c7251a10448204a0d84e23d7450641658ebe05920bec75d02f9121e2438a60967731f464286c51a3d050e0a182de941b28348fb4679835619e24f6c60713d92cde10c93c89667231c3a04a2fa97e1af434a94f286b703ec1ad8a2e965f2d4c59d82cd14c52cb60a790b8862f0c5c93a4b1d990e32d41b48c9894570da464f469394560e041b48ca286bf54eca37835f06ba1a4cb4449a7934e331258dcb690aa62d721e2c43907892bf63b2876d0da52bee24b8a9e95d701fc8ac4ae7806e419a506ca0d2ea1122e4f98a6909162d2256cc7650eda1dc4369437786ee0b8a512c5990bbd09c61388a2523560c348674ad183f604541db93a0959f233c9d04ac5ac8e5dc493f840b25310cbe1978339065631d255ec0ad02e52ac66368cca865f319c1978cb28f0f489426492388dbf1e1cb0487870dbd2abe557830705de43aa557d11905da) (ReplayFast.packedGroup 6 0x4f410181750726038c1e3852b0a4a14b46748a950552133425d89db0866261a154c13d011a06ec10181730de60b5c0dd808d027a080c0ba80e3078e1f042968ce90a4a0eecabc843f042e06141768307145a56ac1a88596840714b467485250a560f1c04680e30ae6161c10181bb072611441e9813d077614ac29297bb14960aa421d95ab087e2a54183904488771bd43768998886714ac71587c12aaa099a1e9c4b7097226842e38cf48407023409e81bb08aa05c2071c397298502361e3852b0a4a04f41dd81bb016a04ac07e810313121d4c482808d1b1e038c25f83d300ca092c13e871107b5038e07185870a4a14ac1e38103027a0eec4c480fd0ea602d4482808d037653cc61b875b145e092c3aa8203094a21244b643d3824606ec31e94e681c7149429583c7020604f41dd898901fa1d4c05a8905011a048c0dd938d298e15fc2e88065049628bc35e85d501c502361cb816902da5ab4046890b07a610cc54f85c52a950f1e09e83bb016a390c38481bb027a0f1c1c9843b072e5a7221dce430a5a10ec2928cea8eab326c9eb443b827a0eec0dd80b5087610dc0b980fd020626243a1c905092d1c2607e810316491b863aa84bc8ca720249c745db836626f2284c7430452089c810450385022d5216bc5fd09de5eba167d2cd25a909fe118853484bf1cec45d402d805a483c13f921504be104c803427f84be401c016920f05ae32da12fc12b059e43da043c60f01d2557428584b90b8e1c243cd8469034100b604391b9005a45b41058029088e480444e8b5b0faa1edc22784390896421c2819213019a1344803812b21ed021e0439215005a45b410f825f240200a444b8403240e186c3ea881b0a12021c90a825f24021044803425f888e097c90780d11a1d097e016916d010e485410f85e704be48042238453241e421c21e89252415097e12f9007010e4854016916d043e00a444b87d50806206c903861b0a11097e0439215005200b48b68d370faa1edc208825f2402482c2298923210d021e043908704fe1b848034503a10e00b4329916c84ff184411985db2791021e53f8b57240e01b430883fd23ca1de40148ed323ea4cacab68c03019219dc281808704fe270c74d90f693874cac03880f7275e045c22e80fb038258da3bcc02d13861de25abc40508124804224920e94ff401c1198a2980c200fc03c49c3808e270c803823300c201e24e1c4532402103c68f45dba7a2176a3f6c12914fd097e208841304bd1fae36686f68dc300b48b68029043a033416b9201112e103c3ea920f0f6e10e4329c92324150b5e1678e7121ed0b3e016916d060647d212fd201086a483a016c2cf050e0b5c987920123ea00dc370934d0bea4c6c45e8231200e4c1c87b91b9001a00a40c280cd005a1eb43da809d2b0201fc8e8920b0ca6270c12f46e1a42a1b84a3a90068dc34c3c68b42cf859e47e48fa82ff2b0643da167c2cf05af39ec843429985ae0a62167c2cf200e47e48fa812b05fe43da284c12b16ad0b461e1822700ae1b8414887ef14521faa167c27d005609948fc91d1019a56043d987ed059e48049bc820923ea0f0c37082d1237208c490a867d1a110b3e13291d100560334ac087b30fda47e48fa8411242a089c1e186e1059e46e414782310a12507a68fc44f241d345e208920096af43dc05f8b57080655a49034d0f88a6421a684c447241d341e29583e90b863e72680c6d3199533ee13e941499ab1e54af24be3836e2f8a0bdc1990b2e51e40bd4c7d8e0a165a529ca532e86442263bc0fd25dd25de35288e28273067409c88fc854b0a949884337866e25da592c90513112c8e01a947d15592c865b8811f26212c7e1e795e4963352c424b412182420eda58bc043046a5ec252cd3352a4a53324eccb2113b22c7c63b83cf1631280e11994b086370c6c0f494b093b3167466a8b2118fa1ea467d8b2314b206dcb55887910222c946808b1713b22c64501886b2c15280e5018a589a032c9467d8b2314b206dc4d54cfb9f1e29641668b1899ab335458f478b99f61e2ca974cfb979e1e145e84cf5850209da679c185113133c68bc8b5b24511826304805b0fdd07b630481ec847b556411e497d8bde25f2676c4c31ca52ab601a81d8897f040c07e81d1004e237c55640e38246040c07e81bb03a212fc00a808b076e038a25fc26104be1d4c25f4afd8502061414083d504ee0744614827519d619240e894e723d6005457e847c99d703149884a1d8bbe28747d44ce78b0e05e2672c00f002e01e266dc19d19492cce3c9857b0cb62cca551caa3172d335e8119257082249da3f7d5a305221fbc3ee4cd5891a2c82614c7350e5630a2309c6132681088e66a8413044533569598409209531a682092c708164a9a266cc690999333e28d946e910f221cbdd88c897ef16a4373495586e60dfc5fb450f8a1e25521acc1ef06b206620f6c29100b607b25fec6f317f9332e2cc83fc99833c6c26a8dfa9973223415d4c6f88961b9a527c6611aad21861ff8c6f10c20c1452782eb196f103c9004861acfe218417c840123e131bebba8a3a962b440491284cb24711c463888240944f13445134b01839e01b4013437186e22c545804873803e31ba210d2290b0a4412071c12303a2038c4c48873084132d63798636995f170ca89426f84de00924adc95b2655)) (q (ReplayFast.packedGroup 6 0x1fb2152c0c9054915c6330857086b71dac1ad46cf8bba1b3a39ec11118ed07fe10285cf039e170c56c81fe82cf011c0598167099a1cf24e7c1b918e9270e1df8b7e8ae315c45b049bd816a2d1a4d3c209165520a6ac58828934b26944d3435b8d2a0d6a367c5cf0d9d26b63078a4c92e317dc4b844358be6036421a86048213007c0dd8108930f291c54f492f999e4d42111c22318d1247e48f92330812404a48fc40708264032486c4c51fa9131e8d6890d21ae131c8d7490d898a134c868488f8c9a08fa42cc27d28e9204e28880c48ff7197c5204775ae12090230dd2e50bbe07e417143d5990a31fc848814f22090d4e324828107aa0d4a011c795004513a627494aa8c2f06ec48645d99fb210347e74519a216103488b43f5836e105219bc52907d1028e33984750c1e186c23c80a316e208e42e18f19047e2dc2051c673108e068c0ca847508f2028c2ec85c30b9a174c30d860f023e454c52083db0ba24cf41e597ad0f320e4417acb9513f631ec5c5410f850e0f2a051c67308ea0fcc23c80a3079e14b462292d50c2e186c1f588a30a5230e4167818b285a1a8442c884f0ff6223ca6488c30ea214645b4891f1919028e339847507e611e419b861b0c2e228c30783eb0eea311462392d518720b3c1fa974d021e50b40518859109e188c3fd881110da5784a8a82f510262b1a3bac239096f0a1ca9343f5988a311c96a8c39059e289219bc673108e030c0d18195033a11d41f983f50c1e186c3ba84790ba6173c2e685c3267e08e4520823f03b6341c013852b0256062c25b892f135a51ec2cb86f1130e1c1c19b49ad98720cac16880f905da1714016808d05c124be2e985cd0b861a6c3518a0516d112de339847507d611e41f98c450b9a170c30d88470346174c5208c39285a21643fd818b033a183c3ba85cf295e0b4c65284b7130e28145fc892e930f31f4a3d492fa45a261c206924a8bb319cc42381950bb20a1c40dc3cb07b51766a58861b29dd046e127811a84ff17d413f42d1937a449401482d121ae24bc40d914b0bb2450420884031fb644c408f82390bae31bc5ad481b937a44944fb881b1fb626f449782d121ae00a489284052262038411b85d7089626b45ad41a1918e0682497c2d121ae087410f89c28bb326f44e7912485a324bc7ed85fb0052442451a8e7b20b2033452185d904fa0a1c873911900fa0b445174a43a82a061473d9059146a24bc0e680291c4a08c452190e70c9225644be860d04ea127488c8ce7229205544ec4a43a1c206147ed9059019a00a41218291053e2a2251ac9bd224a24bc7ed8411229526f622389bd103645047ed8e250f824ebc51a81c30a46290c2049130946b45044de8a35001617cc67497c90a4a10f46364a358be64c24a78852b2f9233a2517c53521c126f64de8a2f1fb6111c8a0843d2272452c49790d70bce24945178fdb125e435c8a58209041e2f4c8704a2fa296111c209914093ef45044e7c40f081a270e7ed881b229526f62299058925f51d4021881b229635bc870892f03ba442413e82870512439c88c952720b20a441e189c3228226f42238c49224a0ba43118403005a312c898896d0496149460d80ee938719f40688ac6937b52c424b8523018a44c420194f1224924be40d914b023e44c4201892f2249268602e8078925f18049ff481b9342206c4de9125125e450408f89c2903726f4892892f2282206cb0889c3880244c240dc9bd224a08cc870889d0fa21f8401494b110364164a7490e7052221dc2229138903708cc22c89bd224a438444e87d5103608244979141124e44e42008e53226236b422089ac937b24bc8a080d9111a1164104823521ae114c21e8c5120b124be4978447224924be4de823521ae08cc870889d0fa21f6401491090412049409689c30bde399c49786030c1e44c402d8fa52b460a3c87389cf07960b3a4e1c52b0a4a0bac0168b5b0976112c4d649bd8c6e02ec6728915023e3e3c292852b0a5a4e641d68497135a26c621b931093434fd486b499d85d600b22ecc265051209f4118828720b2439c8709119019a01f41684143a66a17646a08142933308e40d597808d9f1b3c4ce49439c1e0c3c7c9492388c62762485c19d032a05ca357d32b0d5e5a1a3bcc17913b11a162fb806d0c360ff428883fb2ade073c37884f90bbe1a243468d1b0cee1a12258c4b123b91d562ae8a348e1327fc23e4605ac1a292431745d193ee29d21aec36306ba1c2c35e45c596822c9c52f457f8eba1d943b6817a899b10cc1df83b905125a7225fc3bb077e0ee462092e1187910ce1df83b908660f6a21dc76b0ec61dc41dc8be6886704ac6a643d798c22a7a1c7c943071e30b21aec35d290a0b642ef83c783f22a9a1aac0371ae90aa62fb8b0c840717bcbdd843b0c5d072e09e8a2f06b9038e06294ee811b06ec05a808d01c6072c056860517465a74292852b011a0eec09e80e3016a06ec0e580ad174626c410186ed0de6573c2b983d705520d541a6845d0d322352154c1850541080e09e808d016a06ec07181cb015a26c45d183bb12ae0f1c29585250a5a080c06282a887a738ac12042a9a9de00a40c28531054240941a68e2b0c71080e04680b50376038c0e580ad17461814b4e40e3811a038c10180c905521e64b4e42a9811a038c10180c925f65a72101c1bb011a) (q (ReplayFast.packedGroup 6 0x133c16841ed889607b2122c1ed048a112c8884245848a442c15d840f1f990aee0f6845520a209148858441221e103488b8401221a584458b8363023d091622881ed83da0c540f6845320a20aec88b836d1f9a0334122802908fe33a422c843d221e028c03f87f10f62207cabd90e5061a5d6413e820906a50db62299051088e10f444680d9144a44448878363841211641a9c927218d0aee0f682bb048a0d4c21e8063008a17e41f4845302f24454014801f2aaa570c29582d1070a2e6487c86dd0d62198461343539f9a104c18ac44722210aee8868447080e4442122c1ed0bf2091419b8fcc848b07b421e910f088e444422990510bf2104c2049117221a09149848e2b0016431c9ca821d0493116449342458a4e146c8e989ac83db442c124936303da061418a8353218e0aec88884952d3a091414f8d6f1f990d4e18a90e503da09248858353057644421a9d363222a00a4227843902f2443caf2969d13b208241478b5b0aaa1f9a18ac03103da0614124936322164454014801f0c92579410482bb222210e424a82451f9a51d486387b516b613045b182d10b5e17dc50c86630da615c460041ed8492442c014866121f20aec888844f0872125488782451f9a07b413e90c704361ed45ad895d098219ba0f6d05100fe43e401490e5051a18fc6b790db042207b4864910c8577442c014840f0a3210047e6910d01c22c5c6d682090f6a431a124d115005209248888ce905761114212905102f20344186866118be15d43aa8af8861b5a1454c42bb849244446748459221600a4887845708f253a4872957b106e1fa43eb88770522436c59a8209112e431c11885188493442c88a8029089e10e424b905102f2443c22c807f0492276415d841d0aa2155454b8c2b019a3f34165802916b651d486342bba21e01fc0148837103e1ee43eb88150fe221f47e682d1164217dc10488971e32431a124d10f00fe442c01b8459222a00a433090f90576431c4ac90e5049255ec9ec83cb106e1d6c0c887e90f72151c43b809d057212c215dc07f005217b410d8b23112e2d6c3e88555155d092603f8459005243949f6957b188e2da441b855d0f72515a122c411080a445c886860f0f361484733420b806220120d4c2fd05d20bfc86141a580ea04ba0cfc24f17e9065e294819f051e06942918491090a065a0d2c47f0a52069456e952315ca14b4571877d15c2019c531819f0906188c45884172822217c449852315b65daca6541a58a524ccc241419f8a520f3c0c5419798aa334c062961e82e3287c2d9416f91aa23e20acc01f049e1dbc1b1828d0282076c01381f3177900c60ac8031034a065c0cf891702e22234295816e82e305640b88248833f0efc1dc83db02b200c43b58763077a0efcaa2899882b300c471583bf07725a7401881a507761d8c0cb819f077a1dc448b85291232289415d8c4725aa0b3c0d48ef31dd2188c24795710a3e29ac55d8af102b231120d4c447006105be01885f3049207a40d4823701b210d4be4403182de5674018416f82de00c601882490c3e05c60f483bf077208e41ed416f82e200c430f876b03521d8c0cb83bd0ee20efc1dc8be7187204ac143820b1dae37dc186816f142e3be2105c249077a0efc1dc82cf062a54fc6e4816f1d6d05c6018861f049207a41df83b9047e0f6a0b7c4331bde0bcc748403186a605bc0188ead0416375c1df83bb2afa3dcc78b802902e2484472e9597124a35dc591417186a605bcacf8031887605c4018820b812e133469e4031848a00c46c184be8063091401480310492567471c820b16b6130466086610745091612286611491091612481e9032e0efcace955f103505c621d8e97048a0a343568d8302e1091604b82450d5905be254835304920eec0cb819f077e0ee4014829107c605bc5ed8bdd06da0dbc4ec8ed117d105be1f1816f09520d4c0b8c3bb032e067c1dc828902e2198431843e382de12a41a981a5032e0efc78b83e3103505be254824306a60efc1dc816f012e0a34b4e44a986a6360c25484bf9d6e29d476b44a98876092414883bb077e0ee425f866116d20dbc626443384920a442198df705e63aca219c249077a0efc1dc83c305fe30d418a8df286a722ac21984a906a51ab67488a751d2512a60d28197077e0ee41ed83e3846a04ba1a9c029006206940cb83bf077205bc21d8353112a198453f84a91d0a0f8c0c58b5b09f615dc73084410896311c2f48aeb091e39321f1c16f00620f8c35686e7148e112c44280d1128512a61df83b916d20ef461c889502de025c014803107761d8c0cb84a9149a05344a085ed16b61a8c59184411ef129fe21d86611b9200a401883bd077e0ee444a8c39149a2d6c26083a294eb09241de83bf07720c5461c4433ab0a10ca526c2491c620c5471a48ab9156360c76695851cba0bac77948ab9156397470f8a4d1f62372417b8ecc949b22ac72e830f1c3d29261dd8197033e0ee40b88630948f37bc1878eb08f6b442c88a911309862d6a3d6c90508ed027e3d687b5013d290e2948496946b28d40a98151213d28d6596927291c3415c8a38029179a27622eccbf12cea2fc420985d88d931b2420788e08d931b247e94a2f885629bc2aa8af4944b08d444649f7ab86170cab444438ece110c7b6864a8d3b0eb434e8bb68ca7007c32947ed899a) (ReplayFast.packedGroup 6 0x63476e84391e5218d445f8836831b016c03e82650142163c2c685e9006e112c21c83e5102a206440f88670c6a3b947b7818d0ac60a1c0aa8f06831b00dc2f4843907ca205440e881f0fae18d44588e4880b70aec03e834103a2016c3078e67031a183c733858f0b221634293851d1a22148464a45278b26163c2c68cfd19a214862348546831b0f3c290405b857601f41a08dbb1b8206341e7805b0a4316442938521195633e41668ada80b717bc13285930b2218dc31782090c0618446ce805b10460fc46d1882504fa1f5c44b8d96831b370430f81270eae06040c687490b221634462851f1a3219fc202888b0f7a035457448c58c3e049c3ab8181031a1d242c68d05080a19fc44587bd01aa2b7a1a0c0a10576099403e8dbb1b5e37641148b5b1b2e09f41438da31b6a112c21c8dd31b8e1c5c040974b115507460e881cf0032368c1488d9c80fb0aec050807d10aa112c15d80a100fa36ec79b84d30682380a45fc2650fae22c471f828706023c02458c5eb04362ab21a0c85504ca10e4794807f0c6a20dc3dc87f1061704ac6b4407d84ca133c1a0877f1072374c21c8f6f00fa3aa413e82811cb20c2c789407d8b2601f4abd88370f721fc424fc12b1afd115622587e286830d0424f845508961fe413e830b0fe5127e140844b0ff10d061a08455050e112c3f983051005115622585388683090c26484d506ce0a342fd83670486130413285930b1e112c42b87c306be196422087cb106a1f9c1a08291102e20ac649849e8577028415d84549157163c2c6856088ab163c2c6844f088a115422987f90f96215441c8081099e20cc40f8867102a15849938e530e2e215c3f995850a711dfe26784d51c350aee014844f29d20a0c2c9858f088a11e46058e2d08aa500a050c77f088e3d0c050877f1156362c2238f4308723dec2278ddf0c6a207c40a84111f6610147b0844b1f5a337c67684c10576021c7d048ab8efe111c7a188ab1162398c45f8f7b0896113c7d68ddf0c6a207c40a8cdf19da0aecbe08fa0917f10e43bf40a18142398a458c77f088e3d0c050c0290efe112c22784391f5a377c7bd807f006e18d441b87b90142359c0a88f1d2b0a0b42455cf610efe111c7a185930b22113c21c8ddf1ef618d441784030f463ecc2f7845f2d1a3a32431c8630ac5225605a875304a2225244cc0b500ee01d421a4895918a03ea446c0092729217e42f818b18a62a9424781c12a4e00a45ef92bf07223c8462b8c3f0f8a2ca242fcc5510be0f3c621485f859a2a92402c9a3034d1fa66f88d0a8cf326fc46d4671888e548a17cd17322ee14cc8bc42f7a0de05448d942ab8ce20aac16882f700590aae17c82aa8c9b26fc33c86150c9a232c16c88be84db39a418790e304da413a3dad36b05a224347eb477193b206c40d78a8e847711bc3284031806208ea173c03105cd15fe018857e840700c410141a180620682154c0310551021e01880868c7b00c431e417b806205ea3b5c0311a011d8e0188c288e6300c46794711806225f2387c03114391c2e0188cca8dd300c4509450f8062143a1acc03106b11b760188710871300c41c446db80622cda369c031138919e60188678819700c4065454980621522139c03104e503ae01880ea84d700c413546b18062286224ec031093909d601882748d5b00c4369437980620de2153c031054d1aae018873088db00c4236465780622622328c03112ad1916018870e8c7f00c44c245e7806225d20d3c031034d166e018889880d300c40344009806200222ccc0310b31165e01885968b2b00c42ca44ff806213fa27cc03109f11206018848088bb00c422e43d180620f421e6c03107990e8601883a0863300c418c42f180620bc216ac03105a9091e0188246843300c410c41ef806207ba0d6c0310359017e018805e833300c40cc40fb806203ea2bac91f12f1151e2f7860f006218bc29f845c80d71bcc26d806a890b29e42428baa8a3300c414b859a86d70daca82856b1a06157467e42bb89a20aea283c2eb060643d4876840321dd0eee277944686b70c1416842db86e60912131c0310c7a098a12dc25b0ded0af65a18a8109222f3a12dc0310d561e4408e825b030a066432887071b1e4df410a97170a0d096e35280df8062037a08ec11d1b1e14620b7c3bb12d904767c7854700623e3c12d811504964f4436680b50f221cec13a82bd02de5d7416d82d91722047411983a512662dbc567425b822a092c9e8834d25f257342ba8cdd074e06ec1ad825a8aeb4f443cc81c1290e1efa15ec7eb057a151e1d7808d074d1466af28b912d3913362129310897f089c1088fc8877f003400e83be8867003421944a98bce27b2241c94b04d110ee2d48c62886b00c40dd89528867007460e43e3a3ca09fc81243bf9772239a1ded3b11cd6299a1ddc52b1aad0ee60188219035608fa1b7d42b065d0db6018850b0db507fe3df81fe86c723fc34f89f4842b085410493eb06c608a48d0436386c63fcc10891a086c7089c8d0435d82b2067c0fa864486a700c42f786ef0dd218ac27c88eb04d50c56ba7863883ef3cfc02681f72ace493a0fbd22506ce073417491fc839b4f94a2f804d0bfe073434692f7062a005408e81f713ca1b3432b9376862b1a347ae93e528be01342ff81cd10120d7212bc01f0bbe098c38582568577))))) (q (q (q (ReplayFast.packedGroup 6 0x6040d0800103a63d942a086891aad074e2258004834313cc000418181d2163c2c8858d1a22147c074858f0b1a164c67185911a22000451b80070a4a2bbc692812b1a460b2c3118bc90572033462e8d850cee52c40fa85f103420e8a074c5930b1e16440c080e90a4633620c3c5290d6d03a6000852901d21a2c291939c81d3054c294818101ee159c6a080671eca148c0744181892a0012074c0010d361d3c2c9818703021d242c88ccd168a33840748c9083a3019c45a41a78a5a32bc1fd415388720012074c37b0f910016074800502a614e400088571092205c174880282a7000439c885709ee1a6c3a7818703021d242c8858d06ce264c0b685250a5a34745ac87c919ed00160748857006200042c78591000a054c29c873b2b0a051c3f987c31ca6205442084a10d0213cc6ab4153800a20e401880e910ae001c01b80010b1e16340aa856310d2219c3dc88191cfa394c3fc8f3f0fe5051e273868b1225001641c803109861f0c074885700021a2caae8777080a0012074c153107600042fb81470f8603a415484db1d15054e0a387c30062001c2c7858d0bca054c41c84d102a21c34ad44153806200042fb873909be3a2c20184110eee20fc37880630a1614ec3854147800e00c42659787108a20c4432858f0b1a18d43e584412f4620e2050c58f0b1a3dbc70593911ed500c6018843d014103a63798000814300c400380a1088e1f2a050c0012aa6028422388568143111c00080290142552410840a18002130427a805b107101f606680728063215400380311ad210e4794802903a100c603e8f37000e04ac701803302a2215421c8f29005200c2043c72d0e4a1c2c288819880fb112c42a403b8e7213ac2cb8470806318d49919540800f000401d8d91000e554c6dd40078076364400085f7000e021c39c87250e761cb46e9801f0986373c770868b2aba14346e08031043201f2043c007000200ec6c884f30fc60e8c6ec844b1ba6130c6e7868b2aba100c6e0407d88063762003c007007636440008ee10a16370409584051a89001e00085f70076364427985930b1e16446e7807d102a1e8440f88410942378c25185bf0b7a1a046d480070836074ca708f7707e2371c21186bb0de21c1c2cc8dc080fb000401d8d911ca6365cac28f3f1b6a36bc0e682e91b5100ee3f180010b26163c04384c100fa36ec01d84391b8e136c6e79787108a1e944188819083616dc1f240878002021c5fe8dd8810f021c6e0807d080636ea043c0871a8a1f8c20884471b75021e3f184551ba600042c8858d2a9236ec26880bf102a2104bc38dcf0a1655e424a8cf680fb111c3f1407b8b261644b46405b80fe164c2c7976501010006272800110aa028402d834100fa0aec6dd807b1c06112c79b8635106620bc3d287a3016a021c79984c51de9021e42a80871e46054c42a80871e4603a40a381a682a717bc0a941a790aa021c79185df0c86082c0a9c12b1e7a102c6b441478b26164430183f100b20c2a074c30b0b8e17542e7840b1e7a1cc46df408781d21374aae850b02a6173c2ea85c70bba0fdc25c8469028e069c2d7852e800301f402d80a10bd200040c684c10992133c13088390efe3e6417d8f552aba142c0a985cf0d1e0fdc24a808704b614ba17dc405093d098603d82610896215a130c07d0002112c01481d1000b04ac41f400180fa01ec02d82bb01421f8c6c88001099e112c6e940018fc616340008dd30b5213b40148c148003164c2c785910b1a000440a88190f42207c4208867083a106c77a8561000a16ec6e7871507e2054c6e040018bd2164c2c78e5307ca365c0009585083a36d4419871710ce22aa03ec07b09ca0d0402d82bb0142371c3e58f291c1601f42258f6e80fb01f47a38405025635ca03ec07d099e21f440a88411dea3dac38a815393fa557203dc4e50682016c15d80a10b1e1634290807b02a63ca426a852682a7028415d805b0682139403d87d70bc6148428e84d30fae178c03d851d0a8e1482040c58f0b1a5e8a03dc5210b26163c2c68dbb1b8e135422593271ba6205440c881f10ce020420e841b0ac6368c03d863b02a609846da834d05f636a23ebc52110461f5c6dd8dc71bb217bc22593271ba6205440c881f10ce02044558da30e2a09da3ebc8230b1e16343eb8f290a4f112c9938f6f0a4e2062411c4d509a7134c2258f368faf151c2f4818c8a8f163c2c6844b0c6a5ef479b452782a25ee2290c7e30f9621542f4851d89aa0632272c3410576028422385f90fc61f2c2728451107113962c7858d0c6a20cc3d2886709ca215c26997a289cb552c27284c11dea1f0a1a0c05b0576028421c87e3068210f442a43418a3a20ec1a0858f0b1a21f4267807d103a206438b87d710ce14e42b1815110ae56146ff87f28a3b191c487871500fa0d06220883880fb163c2c6887d099e5e2a02dc2bb0142016c22382650fc610f43e5807d042320fc0e8c07f0c6a4c8c3f8407d8bf2163c2c683e908a2130431a883910661e944338ef50ac61f0c0a884e510ad016e15d80a100fa016c3f18855100617a401b818d0f960d0441d85ef03a20824108853510550d0602d807d05761f8c42a80a10bd206343e58037100608a40e8c5e904ca163c2c683e516b6110440c87f31072219c14385610e2e14e20c6c635105a56a202dc05b0142) (ReplayFast.packedGroup 6 0x391a032c0b100c9091e47289e48477033460242118a3e03120e9d28d24fe102481741a1883e1ec4aa0418183020c420c6d41d0a5d06063aa8af50aa22be20b3c30306b501960918129074202d43f6816700ca233a0bdcb272ef505d60ba8b0906e62e7a0bac37f06d105569f683da82a717644b283092c09021623483f680330a3c00c88ca80d701ac042414f8e4a1cb436d406b8cc201ac39c873b029e517c73d8178829f053c05a806b0e721cb4392873b0bee05e40a9876d020a05ea0a9c06b0e4a1cb433081850331053e0a7806b0bee1cec392872d0e72198405a81530d4a04741a98181133203f408189bc82a701ac39d87390376053c2fb872d0cc202d40a98115291a06041d0810501fa040c0b389050dd1054e035873b0e72053ca328661016a05540a981f302ea06069d593a912de22620bac0ad076d055603585f70e4a1cb41e6899882a75b1ca1b81a3076e25ba0a7c06b0bee1cb433080b529d238b432494e50d1a264438781f5047100060009534828f0004a4a412780021f3a08cc0010f9903c6095824080d7198403540c1929e0462035c06b26c25a7205fc06719d101ae330806b0376161c05a813d28ca0e6c12c80bf02ea545c467406b810a01ac0c2899503ea0302074c1bb02e6573c0ce8899275d030607481bb0b0e021405a8995054207cc0ce81a301820edc567817500ee1cd45a68595071624e2035c1bb0b0e021405a86491c5a01aca7b89cb02e6091c39587352b0609041dc84e10e2103a60dd8587010a02d408a948d2c2a527436886d50c7a02fc32e8b4e817f1c1c6c340a18bf6004a049c30d091e1244615408b820610d2042d3610cc25792035c08b169d00c63838548800f00a44ec400580521fc2001c5f10632177a000c005000600042f8872e8007000c0038776800b01ac003883b000a104442a400580620012035c00500d6113c401406b80d602146a7800500020c0c17582fd1a92356c3358d62810b01ac00387f302560c0c42b40838476028a03dc429180501ae73d80048007001c001405b81060214328400380b6000442a80030be2100c41d40038002000c3e184db00b621542018e2f1075016e00180010bfa0014bd7844909c61f0a001c005000600c602583bb0001000e001800710a9000e00184c30996101402d8005025600c202dc005107e11346bf403190ae113470d4003800620543d088412f0e016a001c58f0b2200c425184a1000616e41f2405b880601ec000805b1df655cc0958dea80b7101402d4031880a00c402dc007107d00c620188430f4601ec0008007105655cc41d4007889e00160a981d301d2001c01880010b1e16340028f6f1c16054426880a10ac6219c40c80bf1eea1bcc154806a800b074c00380010c6a20cc433800500b6020637982a917c1016e0188007031a17940748fa701023882002c00500b616c40e980e90062000426080f11c36130c70b81271c4210446a484030126381a093cbfd000103c626081d30062000426884cb1f3203c45fe8fa681e3001402d85b103a600c400084111afe100c7aa80938a1655e4235836c80b7001422580f10b1a163c049814716ba001c018805b15de02646118d2301d20f840aa84310cc20a042b58ea91ede0ae43f340f18126163c2c6803100b613040a38b5d0b26338c00280070002119c2328437024e05440c08f550d1612f420280f10ca235fa093c05b0126163c2c68031000a10dc07483e1028e2d740aa84310b26338c213846515de348c1658bc9098228dc0008e071c36100c1b58e2112ee1aaa02dc005087200c4049858f0b1a051c5ae8007000a2bbc04c8d2305962d6c61180e9024e3794225828702aa016a093c58f0b1a051c0498b5d000e053c0a88cfd000a00043a787490342112c0938f1311061cec43f871f1a4d049e2c7858d0126049c3ab87490cfe348a0d0c031000e00042f2818d09d63dba049c0050896024a0c0c031000e05442658f988127051c000818104ca0684a028425016a17dc3588887085a15040ce8b4f0d16235c23e820b042212ac28a8c3b04d61e6404983ab00b508462c8858d15d2346415282b918b1082e2fb872d0caa16642ef41a18302051c00385930b1a2d2404c8ad28303051c00280010b2216340c08497084a17dc0d089d9183e1ac40aa854100b61a2c255873b08e2198c365879909f106860028497030210943308001034212b47c794d68343355c33786890a81016e074800500620f840038f0703da10c402d8f1282ab03a4003814f02aa386a0c0c58d0b1600140c08425092d06060a3800500021a6c3a787490b1a500c2fb8661092e1ffc0c0820b1a5e0684650420ba80602d400085910b1a082c16682c9188e2ba4540931101920fcc468868b1279082e000869b0e9e1d242c68c8b198a068638d889f0ffa0d2412181a0830316345348b65059a2cfa0a3c0e9000a00042c681470bee10e4225817915fa060409f8173037a06869f68c46830303a4002844b0b1e16346918aef059a32f450d80291845051e0a3858f0b1a164c67180e9000a10dc36b41478b1e16342c98ce3027e325400094130ae6150c255866e81d303a400085c1041503a6000820b0d1606849ce818101d2054c01883e10b26163438285f7028e1cb433086550ae2007c51e85df0d5a0e2410c88d7025609bc606420b82a6)) (q (ReplayFast.packedGroup 6 0x251460a41d5948a0cd40ea421d8be65d24a0b862e8427129422e41dfa91608da07ac00f01ea1cf440483a883ab2a145648331156d068606d81a0839300cc0a881a0828f26c4b124085843a021487d81471f961044883827f03aa413c01481471f9643ec0e49101087243fc03f87f10f661eac0668037042502160429107043a43ec20881de843b07242239100810b07248808447028e02147e541d58392113c88041c9839243ec49581df039243ec21e90ff005201fc3f887b30f5607548628413220e033c015807104fe084e86c82131b890756209910700e2072487d81d5043a10f487f892708b2116c87e91e5046e28ca042c0852189077e0a38fca8393051c2078fca837b1cb40cc41478492051c01481c9041206f40ef41c9828e43ec2f7811f21fa1004880863708be24542968b18828f07240a34249a20e092487e84070806588c8804249823e08240a390fb220e10340efc1df2201078605a85c30b9a0f1a0efc44b089e10e487f81df218a00a40f041dfa1f617ec021824904be441c11a827f0176077c450891484bf00a402185fb089e413c21c90ff00fe112c2f283552aa20f52124c0290bf6112c882844f21f6130426185652206559c87c817907aa2764330827d1d160d7c6c7863083c3413c88290fb0bda225c5ad8b230fa215941ea8555103e17dc39d956119ea438a0ded0fb081a100488390fd0c1e2c5c6d695b3218a30cc5ad4147888e114c21e9101209e43fc0a38a2501b209248624147828e3f2c88391010cfa1144229843d209e034487f9105016a011420390fd13ee018c881838518cd051e883841322010486143825e810b00a487d821d16b6103c202910121fa183cad9860f098230cc2b2850b0b5202141964119abca3e3c014812102322dd40de8b1f170229c42498f5f2bca229c5c396cd0576276208cc1bd005204845388b1f17023d7c08c874d17c504660a381e1076606f4014812114e22c7c5c08a7310da1ff424981b71ebe1e145b881190cf6199c36f89df16f20bbc1a293ec828f07840de8029024229c458f8b8114e621b43fe84931ebe2dc40c2874b0d822df4a008147026627640358b8713aa147c5bd41e1867e0484014837106ea07820a3c121005206f47af86c316e61d2c35f8a71163e2e04539886f10fe1e140a3806b170e1a7c1ba871a828f0cfc43681b706e2051a090c029037a0b2c7af8b71125257940c281c105f62a741b189d906d22a2ca6e811502420edc4b44369838200a463d8a8d07260f2a1b1c029037a0b2c17d8a9d1ebe0cec58f96f5152d0bee3d495e483c301ac5c341bd80522e0caf28f8f005206f461781e106760e4c4ec839518620f3cb7a8c2a83c3549caf241bd80522fec1b189d900d630c4af28f8f185e31ec5f9869f067625840c28b71153253740de81212f2e07849f090368243048417d41bdabca06f41e58f8f02d24dd402e8637206d0d8e0148bfb163e57940e0802918564cf466a874718610d6e29280c4842712fc7e5821321b109be99e93d9032a09ba1a4c34902ce29421a4cfe12baa3f1a1a0c4e919d1074e0e9840f14f50cb6aad850b002e09cc37a852e862b17fc1bc4313ad0e07e43574311ae1a00340ef430d89765a1c99a430b8cb6195440242fb841201760e0933d0f2a3e3ca9383cf05f60174a9e93e1129a4e9c10a830b16e20e4417a430ba96202f467284970629017617d8f8f2a4e0f3c1a4805d07220c441a6835a80bb070499e875f0692017417d8f8f2a4e0c34188830b0682147c18993ed296209e431b856f291614da188d2d106590c360e0831105f7070499e87950eba3e3c1e7942b2eb60d2418682bd05f50d260e0933d0eba549c5b883910692228ca1594230b9e33941724349aa4e2dc41c881c1267a1e547c786d306820bd617a85d08617549c790839106150c4e1e780bd03824cf43ca8f8f05f60d24677831305a200b41768497247d0d261e780bd05f6070499e875f00ba3e3ca93851f06920e4436986370ade01e406280430a6d0d26968849704cd0c4e0e0933d0f2a3e3ca938cef05a20c4c1c883930052584cb05431383820c46369952685f7070499e875d079e0c4c17d8310861b070499e875d2856228c3ca8f8f079e0d24189830d0a3e0bec23f80e319d10c4ea9383cf07220c4c1add2d127da125c014853104cd0d26a1184b50b860d8c47f833b07790c2ea9381c1267a1e547c786b70ef60f3c18586d306830d247c7834086934fd49ff899704290c2e6778b0505a226d407c8bc514220c2a1a0c63717350c460e08f8f079e0c449ab432d855600a4196431183824cf43ca8f8f0d6e0f3c1888f2125a2099c24b811f14022dc2188c1c1267a1e547c786b70ef60f3ca93830d062233bc58582d1136a03e45e2830b86162e82188c6370da608546b78b9a861b070499e875d285622dc0e0933d1f1e1d741e7811f2d910c2e3e28333177d0beea1588b71146147ca458bd319ca35bc17295bb0b9e099c27d9423059326c424b42bb8576070499e87952a4e0d9c7c783cf1e420e4c0148b81170e2e145ba81b70d3e1bf44818b7b0a3e2df436087130dbd0aee0e0933d0f2a3e3c1e79527150a2a0454382bb14ee1f1452b8f2114a90aee1c8839314e256f452b4087810e5d6a152c67712965e74447426f84f20a72130c16721a60c1c8d94259836a) (q (ReplayFast.packedGroup 6 0x121cad9408f82b205240268041009e011c0e2808f26564efca4581078c6e302481b83df2d32141417583390c5229e40669004811f0714083810302b2052419b804d0082013c0238011001618dc1ed83ad181240dc35081fd1eee3d7445b817506ae17542e3869519ae28fcafa846b08ca252c09489bf0752023c39b8f6483fb0b64127828d12964dc41ab41c58292092c9e88159066e00441ed81fd17da4f440268041009e3ddc2928f5d018a02ec1ab4159866e196419b8047009a002c006800f00220524020823704825abc3088e6704860a3408188e302b23e3c505415983e20044007800b0c3605640e2424383e20a0432495ad094a186c1b08159833616d20a4c1490a5a05620a4c14902b30bd4020804d2dcd052617a8041009a090400582370c22081c19b80470022090c252945102b2041c0a442438082013417a8241001608dc3088207048633a49f68519071e26ba121c00f05be0bd4020804d0482002c11b8611040e0824027804704ba090c9f6894b092e0ecc9c0963b078e03341dd43c785d6400a1d9c49707fe0ecc80182eb201d0ece1d983bb933642921d9c8850bda489417591fc84bb010402682f50482002c11b8611040e013c12e93ed1296125c7fd425d85ea01040268241001608dc30882070a320e3c6c7825c871f010402682410c5a0cdc11b838f020627aa17ac00b009e010419b83b3009a0eec7c797ad0c6e041ca9386b707220a0417a894b06ad0eee35990368767013c026804100160eec10283b30b86173c30c8615037a3a3a1ddc3db009e0104a5883bb12960a7cbae83df204a390c5ce43bb87b652c40268041009e0cdc29e8103049e0a040ba89af077603140709605077b148c24b43bb996a00920a4c337009a010414096af0482052497943b3a9724bf41ab429b87b6090411b8611040d097619b804d0082011c005828d04ba093c64392df07b64b9411b425d809a26ba0a4c52d001601040268241046e184410393ed066e011c146862d0766013c008800d092e052412e84570c9e117212ec00f088205b42c4852507521bd45484149853609740b685890752052432b425d809e011c0068a9f14b2097408183a88767198419b438f84a6270a19bc107066e01040268119048208dc30883b3030a2a54ad9838f023201040268241076608dcb4e81f10c2200a4027800b15aa148cb1b83fd120d0cde020804d0232090411b8611077656cc19b43bb82320104026824107662a5411b83bb0d422b521ddc185071f172422e43378082013408c823704820eccb4e81f1066e0ecc08c969d030a01040278011001a0eec1c793ed1296125c0e943bb87660e5454a861f00522b543618103277627621d9c119009a01047c796e6857700a454d403d857628ea01ac3b3007a00d485243b395ce46421d5c791123a0662048c905004e024442343a3818e11bc1d0c0a307f90e6e37586f104d5024604880fa866f00a419b8a8a872b00a42c541838ab6168c9e3933b10e2060c5f587f72a050e3e10994d108b90cde5f582cd17e5095e095895c834303dc2a581510ef101e60d08337087a114c22385f9217a011412b8a2500f1095e23c8659003e028c146851f2ac6579c12b87ac80f30114223843d03421e7c03c84792aaa0e3c47c815c834342f419b84c1088e114c21e845104ca13c426c8921048a499c84d926108c6499401981a0866f114422984470bf242f4278839507160cdc6744395aaaa11442fc848b071f42f421e844708ea147c0519562871705e42318006871325ac23b868b0d1a336a1c3c245115e0c0c1769162870b1a34b8f437b84821bcc2f892f286f3183cb2243718bea2ad219ec3c508f506f639281bc84e70454afd426f8e7e1954330801f0e661ca41378219030a1c42137c6610e7e007c39986550cb61ca42bd85810e72281429781850d590896014809283db1ccc39481ed044a17bc1e6422588961ccc3948451042e0b0c2cc95630a2212720f6c1ed044a19840c242258e5211720f6c73f003e1ce448e86f683ab15e4a62418f86020bfc168414782323394137811f2962051c4d0829f008a010412782810a0625fc0c7852b0a5a0eb424b8ce9044a05d44c686f31375063e08c829f050225fc281824f296218dc10a818f0a4614a41d68175131a07b42d7843b04e6289a0c7c637092e05d44c6414782323394a58876d0ebe5d7410a931f028e01142fc8cb9088e10645de819f181219842948ce905022cf44f887bb0c4649a20a3c1190ebe4c7c3b688a32eba19d4672826f11ca52c405a814711f21494353852d025636241d6849719d25d3c64c8b14828f1d7c98f975d042a1db44518665296201c4604814703aa598c24882cd0c460cf45d5888b100e21d45d7852314e62ec20a3d75d023e085c08c811f2962051c24b885b0c5214a40338661075a063c5db869d0abe0e1a137c04304fa33945de41478c6e48ac08c875f237e085414792331f4a1f643e8889d22f609bc33b812b028e0214923849709a214a41d6436d8082042a1b4c52d19d10d161a28e6686c710842c28c9e86bf133424b43559a160ce46584141828218c20e9c1d32ee50d46ae793a0868b4bc431b433f8f121e0c69943358eb616ca198d13d24760c1c962432d83320d441e842fb8816102489f42bb860a267212fc42b145e157c2a94249871e) (ReplayFast.packedGroup 6 0x92032c02b013e066c037812b020608fc02f8065020a118409c826500d6023403380f104fa409424b844b08721164084973b004a0f7c0ad8693163a0dd41748559106a48220cdd58501e105de01580f082935a6417e83de827301ac5b440a785e208fa04fc02b00de01ac0468103023a0e9c04f945f01e1027ea3989ae80ab048c29280c500a9022e15a885e80e72b8c19c8abe80bf522c08b805e80df04ac082806b0d6e00ac08180670376090411f8e2b024614bc02f83df204a2b1403786570902256c012832f07861a8c558406f81fa040c03380b50e85017e07e8103016a01b48f289050115015605a889b076d00ae02a80b1013e02d403981bb01fa00ac02f8103120a22343a9806f00aa01ac082956517fa3c8409c4073813e01cc01581bb016a03f40818905111a1d4c0d1806f00aa01ac08295650c7a3c840538bfd02732da40c580ad8d46074a053c2350519027e015865680e70154035802b020a040c07e806706ce0e7432b80b50ea624146748b690316311c35187810ab2581a037c02b016a03f40818067092e241432b4055820a01ac02a816d117a243c4fe8a4b0fb6363c0a44055917a01ac015810301fa06ec05a8055015a029c07d805f0ea601bc3ed890e80df047436e405580d600ac07e81bb02ee17bc4fe977d0c8a09dc08e8f8f070500ae035806f016a040c46f8055033a066c44c813f02c2057c0b181050412019c0a6802b00e600a4124407380ce06740cd889902be0584082813f029a0824081956502c602d446f8055005624dc069849701fa549c09d88fd027a17bc73388e908721bcc2928723125a0b7c4d789ff0e1209fc18b402ba13a407c015802918e2027c039406f8256040c09c80b511be04fc09e816102be058c0ce81052aca019ca938693163a01bc2a689a50ab228aa037d527163a2ff4091812b12f609fc2fa806f0c5e1494ac780c516d228c4654431797122da40c58c470ab20c5a191c0b5078a0f5a032ce7b0256019411b431f86fe0df44ec41a1812e0682121c00b1565069608981a48273066c09c418f831e294a076c0ed04850bee3c6833e83ab06fc0ea41938346064a17ac5c70d9d04e609d813885df196c3b1420f841e12a216cc01f1001095e0e78ad08327064c287420589e242f200cc0190231055646d831f065901761778307218500b6168802d05da0aaa00cc12b00ba055400c852d092e10e408f931107b500660aa844702560064102844b0872159408f83db075a4c4452142058cbe04ac00c93ff0cc218dc5db8c0902ce1a7c19c86292369055605a8155040a17e485e8bd30cb214ac5538b9c840b4fac0aa812b0032047c1ed81471262059c38c4155a7d60814095808519ca0064a9581550a52148c0cb82d90ac9055600c825719d20a040aa42d98ace12e461942058256006421e85f90ade01143cf94f119d2099a00cc019040a0b6429482bf8a5a1ada01dc03b057d0b6639c872d2839006608c81bd040a00642fb8cb505b21bc417a82871cd6085415e89670c710bd616c86f1037a549c3ce42d980324c7c0a383da840b04ac10285af0de21cb402e879c840b32d42fb82050a561bac296849704ba4c7c16c83190d750b6633b83da84bb198412d4205840a006498f94b107b5081624b85290d6e06f633081188033046412e85f700c20814ab9801902df165c37581bd02dd06060c084910961097633085f700c2535c102c1cf0b9e097410242bf93fa5eec4fc403b8e7227f4358803a84bb175434689cc815f109425784ad11ae2b3423983e70a7e115c05797ba8487145c15f893a83fb07f45e883cf2c0507f612e81fd04862f6458882d9174e2f547678a8485b32e4ca2896028487090c12ed65d1709090eaff97ad1769080610094b083fb046460489fb073a2f540358bd928a22e9c37e8375150a2cf45ec8bc319de4dfa00cc0192ec107a617d912883070e9c03583a482eb0e44a934159a656300a094c30305fa091207fc12913fa560c07f8a4b02935a7408c800d25be321c0738753194503fe07f81292b065eec4fe969d023200343a98ca311da2882094c1192d3a05240f881288293061400688e701ce320a094c6552b065a740948119030a003400f80ff11ce07d40f986a9119a1dbc4d741298caa196c014806b0ee22764b4e8119030a003407b801f0216313c54a80e519064e6c0f481f512aa166c2ef963715aa179c0c18b330729041e29285ca811f123c6614087a77e1b447ae40478852344a020ca77173e0b345d240118f2e18ca006c04d0082056404783cf020e40dc15e8011001a013419b81590292002c0238a3f2ca2522cafb93ed265614940438281069d011e0068041020e013c8124011808200340268107011e0cdcbd68149009e0c8c4f4975b058625941828a60801b0524047817506465a1c0268107066e05640238011001a04a4a2883911412206ca4281930ff504a600581291eba173c1fe4175811e0cdc0ac81752ca2252c0e2c2812a4d05d6083808f079e0cdc0ac8149001604a4a2883912ec2206c0ca83c482530134020804f001e0d5cadd893e820f023c0ac9672811f041c020808f02b20cdc026804f07b604a481282c312ca252c182824f1eee2982094c159066e02ec7ae85ef049e14d445041078082011c047815902920134027932b07b60314083902510c2)))) (q (q (ReplayFast.packedGroup 6 0x2c3c09f81310ae60152098c1771782029c5878067179e01ac5eb8559150606dc1b3814d02320f6caee8130829b0d9c0bb8bc1014e2c3c0338bcf0ab22a0c0db839302632e9437e86a32975029e0bb8bc1150606bc09881fd02c22e940538bcf0ab6168c43793450761029e09881fd079e2ecc19c813103fa0f3c5d9814d02c25c3c0bd8bc70d8205dc5e08a83035e029a0b0c17b178e04c40fe86c102ee2f0454181af0d4205841e78bb306fe0ce47234161826207f40bb8bc10d4203e40bd8bc7150606bc5e7878b0ab6168cb47887110de2ecc426887f09ae229c24c849b17ae2f2c0c7871c826305840bb8bc102f62f1c2968bcf150604c45eb8781071a15a4351817f1796214424c818f9a821d3420b8425107a2eea098c16102ee2f042968bcf0ab62a0c0d783ef17664714014837f10de2e0c9a283db26ce04c4598416182ee2f042968bcf0ab62e9407c81611f1e2eca0bdc523150606bc0bb8bc1179e156c0bd8bd70a4a07f42d1968f10de2ecc9a2879503825b7c64e8ba482f705ec5e7417f93c2212c4f1417b82ee2f04351838d0ab62a0c0d78c7882ef05ec0de8bd70a522f3c0bb852b03fa070434f861d174a0f2c1c8810482f705dc0de8bd7176614a45e7855d0a565a3c0fe417782322c3c29581fd037a2f5c2948bcf1e422ecc194851f178d05b6160800082d701ac587416980d62f5a039c073065e0b3455f8169016e02e442f816b194d05a655f819700e205a4653959502d7587c29185a082d332cc31182cb175a56545d48cab27ee209c9f941638d8e1a620b0d3cf268e47120afc00b002a07ec46c410f821e1712059c0b3015302a442c9024815302a48128163016635bc4a440b3a04a04ac02d821706061c62054cf8f204a04ac02d821701520c0c183816905da1c64ad5898d145a17fc48d40a9a04a02cc6b783cf044a085405482bc81671c64812812b0606016a01fd025003202a401f405b82c210fa01fc15f204a016c01f80b30052019c049415f842e4094095816b02bd0586507816082d751d4812416985fe085a0b1d025015200620b0c43f2236101c891410f82f63cb2058d2e318820ad455d40a9816207740548661204a01d403b812b025a02d4143810f131a07ac0b0835d0c6102c60548661204a085c09587190cbe02c4146850702ce5d6c0a0c52b070902c638c821705020bf44c640a98cc202c48128077015235bc0ee8285131a549c0b0819f0c6102a605a902500ee01d40548027016208e40b182830cbe0a2c4c681610c6205040fa887282c70a2ca934161931a549c3ac415f8e320c0c21f415b801a05260048c4e8273036c299841f10c50456aaa837a82171d9c3ad831482131e648af410580520002081d48d04a2091a07dc0fb035a1b8207ec60f1ccd021e3068e6680d3039c2788009021501762fb89710cc500060008c2b079e5a7408c806903e2061415181a30642000461583cf180e2a640da948f0eca1afca46949d010e30bc19c88ef1862019c18f8cdd04b21a6c02e408780025c72034cbf3000230ac1e78c070656000461583cf180e01a44ec81b117e614a4291852d182e30bc59d81d718621e4c04380a78d42391a043d69d02320d9c448870717ce0174343817f0db20ee40fa807703ce08e2034c00100ce30aa000c0a713b201ac618878100d2167408c8a990126147c0db9515184221b43fe8087180e0d2ca93931f185e0d9c1c9875d13561b045fd8bf3000224fcb0a82d317ca0a4cb6c4087810e0ce41958c2f023a2fca053c59d01fa301c0538c2f023a024c4a88bf2814f029c60340fd9f1e4c7c6178795186227842ae886f10fe275a034c0691f1e01a46038087023a0cac5f94069982e30bc03480fd020a301ca93931f15320d9c3ca81b716da30c207ecc17185e01a454c81b70b4621c4449811901fa301c4358bf3263e1e543a88c3081fb30bc053c339010f16741e0808700d2305c08189d90aa2309408280a701fa34544489628820b0f04b4e410380d2305c0358c310a9e3094b4e859d0a3e03f60538c21018a0d7ca03922f07da303a053c47f280e14c2034c55b0ab201a44ec40878b3a024c9fc831f070201a60358c3080bb07b43a0403d947600f4b1c402d855600b4182805c80cb063c4a3405f8bf609aa02ac009121100aea7d93b70b45002602a8f21005603f408180090ea60f6a004c103020a1064053805f00aa02c400480fd00ce06ec0438065112a094414b813f06450196053805501620194146802b0376058403481fe810f015405380b10012019401581050376021c14681610f7e28e2043c281010d029e0158103014e03f45de83da814f002402a80fd020a040c03381bb014e2254128815f027e52c420c8afa814f029c1408054814f06ec02a8009010f0a0c3248934801301940048055005603f408181bb02c60b540438649112a098c08981150535021e02a810502da03f40b5828d00cb00acad04009811a04f402a802b020a040c0dd80b500d61adcad0841905aa18dc81b8cef00ca095446780091589019602a83970a01015608c802b805603f408180551e4201943a9952702da05a40b084ff28e60902032c05500ca549a037c087064d019603280fd00aa3c841c9802b01e251742e388f680cb01540dd8f2102c204ac015817728ba170c053405580de0154032409f8292) (q (ReplayFast.packedGroup 6 0x447494691fd0be21e9c97b407d816649e4813820902c24894946807d060a464203ed225002609fc144827d050e470c85291e3249e03341e1860880b3016403e80b3244a4d2488e8307196a4a3203ec05929de0a3c93c8013005208240ed81dd016608c411a91c30866409c02b8fa50fbe1f743d787e500fa09ec5de829d11420a7c080819d088501f6852934f00f901660599225232203b402c80d71452051a06bc05924f2004c813840b25165d7414185ef0a6a0a7a02cc0d700b2036e31b80b280b346449128035214a49e4059821b051e00a402c40d7a322489410d8035214a0a3c93c80290166036c02cc0d703b21f443ea87d90f5e3e948e18233204e016411d40dba9de3e3c8c89225043649e4292805513060b3447a40d78bd6036a009c0f70026046406b8133045e05b4b4e81f503e6041a0b6cf8f002703dc94580290002004c3118ad48027046406b8133045e03dc2fd9527263e561409087350f820ab44fe97bb00260aea099c13301ee03c408c41398a4a522a099d225232203ee181911c81ef035c30881cf0406061432a871081db0c1406dc1612519035e06d80810232036c06b922523220c1494640db91ba046206bc029046a17d406b9477214a1924331806b04de276494481512b06447206bd0270bea470c0c291e3053e0a449b9802901ae429203cc0db1b021804985930f01125eac03c8d6f00a21984074c631033e1d6206dc4b7261d03662e985cf01da03ea058c0b1187a274c0588c8c813700240744033826608140198189026600cc187820502da06d4019820505a217e4ae1809b0606491204dc20505a2114404d83032491026e10282d10bf20fa426080f6806705b410285f92b860fa426081b508a2114c04d91b305a246bc17b803301b6107c459409b888e10f42fc83e901b2081404d90cf21aa055c20390ca8137111c21e85f907d20364228809b2362469c20381572339026e019807f0bf20fa426095c308a210f42238151060e45d48bb82f90272036c253841f108a1ec4418809b091210720dac453036a4174826830720dd06d622981b502ce42520dac30f0313059c04240d981b214ac10e416d8bf20fa4102843d088e05b405a818901b214ac0bb4189831206d418791272266101c89b41b582ce48da0c4d1a32332101c8d2416d8bf20fa421e844702af018c4af851f074104ceae38348804f009c31e8bbc826306740ca83350a8904761b18084820b06d40d88a6a81ef00a406ac0db039102e60b38a22816f13543644099916a0692045c105016e022c5a980b91a1a0264a2880f7192e1f141e78d048133026402a8ae10562217a05cd7ad016f0eb404cc105013232c405b97ad1a1902de04c8cb101ee022c5a983cf2a4e34141c887c5192d026604c885f056a2b8204cc09903122e441958c728133047468580d5101e21d405c811d1a16035440688930f1202dc67c808b16a653ec3f4837f0af6026208ec08b16a60dfc570852d1a0a123cb1440b78a4a342c06a880f10ea1e2405b85231a0903563c4808b2d722d4a045cae101ee01ac686811d196206d43c1806701aa34142a585a510f22044a9b808b023a32c4292818881172b8408e8cb1036a01ac686878300ce341407b80d50a96169443c881101165bdc02a408b80ce341467c8ae1023a32c40da806b1a1a1e0c07b80d50a9616944388853026231cca51942d19a60fac04582c901c504c608e80670a5e2e440c5411d823a019c682411d80d634343c08ae1036e03dc0988d0b01aa3c84046854b023a15cc64b85a518e633fc43687fd118104c60358d0d0f022b84a8a886f10fe01ac68680d51e42152c0008573026233fa06ac0d519623c8408240d580ce34141e08009037601ac06a813319fe5efc36b40d580ce0352099cd0d07822b840db951d0a9e21b443788790ffa21fc4088029182e531c58e8c972a6e529c70e40f7832e03560eb8d04817334140ef80b7aa2a2b8204ccae100ce2d4c05b80990cc2305a05bcae102da1e4c0e185b308fe2b840ef82b510be14b4685852319f21b04163805500ce2d4c0da83c1018a06241e4880d101e1fdc3e387bd017202dc1cc80d5192e01c409994c902ae31cc07b8968817311fc22380b883130ce468540b99a162b84406880f0fee224c3de80b701aa01c4012861f06aa1b9205bcae1031202e405b8cd318e60cbc18d41df8f1e1e24682852d1a15075e2478ae0816f02dc05c885f160e334a080d2811d32470a063c30f258d030e063890b018604020dec1f5296100e601c9734833701142fb83e92aa602d43cf80a30712147c1fe418f82f2248a0c6c0630e1505fe381870111c625b2001c0030dde56da0bdc58302e62704b5d41779b7e03f44b5416b82d62ffc802416b880a1044902416182c21bcc5f041698bc2077a0b0c2a90cc21cec00f8352829b4cd445b9687138d04fe004836c814f5a1c451875d0d9a063202ac0a7161e05a409f836700aa2f2c0538b0f00ce2f3c0bb8bc115061bec481816103f904fe0bb8bc1014e2c3c0338bcf00aa2f2c541813f176605345eb86fb02d607f41c0890282d705345eb8161814e2c3c0468ba500ce2f3c0bb8bc1057a27520a6c0a702d504fe09f945317ad04fe0bb8bc1014e2c3c0338bcf00aa2f2c2a68a83036e363c0fe85a310de21fc790800102631bec4784055814e) (ReplayFast.packedGroup 6 0x419c06d80d984122d6c09584c100d20f8482984cb215e020405980632ad2142c03b812d01b20e8cabc40dba13600ec132813b006a01a4080906707b60e4406d8b5b0982339409f95bb0c71036e080906701b642cc06e820c81b7040410f9066807700a4000803500d20f8405a81852d82281c01d4035806a036c0809067211e04cc08f813b80d20f84040951a81b70404833806907c202cc04090b5060a423a01ac28f01b642ac10480690202419c2f683e1006a00a40a140db86b60a3c034810120ce17b41f08035005204ec85580db0412050e0ec87d10fb23e9483990ab00d20f84202943f0165036e03483e101b504ee09d811f00d20f8431b951a827700a4034810120ce17b41f08035041207643e888411026031427e85130a16423cb0b813b2a3604ac1819052827742bc03483e1010236fc85a89630d06555c82986bd210904060a1813b0201050e0a38143027608bc46e41478256414c0a1908f03ba051c18390b505fe0bb484d891b2109051e0a1806902760f84059812b20a604b4117932d211e1494ab195790b9e028c23782ed06ee42120a1c13b00d20f84a8d936d016504ee09d8081216904ee847813b060e414a09dd08f010242d41809585213504ce18290b4820301a41f0951a80d3014c829806920ce0c0c8474069a14a414c3b090b5060e423a027c04f00d103ee3c984952839037e0f88a40814f1ce407d84190ec200e4007868d01be029c17140fb8caa007c0594095803a261a00fc73b003e1c943968161043223ac0a7407980f20252067c6b52d621044a1840c3a062014c0f48fd2817f1c940d540af84ce00f41a780e702a9025603880fa808b0664288818c80670a1ca3a400b801619c43308224801700cc294800a8067002c21e80b508fe17e4674803300f2011428f948b0a5605dc11f82150579011623f8ce9016a19b423b403399d210f423f804500e2066c0194045801617e4228809519d202d423f80af0a56033a005c095087a11fc2fc84511c56118498483e90072002c05f8ce9008a196406187670ce65c2c2a080cf0a4a1f0463640cf868a1dd408040c388fe33a43e08846808b02fc7158045012502fe2fc930900161184715803907d2114404a8453087a11fc50a81970a5a070c29189730f8212ec63683f902860ddc2638dbf02ce033a04ac4530bf20254228846107d20d4204ac4510012025422980bf02f20a1c0994095817e114c21e80b508fe17e427481bf03aa4c2c2d9817302f219641f3875f027619041438b4d0072592404a899f07b502fe229843d016a11fc2fc96c308a202fc0618ce9068206fc985817a8187030c42340bf88a217e4b618453087a11fc230890b108e02fa067c7b51202033c12f413388fe10f46748479016a17e4061884708ee5b0c1f38039001205e450d8cf5072e055c1ed8b6f046e267cac44045887a02d423f85f904ca5b0c4fe845108a6011409983e719d22b3418e8846826710f42fc826508a2011422996c308fe33a4423890b009e052401c404584ca080c2fc843d04ca5eecb61847f008a33a428f8cba808b099422885f92efa5b0c21e847f008a0daca52842e808b106422880450296090415e40cf819e424c205908c820f2ce452f4039ab8e00b408383870e76114409985f9028e0fa448986b7088e1a2431c8241206e0af4a5581711696064401c4147ab8e13bc01641339ce204ca09ec387020f06a4042830905e64582080c2bd0302052a025c44702021144083800b001e013c028804b008a04bcae7813d005a1f049d781470de20c640b741478a561494228852d0eda1d7c3b388f90e1636242a2814706d209741b58c8e828f10f423b413d820e013c02881010267020401641078a561062080c101009e00242958c4e820314ac85e8451016a04bc9d78abd08a2149429584bb0f824ebc4b4810701d6040471584470a5a04cc09e81470be61bd4b7e88da828f0cc40a582bc827b25a409781130a4a14ac9d781011c56111c11e826706d253bc36e413381d614ac29680b506d64f5433081850755041e2a295250d2a0b9a080c52b0d1a5524139812e81f7555401940f7849e0e5c09e944d03962d4200dc287003502de05b81d281db4a8426492a681cb0d9c58e91c707b103862e786112b71035e1d4863104890336311862703f90166479864c80af514c07f4053ab8e000a017c02f044e08a481f402fa01e08ac91e401b8c1a182c13a97ba802700344a7400380b2000c070801a8007015c00980cd27da09440648059005e014c580800301ca195a001c02f00ae004c06693ed00b2006c11891910c1e02d433b825300064a34187911c80a7016400d8057002600bc118807d001a014a066c05923ca00be02c801b00ae01f4017823680fb280cb084057a44a015c1ed802f232203b400d4057a44a00bc8c88013060a0c0c17e82eb251a44749278ef123f900be0098287005d006e02c8013003648944a5828104fa493c17e9190805f00bc912401b8026489400d8287005f493c18082ff251a07dc88e401ba44a006c8c88241025603ea00dd28b00b2004c014811f2ca20f6c81391c3042a0f0402b860700aa5eb479083cf00fa4644017820f0572188c52e801b03f901f602b81e3062242948f180cd0fdd0166059807d00b2245203ed22500fa016405980dd046a4644181830505d6))) (q (ReplayFast.packedGroup 6 0x1a7c55083cf0c3a2aaa015c01113f61df434f833b05960ac44d381af18820ccc04581af05620b2c00889fb0efa0f6c28f83cf18b609342ae802a806f046401d83db00aa0e7401b403b82320f6c1cf8391172a00440fe869f17160f6c1e7861d171d00460088910806f2c0c15c8a5680275e0c1ba838100820b2c55c4011802219dca5880c90a4a522c02b40119f1e0044009852d0a4a00ec062849706d206ec09680b3018640c401782d708a201a402a8c8f02a200da008c01311f20044a5882a3032a00ee29685250096031400fc497016500467c7801311f2046400f86cd02be00443f580c1017202b44ae83a9049e509c9f68195007502b67c78013003e23e4366815f0232030400893790a5614949e88111291602b205cc01f0172009c12b40b98232004c7c788f90d9a057c0608011005a14940dd852b0096031408880ad859202ca00fc0ad00120464009896d11f202b400680b9003e3e3c9828163017633ec1408c88806b142401a40bb936e0a843c889b30752170c9aa89ae81730d1c1278113169a04840738364815b004c47c896d023202b4127942727da26dc0ca879700771f040258497007502b697e801311f225b408c801f00ca00b49bc827901664fb44db8797092d007e16f82e1002e3d4a009cf8f015a045ca5881190866092c05c8bb70f22007c292852b0a5a125c674879b00264fd49bc93490bea5de40f289db2cf9004e133803d116a004a00fc0b9176e045c08c88e5003d02e60408715015a045ca58811901760da405c819503860a741518497049e5de41d48a0c8173045ca58852b0176012c29283ad0d4605649fa8ce5027e4e6405c872682b314943cd804b1c86074a056c117296201ac5db80810012149429580670376012c1b484970f360eb40ab80ac822f1844bac41138a5622d2088c8ad0759034ea068a80806f295c1668b08806b09f41ed824f00aa001433e8e2d019a188401a835b013d00d60148037087a111c93080d30fa600d2052c071161229e40db848f001206ec9d089690226045c0888b97175e169ca5188711756214c55183eb00aa29e42ce82b900522e345bb94ef05920294ae7415781024fd4133414f804e099a047c08f158d030600688d3003a030205ac0b5133d037e05a80de829702d40bf405d816a01720a3c0b50755051605a8212828702d418540a5816a029202cc0b500b104ee05a8678826702d41054129816a0d4a090c0b51011047e05a857e823b02d43b5410b816a2812081c0b505dd040605a832481eb02d416240eb816a2792074c0b51191037605a89cc81b702d447940d7816a2c6a06ac0b51315034605a893c814702d44744091816a238a044c0b50d4d021605a853e810702d43fa4063816a231a022c0b50bbd010e2fe891b024200e2019c085023a422c6788151165d009e013844b008604ac9fa93eb00ea009c0448063010600cc6b780b3265a024428f85250a161e7460880450216034461982cf1ade009c04493f5016602442928c11014503460c580a390b20a7a048d3eb004e02249fa80b300c600cc03a8125025a04ac02180b507f20ff460985c30b9e028c04881c708de06b407580f500c9020e29185a90b5602cc1fc870b07fa051404140638cc251d202dc10f031602c407c82da804f51d40928043025a35bc9f580b500ea018c01388e503ba040ca58805b0256034430b803327ea01e442c8287053a0a7c450894b033a1d7c3b3866901661d044c5849701d214a44f7843b065e0c1c5af4063a7d6016c02180b5025601d40688617006635bc08780f9031614a42958c47050e0f5418382ff059e176c45181e116d21b4432e405b80f2016c014803327ea04ac0218d6f00c65a7400094b1092e14a42968a9515aa188c0f389e680c7010c05a812b27d601d40688617006635bc0ee8063033e198406b4063a7d607740958043016a01d40688617006635bc087804310b20a1c12280e906e6194c058405b8256021402180b527d601d4068861700664fd46b7805b0bf62164996894b12920a1c167824500c603a2068c28928e900ce0199526813b0aec34f89f280c74db411a80630ada097204bc3bd07f10136026814880ff05ac8ff91fb08163ffa02bd61f067900de223800b23090016002824501ba495401b844b0872113c939909f146a05e42688057092e549c9318029021e0354a5893110bae49ba02bc03708960014122844f146a05e406e925524e613449b18529165d001604e80970256408401b823f00ae39ec84f8037088e495421c926300fe00143dc881d080a21f492e927729163cfc0e68158813b03c404bc12b2b42088401b844f231600dc22392550bda408484f8029155a1f543db843924c601fc0024057889649ca01bc0372316015c094921e80af04ac934800b2c0900de934800b0202015c931926924aa00a404b803701a201fc22b809d04de1ec44ac881f23be55ec22d80db24b9015e93485fb0c8e1114220909f24e6034402b827d23be58140598019025608bc4a58179179a5d548e040578052068433180570489040673d909e81bb111c005926881b7207c3f0802910ee55ec148845923ca470206cd0f30992135489d403b823e02ca01ac035211e04040999066806b00d406d83670076549c1ed403b8076099409d80690202036483340db8076099409d80690202) (q (ReplayFast.packedGroup 6 0x8401796af004600aa017c0050052024c000801f002602b42eb91e507d600840388079025600bc22588bb0dce13ec60a8a9307ea3062017c02b0bee053a015c6632d863b2a011c01f002602b4a458511000a008412096af12b2017ca2e8c031bba319200fc023000a113c225801f01360462011c01f000a0464059845308a2026a00fc029003e113c229803e803f001408c80ad000a27640498023000200844fe97bb0056012c00f8769092e0f84228819500a64cfc1d7818e80570014010818513e62204b4e81b30aba363c3cc933f06ce065463c83c50d3602cc98780ae80470014049800113b200840118119015a07c415d89f32d9a2202011c00501260084bdd8119030a02b4011849701660f8421e85f908a2014c0c78043005632040ce80e916ce323c0138c6a8057001408c969d040e07040d24023809602ac19e4021805600847338611000a1914a2980fd04de01ac01480ff0046252404984970716055c0248344805709bc32a865b0042004c0358005015a00a40c2800113b2024c0158241005e008ca45806d27ba0474081879501fe2b543118e7b146a2382017c49723ca02cc81880c3191e114c0a880688057001400980ad0caa196c010806b0056008c24b8079016500ae0308071005200040c283eb27ba04743ca8ad5072a1dc420a4023800a0614025833d00465a72010c0130f220084056865b0caa050c05f810a8043004c0028129029606140a340138232001600984b7000a17dc01080132f5a3cecbad80dd129a02040159781006d00ae002802100265eb435b80f30102084400f400580265eb479080350056125c21c86590cbe00bc01d8241206e00dc00280dd040100ee017802b0cbe111c21c844b092e00d400997ad1e42008400c812b015a00ec020802d116e562437384fb03f2022c42f80d105720dac571976b04c24922020c175002500ee0e293ec805f00ac32f8439092e00d400980211cce021c9798605025606540d183cb07220384016402b807600ac0098391004200d4140803d04ce011c0958053297e147c1a290310482048c157806e8057004c01d8391050200d4010800b19d2197c9f6802b02ba1dd4095802d263e01d403b81250eba03d400e802f01c2399a017c0b3005e02b201dd527002500d625b8012805f02d4ab6401380260084017847f0896113c330803525aa311c5b496cd0136043a01ac021005e19843ce84970026012c9f694890cee2c1c07e827d05021654078813c805f004c010865f0cc21e740178035015a07d4051803b054a19dc0598ce900f203cc1118575060e030a01dc035004211b40f7803b00f204ac0138888807700d4010877504fa252c15080b326161f0201ac0211cce474c30881bd053e33a413e80a90ee900be01086610f3a197c00992d502ba311c5b4846d0d3e263c01780fd006a074c054848d011d00d6738800b04ce0b4491f828705fe49aa017c02f016601e4111402f815a02e4ab64013802600846048037003218dc32c865f0cc21e745db869f006a33a4017805501a6033439086e3014a40fa01ac85d27da19dca0380dd01b60d62009c0370032008431b84970cc24fb45db8281006a093c009402180223e3c01d8161008209f401381db04fe14ac2f7866105320082020c04100760584330852b0042012c6748497008d015e05b8002801300340048053260a03b42028a7c808f00f40ad82668043311c5b4818b0ab21a8c023802118f21bf43ac808d0161011e4e781b70372023455c8ac7091a2752020c03b0dda1bd427c80910cc205842f783790082015c023805b0a1612cc17a807d0cee037c08d894a80fb311c5b48613021e35043a380b080b71d9c0b480c52e8e5564143827d095a50eca9d88b500b5011e01d804100ae19941bc83eb0cc2011c13e827f129604346238b69187221ec1da8525188a1b14a16884f10a621b409395150df62aa456182b715e1011e023803a80af363c14380478a4a05a2020cf8f0272010401d862b0bde11740428145008e252c03e89d0808f19846238b69016221ec3e2810f0dfe011c2cf813710de21fc1ba89a8808f311c5b487c5021e152c04d4041807618ac2f7845d010a05143308ce9008252c46238b6901621234247808f15e2153c09b40418dda1bd427c809103de011c0a2816104fe01ec14089ae807700ec23f800b008202ca01dc659015a198401d876711f2185434d86850146022434680bb003e3e3c6238b690316275439080b12f1a043a01dc65f0cb202b401d8d8f267e035c14381950d0a0f1402b403b8a56198405d803b0082007c0598c4716d2112c22783c50ab2033c09580271216273c05e869b0df2165a05ec2610ac9010609c80ac807702ec056818b03ea0efc05180410b2e00ec00fc04b003d02ee85e83d28077175c8f2894b02c6522413e8281007502e60568313291502b611c8027047d02a6095815680af08e408a86850165012e33b80c900ad0106344896c807725744d7800d0486253a002c119006e00ec1278011162618dc1408055019a001201dc03727da02f401d8055002218dc4a58497019a02cc8d483e100a644fcbad80c680774de401b93ed002218dc4a58497015100de1ed9527005700dc08c83db073a0e7c1c88b95005600ec52d82b314d500ee00889fb0d3e0f6c01d82b315760f3c30e8af68077) (ReplayFast.packedGroup 6 0x1400080030af603ea002c01f0002000c24a8005030e002c0028009000e000c006800f059e14a403385230386078402380990eb2399c1fe82871c562632007c52301c500360028007247e00345b4869f25a9003600480070006032433b94b1291211e4a7782a101c610f42eb82810a361e1c58e921a8017000c00083db296238040058002801300242fb839b1175002600280030012002e24a80008013080c0038009001617ec78c930f14c1002e133803d009e04ac53040098012099c01e804f025600b41828964801317ecac18f19261e0b0c18385d8800f007c00480010a5a001c0059737020a0bec00185290a46065c00793330019003e6908d330d820ce46f88e46801b0414351880b16d634a407c87448017001c0018cc7158e2d0466481af0efa4ccc65f86fb026a27740cb40078006124447d80071592297c56593330f0a2b0c2ab81350ee6148c0cb849b1581001e24888fb000614a429181972666002c12f800680172bfc5378aed0c460b72003c6a30c4a229445488930f8e001c53288c314d9001e0d883dd10162bca001c0030016001c674800d15ae019c2948523032e070c35b80110d4211fc007833b0672041c24280f901320b4409583f903a5004600183cf19d1003e9168401081e103491a90152c22492a006c369000500260338000800f0004b9980038012001c007800d000600042948046801f17dc0a0891a801b001c004800d0bee1cec00a400d8002001c007800d0a5a1912006c00f0bde111c21c85af0b52001c0048281079e196400688b900222fdc045834303165234116852d079900360018009025600341a296270291003e004800f001a019c2948c4e801f16bc007865f0cb203541e78007050209942238439089e16c42d48003001222e40088bf70116062c1d6894b041208e412081f100e620a407b80328023001c0049335116e1a5c1869689032626e402c400f879e16bc004800f0d2a1a445f3400f887216bc00380092c86003c39580670cb61954b528cdd008a24bc2cc865b0caa042c0338447089e16a40018357003204ac1048bf7277a022c5978073104209b4019400f9392001e0018009000e003c009800126c603fc4ae400f8002003c00180090b521e4c008895d02ca00c43a04011800e00243468529010217dc08f825b0d71003e00780110bf217bc00389fd2f76002400d82e3002e0fec059401b802217e42f78a3f01650046008800300364c2c138401b800e27f4004977d04ee03bc51f82030165003e0088007001209bc32d817d00361c04031870705c20b94007801d11b207e408c401b80221d043c980008023001c004868d0d62004c099802109de0614009865500d61cb400886b10bee017409d8a590129004e35885f72d86165cbad40078006002400380130cbe19844ae8015942a589cbad40138026001c0ab80790032000c14a80b28027001c0018009069e0204346815309de293a008c68d09d63652003c02b02b60022001c009000e0004001801304fa0a1c008814d0cc210e400085b10896111c9b180271cf617ec00a8a1517ee022c1a181db010604ba00ad62717dd004613f91e5088e0004143802707be0044009c5290099004601282ff1301000e0038001004e17ec0048011000600d41f140038cc20004143936304fa39ec2fd814d006a009c00184570b5a15dc0268a1501b2062c07284828023001c0008287004e09f42fd8009088210f41f1814d002200dc0ed80ad0102004c00a93952cfa09a418081d28027191c7ac80eb14b1004614f829d086604c432540078bf60024a3995831e32003c0038001079e00a40c289732c6e1e5c46d4007803e51cc0078009000200442d7800703060d340c281551291001e73d80010b52560c0bc83d5000d0046000801f0bf63c64ac18e7b270200a4547801124360e2c2be831e8023007c2fd8f19261e00240c1834d07c62522004c001079e000429680010022002400d85b1088e009c29180670a52004ca0a95830132025c1ef898105da01fa009c0270bf60a1c13e86610cb203740098b9d03b632b404c82d90c61004e01383df1296004a00dc4390b6214a413f80271cf617ec29686371cce36fc00d8067004609f40ed88a10106032c09740238102560c0324009800214b40158001002200bc0408039079e009c1b880872cfa0dbc0048022807317ec9858d8100c900be00885fb000200bc01ac05129e100be0178011004e17ec9aa83e3047d00be00080110386009c3e093af054e02ca016c02d01fa04acb3e402d82560b0a011c15700ad004600080230b5e004496f802f0cc21cac294802d02564b7c01c81d10c7e14b43228356805f00040118011005a4b7c21c85af0b62113c01c802b02560744017865f0cb24cf4140800d02020a6c4a583570a5a0d12017c02d03a204ac01c82032f760fec1ab402b8a520002008c001002214a409e873b057d00460408001007213cc09581d1034e027c040873b12ce09040084023a5ba00f431c873b0a5a259a010c0a71495004eb4e803704fa004a00fc3cf000100162968001804200141018005004227f4bdd801f0002046405691e529161a14084969d0192008c050824080475eec7ce401380f602b2000c01f0026001401097bb2c6211ac06488bb0052000415d80930c4602749634013803e004c05691e5000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38283 : (runProg 6 (evenMask 217) (s38283,get4 s38283 0) p38283).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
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
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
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
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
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
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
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
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h72 h76 h88 h90 h92 h100 h102 h108 h118 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38283 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3593,Z6809,(R u1 Z4 1)⟩,⟨Z965,(R Z4638 u120 120),Z7596,Z965⟩,⟨(R u36 Z1819 36),Z5367,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2577 113),Z6130,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3826,Z6945,(R u1 Z213 1)⟩,⟨(R u118 Z1111 118),(R Z4780 u72 72),Z7741,(R u118 Z1111 118)⟩,⟨(R u36 Z2035 36),Z5646,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2912,Z6268,Z2912,Z2912⟩⟩,⟨⟨Z492,Z4142,(R Z7111 u92 92),Z492⟩,⟨(R u26 Z1301 26),Z5057,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2209,Z5845,Z2209,Z2209⟩,⟨(R u127 Z3151 127),Z6495,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4350,Z7239,(R u15 Z730 15)⟩,⟨(R u26 Z1513 26),Z5204,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u102 Z2391 102),Z6016,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u63 Z3267 63),Z6631,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3644,Z6836,(R u65 Z30 65)⟩,⟨Z984,Z4670,(R Z7642 u92 92),Z984⟩,⟨(R Z1896 u38 38),(R Z5405 u120 120),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u36 Z2659 36),Z6159,(R u36 Z2659 36),(R u36 Z2659 36)⟩⟩,⟨⟨(R Z272 u38 38),Z3874,Z6991,(R Z272 u38 38)⟩,⟨(R Z1179 u88 88),(R Z4801 u72 72),Z7776,(R Z1179 u88 88)⟩,⟨Z2104,(R Z5702 u120 120),Z2104,Z2104⟩,⟨(R u26 Z2981 26),Z6320,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4180 u120 120),Z7133,(R u76 Z593 76)⟩,⟨(R Z1388 u92 92),(R Z5085 u120 120),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u108 Z2274 108),(R Z5861 u120 120),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z3202 u54 54),Z6534,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u79 Z750 79),Z4442,Z7264,(R u79 Z750 79)⟩,⟨Z1542,Z5251,Z1542,Z1542⟩,⟨(R Z2476 u44 44),Z6042,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3318,Z6671,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3697,Z6868,(R u65 Z63 65)⟩,⟨(R (R Z1022 u88 88) u92 92),Z4708,(R Z7674 u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨(R u118 (R u102 Z1958 102) 118),(R Z5451 u120 120),(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,⟨(R Z2724 u54 54),Z6196,(R Z2724 u54 54),(R Z2724 u54 54)⟩⟩,⟨⟨(R u79 Z340 79),(R Z3986 u72 72),Z7038,(R u79 Z340 79)⟩,⟨(R u24 Z1196 24),(R Z4853 u72 72),Z7822,(R u24 Z1196 24)⟩,⟨Z2136,Z5746,Z2136,Z2136⟩,⟨(R u63 Z3024 63),Z6414,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4240,Z7157,(R u79 Z656 79)⟩,⟨Z1452,(R Z5145 u120 120),Z1452,Z1452⟩,⟨Z2342,Z5939,Z2342,Z2342⟩,⟨Z3226,Z6566,Z3226,Z3226⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4488,Z7350,(R u79 (R u76 Z790 76) 79)⟩,⟨Z1606,(R Z5295 u120 120),Z1606,Z1606⟩,⟨(R u49 Z2524 49),Z6067,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3420,Z6722,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3739,Z6907,(R u65 Z117 65)⟩,⟨Z1074,(R Z4760 u72 72),Z7705,Z1074⟩,⟨Z2001,(R Z5503 u120 120),Z2001,Z2001⟩,⟨(R u118 (R u102 Z2799 102) 118),Z6230,(R u118 (R u102 Z2799 102) 118),(R u118 (R u102 Z2799 102) 118)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4030 u72 72),Z7067,(R u1 Z426 1)⟩,⟨(R Z1283 u90 90),(R (R Z4886 u72 72) u120 120),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2169,Z5827,Z2169,Z2169⟩,⟨(R Z3094 u44 44),(R Z6458 u92 92),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z703,(R Z4302 u120 120),(R Z7215 u92 92),Z703⟩,⟨Z1496,Z5185,Z1496,Z1496⟩,⟨(R Z2369 u38 38),(R Z5984 u92 92),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3251 127),Z6599,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z912 u90 90),Z4536,Z7444,(R Z912 u90 90)⟩,⟨Z1712,Z5322,Z1712,Z1712⟩,⟨Z2541,Z6100,Z2541,Z2541⟩,⟨Z3517,(R Z6752 u92 92),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3614,(R Z6818 u92 92),(R u1 Z18 1)⟩,⟨Z970,Z4648,Z7608,Z970⟩,⟨(R u36 Z1825 36),Z5371,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u49 Z2610 49),Z6136,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3830,(R Z6971 u92 92),(R u65 Z227 65)⟩,⟨(R u118 Z1121 118),(R Z4784 u72 72),Z7750,(R u118 Z1121 118)⟩,⟨Z2039,Z5658,Z2039,Z2039⟩,⟨(R u113 Z2943 113),Z6284,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z503,Z4158,(R Z7117 u92 92),Z503⟩,⟨(R u26 Z1305 26),Z5062,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R Z2214 u44 44),Z5849,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3162 127),Z6504,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4358 u120 120),Z7244,(R u15 Z735 15)⟩,⟨(R u26 Z1517 26),Z5209,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨Z2397,Z6026,Z2397,Z2397⟩,⟨(R u63 Z3271 63),Z6640,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨Z35,Z3656,Z6842,Z35⟩,⟨(R u24 Z988 24),Z4678,(R Z7648 u92 92),(R u24 Z988 24)⟩,⟨(R u102 Z1901 102),Z5411,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u36 Z2667 36),Z6168,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u102 Z283 102),Z3878,Z6998,(R u102 Z283 102)⟩,⟨(R u24 Z1184 24),(R Z4808 u72 72),Z7783,(R u24 Z1184 24)⟩,⟨Z2109,(R Z5729 u120 120),Z2109,Z2109⟩,⟨Z2997,Z6335,Z2997,Z2997⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),Z4190,Z7138,(R u108 (R u76 Z604 76) 108)⟩,⟨Z1393,Z5095,Z1393,Z1393⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z5866 u120 120),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R u118 Z3211 118),Z6539,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u79 Z754 79),Z4452,Z7275,(R u79 Z754 79)⟩,⟨(R Z1549 u90 90),Z5257,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u108 Z2491 108),Z6051,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3327,Z6692,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3706,Z6880,(R u65 Z67 65)⟩,⟨Z1044,Z4718,(R Z7684 u92 92),Z1044⟩,⟨(R u102 Z1963 102),(R Z5461 u120 120),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6203,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u79 Z346 79),(R Z3998 u72 72),Z7043,(R u79 Z346 79)⟩,⟨(R u24 Z1200 24),(R Z4857 u72 72),Z7837,(R u24 Z1200 24)⟩,⟨Z2144,(R Z5751 u120 120),Z2144,Z2144⟩,⟨(R u127 Z3049 127),Z6428,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4250,Z7169,(R u79 Z660 79)⟩,⟨Z1471,Z5168,Z1471,Z1471⟩,⟨Z2347,Z5959,Z2347,Z2347⟩,⟨(R u63 Z3235 63),Z6572,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4496,Z7380,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1629,Z5303,Z1629,Z1629⟩,⟨(R u113 Z2528 113),Z6074,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3458,Z6732,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3749,Z6911,(R u65 Z128 65)⟩,⟨(R u24 Z1078 24),(R Z4764 u72 72),Z7715,(R u24 Z1078 24)⟩,⟨Z2009,(R Z5605 u120 120),Z2009,Z2009⟩,⟨(R u63 Z2815 63),Z6242,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4038 u72 72) u120 120),(R Z7095 u92 92),(R u65 Z441 65)⟩,⟨(R u26 Z1289 26),(R Z4890 u72 72),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u108 Z2173 108),(R Z5832 u120 120),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3099,(R Z6466 u92 92),Z3099,Z3099⟩⟩,⟨⟨Z714,Z4310,Z7220,Z714⟩,⟨(R u26 Z1501 26),Z5189,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2377,Z5991,Z2377,Z2377⟩,⟨(R u127 Z3255 127),Z6604,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z917,(R Z4544 u120 120),Z7458,Z917⟩,⟨(R Z1762 u100 100),Z5326,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2549 49),Z6106,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3525,Z6757,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,(R Z6823 u92 92),(R u65 Z22 65)⟩,⟨(R u24 Z975 24),Z4654,Z7622,(R u24 Z975 24)⟩,⟨(R u36 Z1834 36),Z5397,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2624 113),Z6143,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3859,(R Z6978 u92 92),(R u65 Z238 65)⟩,⟨(R u24 Z1130 24),(R Z4791 u72 72),Z7756,(R u24 Z1130 24)⟩,⟨(R u36 Z2049 36),Z5681,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u113 Z2953 113),Z6298,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4166,Z7121,(R u79 (R u76 Z539 76) 79)⟩,⟨(R u26 Z1311 26),Z5071,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u108 Z2223 108),Z5853,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3166 127),Z6512,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4366,Z7250,(R u79 Z742 79)⟩,⟨Z1528,(R Z5219 u120 120),Z1528,Z1528⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6031,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3291 127),Z6649,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3665,Z6849,(R u1 Z39 1)⟩,⟨Z1000,Z4688,(R Z7654 u92 92),Z1000⟩,⟨Z1911,(R Z5416 u120 120),Z1911,Z1911⟩,⟨(R Z2695 u120 120),Z6182,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u102 Z293 102),Z3882,Z7018,(R u102 Z293 102)⟩,⟨(R u24 Z1188 24),(R Z4812 u72 72),Z7793,(R u24 Z1188 24)⟩,⟨Z2121,(R Z5735 u120 120),Z2121,Z2121⟩,⟨Z3008,Z6346,Z3008,Z3008⟩⟩,⟨⟨Z618,Z4208,Z7144,Z618⟩,⟨Z1399,Z5133,Z1399,Z1399⟩,⟨Z2295,Z5871,Z2295,Z2295⟩,⟨Z3216,Z6544,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z761 15),Z4464,Z7287,(R u15 Z761 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5264,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u108 Z2498 108),(R Z6056 u92 92),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3372,Z6706,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3718,Z6890,(R u65 Z71 65)⟩,⟨Z1052,(R Z4726 u120 120),Z7691,Z1052⟩,⟨(R u118 (R u102 Z1967 102) 118),Z5489,(R u118 (R u102 Z1967 102) 118),(R u118 (R u102 Z1967 102) 118)⟩,⟨(R u113 Z2744 113),Z6208,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4006 u72 72),Z7047,(R u24 Z369 24)⟩,⟨(R u24 Z1208 24),(R Z4878 u72 72),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2154,Z5819,Z2154,Z2154⟩,⟨(R u127 Z3057 127),Z6440,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z689,Z4264,Z7181,Z689⟩,⟨Z1480,Z5174,Z1480,Z1480⟩,⟨Z2352,Z5964,Z2352,Z2352⟩,⟨(R u63 Z3240 63),Z6580,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4508,Z7422,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5308,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2532 113),Z6080,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3488,Z6739,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z141,Z3760,Z6921,Z141⟩,⟨(R u24 Z1087 24),(R Z4768 u72 72),Z7722,(R u24 Z1087 24)⟩,⟨Z2019,Z5634,Z2019,Z2019⟩,⟨(R u127 Z2847 127),Z6250,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4048 u72 72),Z7100,(R u65 Z450 65)⟩,⟨(R u26 Z1293 26),(R (R Z4895 u72 72) u120 120),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u108 Z2177 108),(R Z5836 u120 120),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u108 Z3109 108),(R Z6480 u92 92),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z718,Z4322,(R Z7229 u92 92),Z718⟩,⟨(R u26 Z1505 26),Z5193,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u102 Z2382 102),Z5998,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3259 127),Z6616,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z948,Z4622,(R Z7569 u92 92),Z948⟩,⟨Z1791,Z5348,Z1791,Z1791⟩,⟨(R u113 Z2569 113),Z6112,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3566,(R Z6767 u92 92),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3637,Z6830,(R u65 Z26 65)⟩,⟨Z979,Z4660,(R Z7634 u92 92),Z979⟩,⟨Z1885,Z5401,Z1885,Z1885⟩,⟨(R u113 Z2635 113),Z6148,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z261,Z3864,Z6983,Z261⟩,⟨Z1171,(R (R Z4796 u72 72) u120 120),Z7767,Z1171⟩,⟨Z2083,Z5692,Z2083,Z2083⟩,⟨Z2961,Z6310,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z550 79),Z4172,Z7127,(R u79 Z550 79)⟩,⟨Z1364,Z5077,Z1364,Z1364⟩,⟨Z2241,(R Z5857 u120 120),Z2241,Z2241⟩,⟨(R Z3198 u54 54),Z6524,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u79 Z746 79),Z4426,Z7257,(R u79 Z746 79)⟩,⟨Z1535,Z5243,Z1535,Z1535⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6036,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3297 127),Z6659,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3680,Z6855,(R u1 Z43 1)⟩,⟨(R (R Z1018 u88 88) u92 92),Z4696,(R Z7667 u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R u118 (R u102 Z1953 102) 118),(R Z5440 u120 120),(R u118 (R u102 Z1953 102) 118),(R u118 (R u102 Z1953 102) 118)⟩,⟨(R (R Z2699 u100 100) u120 120),Z6190,(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩⟩,⟨⟨(R u15 Z309 15),(R Z3978 u72 72),Z7031,(R u15 Z309 15)⟩,⟨(R u24 Z1192 24),(R Z4838 u72 72),Z7814,(R u24 Z1192 24)⟩,⟨Z2131,Z5739,Z2131,Z2131⟩,⟨(R Z3015 u90 90),Z6407,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z645 79),Z4228,Z7151,(R u79 Z645 79)⟩,⟨(R u26 Z1407 26),Z5140,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2319,Z5903,Z2319,Z2319⟩,⟨(R u118 Z3220 118),Z6556,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u15 Z768 15),Z4472,Z7331,(R u15 Z768 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5288,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2511 49),Z6062,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3380,Z6716,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3724,Z6900,(R u1 Z92 1)⟩,⟨Z1063,(R Z4752 u72 72),Z7698,Z1063⟩,⟨Z1977,Z5495,Z1977,Z1977⟩,⟨(R u118 (R u102 Z2789 102) 118),Z6219,(R u118 (R u102 Z2789 102) 118),(R u118 (R u102 Z2789 102) 118)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4022 u72 72),(R Z7056 u92 92),(R u1 Z414 1)⟩,⟨Z1274,(R Z4882 u72 72),Z1274,Z1274⟩,⟨(R u108 Z2164 108),Z5823,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3068,(R Z6452 u92 92),Z3068,Z3068⟩⟩,⟨⟨Z694,Z4288,Z7194,Z694⟩,⟨Z1491,Z5179,Z1491,Z1491⟩,⟨Z2360,Z5972,Z2360,Z2360⟩,⟨(R u63 Z3247 63),Z6590,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z887,Z4524,Z7434,Z887⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5312,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2536 113),Z6091,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3498,Z6745,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3764,Z6936,(R (R Z190 u72 72) u100 100)⟩,⟨Z1107,(R Z4773 u72 72),Z7734,Z1107⟩,⟨Z2027,Z5638,Z2027,Z2027⟩,⟨(R Z2855 u120 120),Z6260,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u26 Z478 26),Z4130,(R Z7107 u92 92),(R u26 Z478 26)⟩,⟨(R u26 Z1297 26),(R Z4900 u72 72),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2182,(R Z5840 u120 120),Z2182,Z2182⟩,⟨Z3124,(R Z6490 u92 92),Z3124,Z3124⟩⟩,⟨⟨Z722,Z4340,(R Z7234 u92 92),Z722⟩,⟨Z1509,Z5200,Z1509,Z1509⟩,⟨Z2387,Z6003,Z2387,Z2387⟩,⟨(R u127 Z3263 127),Z6626,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z952,Z4630,Z7587,Z952⟩,⟨(R Z1813 u100 100),Z5356,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z6124 u92 92),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3578,Z6784,Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3595,Z6811,(R u1 Z5 1)⟩,⟨Z966,(R Z4640 u120 120),Z7598,Z966⟩,⟨(R u36 Z1821 36),Z5368,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2594,Z6131,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z221 65),Z3827,Z6960,(R u65 Z221 65)⟩,⟨(R u118 Z1112 118),(R (R Z4781 u72 72) u120 120),Z7744,(R u118 Z1112 118)⟩,⟨(R u36 Z2036 36),Z5649,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u49 Z2920 49),Z6272,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u76 Z496 76),Z4144,(R Z7112 u92 92),(R u76 Z496 76)⟩,⟨(R u26 Z1302 26),Z5058,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R Z2210 u44 44),Z5846,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3152 127),Z6496,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4352,Z7240,(R u15 Z731 15)⟩,⟨Z1514,(R Z5205 u120 120),Z1514,Z1514⟩,⟨(R u102 Z2392 102),Z6018,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u63 Z3268 63),Z6632,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3649,Z6838,(R u65 Z31 65)⟩,⟨Z985,Z4672,(R Z7643 u92 92),Z985⟩,⟨Z1897,Z5408,Z1897,Z1897⟩,⟨(R u36 Z2664 36),Z6160,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R Z273 u38 38),Z3875,Z6992,(R Z273 u38 38)⟩,⟨(R Z1180 u88 88),(R Z4802 u72 72),Z7778,(R Z1180 u88 88)⟩,⟨Z2105,Z5704,Z2105,Z2105⟩,⟨(R u26 Z2984 26),Z6322,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4184,Z7134,(R u108 (R u76 Z595 76) 108)⟩,⟨(R Z1389 u92 92),Z5086,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z5863 u120 120),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R Z3203 u54 54),Z6535,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u79 Z751 79),Z4444,Z7265,(R u79 Z751 79)⟩,⟨Z1546,Z5254,Z1546,Z1546⟩,⟨(R Z2477 u44 44),Z6043,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3320,Z6672,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3699,Z6870,(R u65 Z64 65)⟩,⟨Z1023,(R Z4710 u120 120),(R Z7675 u92 92),Z1023⟩,⟨(R u102 Z1959 102),Z5457,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6198,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u79 Z341 79),(R Z3988 u72 72),Z7040,(R u79 Z341 79)⟩,⟨(R u24 Z1197 24),(R Z4854 u72 72),Z7827,(R u24 Z1197 24)⟩,⟨Z2141,(R Z5747 u120 120),Z2141,Z2141⟩,⟨(R u63 Z3025 63),Z6416,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4242 u120 120),Z7159,(R u79 Z657 79)⟩,⟨Z1468,Z5147,Z1468,Z1468⟩,⟨Z2343,Z5954,Z2343,Z2343⟩,⟨(R u63 Z3232 63),Z6567,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4490,Z7355,(R u79 (R u76 Z791 76) 79)⟩,⟨(R u24 Z1617 24),Z5296,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2525 113),Z6068,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3451,Z6724,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3742,Z6908,(R u65 Z118 65)⟩,⟨Z1075,(R Z4761 u72 72),Z7709,Z1075⟩,⟨Z2002,(R Z5506 u120 120),Z2002,Z2002⟩,⟨(R (R u118 Z2801 118) u120 120),Z6231,(R (R u118 Z2801 118) u120 120),(R (R u118 Z2801 118) u120 120)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4032 u72 72),(R Z7070 u92 92),(R u65 Z434 65)⟩,⟨(R Z1285 u90 90),(R Z4887 u72 72),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2170,Z5828,Z2170,Z2170⟩,⟨(R Z3095 u44 44),(R Z6460 u92 92),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z704,(R Z4304 u120 120),Z7216,Z704⟩,⟨Z1497,Z5186,Z1497,Z1497⟩,⟨(R Z2370 u38 38),Z5987,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3252 127),Z6600,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z913,Z4538,Z7446,Z913⟩,⟨(R u36 Z1726 36),Z5323,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u49 Z2543 49),Z6102,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3519,Z6753,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3615,(R Z6819 u92 92),(R u65 Z19 65)⟩,⟨(R u24 Z971 24),Z4650,Z7611,(R u24 Z971 24)⟩,⟨(R u36 Z1828 36),Z5392,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2621 113),Z6139,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3831,(R Z6972 u92 92),(R u65 Z232 65)⟩,⟨(R u118 Z1122 118),(R Z4786 u72 72),Z7751,(R u118 Z1122 118)⟩,⟨Z2040,Z5659,Z2040,Z2040⟩,⟨(R u113 Z2946 113),Z6290,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z510 u90 90),Z4160,Z7118,(R Z510 u90 90)⟩,⟨(R u26 Z1306 26),Z5066,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u108 Z2217 108),(R Z5850 u120 120),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3163 127),Z6506,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4360 u120 120),Z7245,(R u15 Z737 15)⟩,⟨(R u26 Z1518 26),Z5210,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2401,Z6027,Z2401,Z2401⟩,⟨(R u63 Z3272 63),Z6642,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3658,Z6844,(R u1 Z36 1)⟩,⟨(R u24 Z989 24),Z4680,(R Z7649 u92 92),(R u24 Z989 24)⟩,⟨(R u102 Z1905 102),(R Z5412 u120 120),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2682,Z6170,Z2682,Z2682⟩⟩,⟨⟨Z290,Z3879,Z7002,Z290⟩,⟨(R u24 Z1185 24),(R Z4809 u72 72),Z7784,(R u24 Z1185 24)⟩,⟨Z2110,Z5732,Z2110,Z2110⟩,⟨Z3002,Z6336,Z3002,Z3002⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4194,Z7139,(R u108 (R u76 Z606 76) 108)⟩,⟨(R u26 Z1395 26),(R Z5099 u120 120),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z5867 u120 120),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R u118 Z3212 118),Z6540,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u79 Z755 79),Z4456,Z7277,(R u79 Z755 79)⟩,⟨Z1550,Z5260,Z1550,Z1550⟩,⟨(R u108 Z2492 108),Z6052,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3352,Z6697,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3708,Z6882,(R u65 Z68 65)⟩,⟨Z1046,Z4720,(R Z7686 u92 92),Z1046⟩,⟨(R u118 (R u102 Z1964 102) 118),Z5462,(R u118 (R u102 Z1964 102) 118),(R u118 (R u102 Z1964 102) 118)⟩,⟨(R u113 Z2738 113),Z6204,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z349 u72 72),(R Z4000 u72 72),Z7044,(R Z349 u72 72)⟩,⟨(R u24 Z1201 24),(R Z4858 u72 72),Z7839,(R u24 Z1201 24)⟩,⟨Z2145,Z5752,Z2145,Z2145⟩,⟨(R u127 Z3050 127),Z6436,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z669,Z4252,Z7171,Z669⟩,⟨Z1473,(R Z5169 u120 120),Z1473,Z1473⟩,⟨Z2348,Z5960,Z2348,Z2348⟩,⟨(R u63 Z3237 63),Z6574,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4500,Z7387,(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1653 u88 88) u92 92),(R Z5304 u120 120),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u113 Z2529 113),Z6075,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3460,(R Z6736 u92 92),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3756,Z6913,(R u65 Z129 65)⟩,⟨(R u24 Z1079 24),(R (R Z4765 u72 72) u120 120),Z7717,(R u24 Z1079 24)⟩,⟨Z2010,Z5606,Z2010,Z2010⟩,⟨(R u63 Z2820 63),Z6244,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4040 u72 72) u120 120),Z7096,(R u65 Z446 65)⟩,⟨(R u26 Z1290 26),(R (R Z4891 u72 72) u120 120),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u108 Z2174 108),Z5833,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u108 Z3100 108),(R Z6467 u92 92),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z715,Z4312,Z7224,Z715⟩,⟨Z1502,(R Z5190 u120 120),Z1502,Z1502⟩,⟨Z2378,Z5992,Z2378,Z2378⟩,⟨(R u127 Z3256 127),Z6607,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z939,Z4548,Z7471,Z939⟩,⟨Z1765,Z5341,Z1765,Z1765⟩,⟨(R u49 Z2550 49),Z6107,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3545,Z6760,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R Z6826 u92 92),(R u65 Z23 65)⟩,⟨(R u24 Z976 24),Z4656,Z7629,(R u24 Z976 24)⟩,⟨(R u36 Z1837 36),Z5398,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2632 113),Z6144,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3860,(R Z6979 u92 92),(R u65 Z239 65)⟩,⟨(R u24 Z1133 24),(R Z4792 u72 72),Z7758,(R u24 Z1133 24)⟩,⟨Z2050,Z5688,Z2050,Z2050⟩,⟨(R u113 Z2955 113),(R Z6302 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4168,Z7122,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1341,Z5072,Z1341,Z1341⟩,⟨(R u108 Z2224 108),(R Z5854 u120 120),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3175,Z6519,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z743 79),Z4368,Z7251,(R u79 Z743 79)⟩,⟨Z1529,Z5220,Z1529,Z1529⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6032,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3293 127),Z6650,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3666,Z6850,(R u1 Z40 1)⟩,⟨Z1006,Z4690,(R Z7657 u92 92),Z1006⟩,⟨Z1923,Z5431,Z1923,Z1923⟩,⟨(R (R Z2696 u100 100) u120 120),Z6184,(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩⟩,⟨⟨(R Z294 u72 72),Z3883,Z7019,(R Z294 u72 72)⟩,⟨(R u24 Z1189 24),(R Z4827 u72 72),Z7795,(R u24 Z1189 24)⟩,⟨Z2125,Z5736,Z2125,Z2125⟩,⟨Z3012,(R Z6402 u92 92),Z3012,Z3012⟩⟩,⟨⟨(R u15 Z621 15),Z4210,Z7145,(R u15 Z621 15)⟩,⟨Z1401,Z5134,Z1401,Z1401⟩,⟨Z2300,(R Z5872 u120 120),Z2300,Z2300⟩,⟨(R u118 Z3217 118),Z6547,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u15 Z762 15),Z4466,Z7289,(R u15 Z762 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5265 u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2504,Z6058,Z2504,Z2504⟩,⟨Z3373,Z6707,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z87,Z3719,Z6894,Z87⟩,⟨Z1053,(R Z4728 u120 120),Z7693,Z1053⟩,⟨(R u118 (R u102 Z1969 102) 118),Z5490,(R u118 (R u102 Z1969 102) 118),(R u118 (R u102 Z1969 102) 118)⟩,⟨(R u113 Z2745 113),Z6210,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4008 u72 72),Z7049,(R u24 Z372 24)⟩,⟨Z1235,(R Z4879 u72 72),Z1235,Z1235⟩,⟨Z2155,(R Z5820 u120 120),Z2155,Z2155⟩,⟨(R u127 Z3061 127),Z6446,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z690,Z4268,Z7185,Z690⟩,⟨Z1481,(R Z5175 u120 120),Z1481,Z1481⟩,⟨Z2354,Z5966,Z2354,Z2354⟩,⟨(R u63 Z3241 63),Z6586,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4510,(R Z7423 u92 92),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5309,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2533 113),Z6087,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3491,Z6741,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3761,Z6925,(R Z162 u12 12)⟩,⟨(R u24 Z1088 24),(R Z4769 u72 72),Z7727,(R u24 Z1088 24)⟩,⟨Z2022,(R Z5635 u120 120),Z2022,Z2022⟩,⟨(R u127 Z2849 127),Z6252,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4122,Z7101,(R u65 Z452 65)⟩,⟨(R u26 Z1294 26),(R Z4896 u72 72),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u108 Z2178 108),Z5837,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u108 Z3111 108),(R Z6482 u92 92),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z719,Z4324,(R Z7230 u92 92),Z719⟩,⟨(R u26 Z1506 26),Z5195,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u102 Z2383 102),Z5999,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3260 127),Z6618,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z949,Z4624,(R Z7571 u92 92),Z949⟩,⟨Z1808,(R Z5349 u120 120),Z1808,Z1808⟩,⟨(R u113 Z2570 113),Z6118,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3572,Z6776,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3639,Z6832,(R u65 Z27 65)⟩,⟨(R u24 Z981 24),(R Z4662 u120 120),(R Z7636 u92 92),(R u24 Z981 24)⟩,⟨(R Z1892 u38 38),Z5402,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2636 113),Z6155,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3866,Z6985,(R Z269 u38 38)⟩,⟨Z1174,(R Z4797 u72 72),Z7769,Z1174⟩,⟨Z2084,Z5693,Z2084,Z2084⟩,⟨Z2965,Z6312,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z551 79),Z4174,Z7128,(R u79 Z551 79)⟩,⟨Z1366,Z5081,Z1366,Z1366⟩,⟨(R u108 Z2269 108),Z5858,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z3199 u54 54),Z6530,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u79 Z747 79),Z4428,Z7258,(R u79 Z747 79)⟩,⟨Z1536,(R Z5244 u120 120),Z1536,Z1536⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6038,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3300 127),Z6660,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3683,Z6863,(R u1 Z44 1)⟩,⟨(R Z1019 u88 88),(R Z4698 u120 120),(R Z7669 u92 92),(R Z1019 u88 88)⟩,⟨(R u102 Z1954 102),Z5441,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2700,Z6192,Z2700,Z2700⟩⟩,⟨⟨(R u15 Z315 15),(R Z3980 u72 72),Z7033,(R u15 Z315 15)⟩,⟨(R u24 Z1193 24),(R (R Z4846 u72 72) u120 120),Z7816,(R u24 Z1193 24)⟩,⟨Z2133,(R Z5740 u120 120),Z2133,Z2133⟩,⟨(R Z3016 u90 90),Z6408,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z646 79),Z4230,Z7152,(R u79 Z646 79)⟩,⟨(R u26 Z1409 26),Z5141,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2327,(R Z5907 u92 92),Z2327,Z2327⟩,⟨(R u118 Z3221 118),Z6558,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4482,(R Z7332 u92 92),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5289 u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2514 49),Z6063,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3395,(R Z6719 u92 92),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3733,Z6902,(R u1 Z104 1)⟩,⟨Z1070,(R Z4753 u72 72),Z7701,Z1070⟩,⟨Z1978,(R Z5496 u120 120),Z1978,Z1978⟩,⟨(R u118 (R u102 Z2796 102) 118),Z6220,(R u118 (R u102 Z2796 102) 118),(R u118 (R u102 Z2796 102) 118)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4024 u72 72),Z7057,(R u1 Z415 1)⟩,⟨Z1277,(R Z4883 u72 72),Z1277,Z1277⟩,⟨(R u108 Z2165 108),Z5824,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3071,(R Z6454 u92 92),Z3071,Z3071⟩⟩,⟨⟨Z695,Z4290,Z7195,Z695⟩,⟨Z1492,Z5182,Z1492,Z1492⟩,⟨Z2361,Z5979,Z2361,Z2361⟩,⟨(R u127 Z3248 127),Z6591,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z902,Z4528,Z7435,Z902⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5315,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2537 113),Z6092,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3500,Z6747,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z194,Z3765,Z6937,Z194⟩,⟨Z1108,(R Z4776 u72 72),Z7737,Z1108⟩,⟨Z2028,Z5639,Z2028,Z2028⟩,⟨(R u24 Z2866 24),Z6262,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R Z481 u12 12),Z4132,(R Z7108 u92 92),(R Z481 u12 12)⟩,⟨(R u26 Z1298 26),(R (R Z4901 u72 72) u120 120),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2187,Z5842,Z2187,Z2187⟩,⟨(R u63 Z3127 63),(R Z6491 u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z723,Z4342,(R Z7235 u92 92),Z723⟩,⟨Z1510,Z5201,Z1510,Z1510⟩,⟨(R u102 Z2388 102),Z6004,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3264,Z6627,Z3264,Z3264⟩⟩,⟨⟨Z960,Z4632,Z7588,Z960⟩,⟨(R Z1814 u100 100),(R Z5360 u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6126,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3579,Z6786,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3596,Z6815,(R u1 Z8 1)⟩,⟨Z967,Z4644,Z7602,Z967⟩,⟨(R u36 Z1822 36),Z5369,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2597 49),Z6132,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3828,Z6964,(R u65 Z225 65)⟩,⟨Z1119,(R Z4782 u72 72),Z7747,Z1119⟩,⟨(R u36 Z2037 36),(R Z5650 u120 120),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u49 Z2932 49),Z6278,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u76 Z498 76),Z4146,(R Z7114 u92 92),(R u76 Z498 76)⟩,⟨(R u26 Z1303 26),Z5060,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R Z2211 u44 44),(R Z5847 u120 120),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3153 127),Z6500,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4354,Z7241,(R u15 Z732 15)⟩,⟨Z1515,Z5206,Z1515,Z1515⟩,⟨Z2393,Z6019,Z2393,Z2393⟩,⟨(R u63 Z3269 63),Z6638,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3651,Z6839,(R u65 Z32 65)⟩,⟨Z986,Z4674,(R Z7645 u92 92),Z986⟩,⟨(R u102 Z1899 102),(R Z5409 u120 120),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2665,Z6166,Z2665,Z2665⟩⟩,⟨⟨Z281,Z3876,Z6994,Z281⟩,⟨Z1181,(R Z4806 u72 72),Z7779,Z1181⟩,⟨Z2107,(R Z5706 u120 120),Z2107,Z2107⟩,⟨Z2992,Z6323,Z2992,Z2992⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4186,Z7136,(R u108 (R u76 Z600 76) 108)⟩,⟨(R Z1390 u92 92),Z5087,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5864,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u118 Z3208 118),Z6536,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u79 Z752 79),Z4448,Z7269,(R u79 Z752 79)⟩,⟨(R Z1547 u90 90),(R Z5255 u120 120),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2478,Z6044,Z2478,Z2478⟩,⟨Z3324,Z6690,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3701,Z6873,(R u65 Z65 65)⟩,⟨Z1025,(R Z4712 u120 120),(R Z7677 u92 92),Z1025⟩,⟨(R u118 (R u102 Z1960 102) 118),Z5458,(R u118 (R u102 Z1960 102) 118),(R u118 (R u102 Z1960 102) 118)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6200,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u79 Z343 79),(R Z3990 u72 72),(R Z7041 u92 92),(R u79 Z343 79)⟩,⟨(R u24 Z1198 24),(R Z4855 u72 72),Z7829,(R u24 Z1198 24)⟩,⟨Z2142,Z5749,Z2142,Z2142⟩,⟨(R u63 Z3037 63),Z6420,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4246,Z7162,(R u79 Z658 79)⟩,⟨Z1469,Z5166,Z1469,Z1469⟩,⟨Z2344,Z5955,Z2344,Z2344⟩,⟨(R u63 Z3233 63),Z6568,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z794 79),Z4492,Z7356,(R u79 Z794 79)⟩,⟨(R u24 Z1623 24),Z5297,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u113 Z2526 113),Z6070,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3452,Z6728,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3745,Z6909,(R u65 Z126 65)⟩,⟨Z1076,(R Z4762 u72 72),Z7712,Z1076⟩,⟨Z2004,(R Z5507 u120 120),Z2004,Z2004⟩,⟨Z2806,Z6232,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z437 65),(R Z4034 u72 72),Z7071,(R u65 Z437 65)⟩,⟨(R Z1286 u90 90),(R Z4888 u72 72),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2171,Z5830,Z2171,Z2171⟩,⟨(R Z3096 u44 44),(R Z6463 u92 92),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z705,Z4306,Z7217,Z705⟩,⟨Z1499,(R Z5187 u120 120),Z1499,Z1499⟩,⟨(R Z2373 u38 38),Z5988,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3253 127),Z6602,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z914 u90 90),Z4540,Z7450,(R Z914 u90 90)⟩,⟨(R Z1737 u38 38),(R Z5324 u120 120),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2544 49),Z6103,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3521,Z6754,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3616,(R Z6820 u92 92),(R u65 Z20 65)⟩,⟨Z972,Z4652,Z7615,Z972⟩,⟨(R u36 Z1830 36),Z5393,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2622 113),Z6140,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3854,(R Z6973 u92 92),(R u65 Z233 65)⟩,⟨(R Z1123 u88 88),(R Z4787 u72 72),Z7753,(R Z1123 u88 88)⟩,⟨(R u36 Z2047 36),(R Z5660 u120 120),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u113 Z2947 113),Z6291,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z512,Z4162,Z7119,Z512⟩,⟨(R u26 Z1307 26),Z5069,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u108 Z2218 108),(R Z5851 u120 120),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3164 127),Z6507,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4362,Z7247,(R u15 Z739 15)⟩,⟨(R u26 Z1519 26),Z5211,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6028,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3273 63),Z6643,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3661,Z6845,(R u1 Z37 1)⟩,⟨Z990,(R Z4682 u120 120),(R Z7651 u92 92),Z990⟩,⟨(R u102 Z1906 102),Z5414,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2688,Z6172,Z2688,Z2688⟩⟩,⟨⟨(R u102 Z291 102),Z3880,Z7006,(R u102 Z291 102)⟩,⟨(R u24 Z1186 24),(R (R Z4810 u72 72) u120 120),Z7786,(R u24 Z1186 24)⟩,⟨Z2115,Z5733,Z2115,Z2115⟩,⟨Z3003,Z6338,Z3003,Z3003⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),Z4204,Z7141,(R u108 (R u76 Z609 76) 108)⟩,⟨(R u26 Z1396 26),Z5101,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5868,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u118 Z3214 118),Z6542,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4458 u120 120),Z7279,(R u79 Z757 79)⟩,⟨(R Z1551 u90 90),Z5261,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u108 Z2493 108),(R Z6054 u92 92),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3353,Z6699,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3710,Z6884,(R u65 Z69 65)⟩,⟨Z1048,(R Z4722 u120 120),Z7688,Z1048⟩,⟨(R u102 Z1965 102),Z5463,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u113 Z2739 113),Z6206,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4002 u72 72),Z7045,(R u24 Z365 24)⟩,⟨(R u24 Z1202 24),(R Z4876 u72 72),Z7841,(R u24 Z1202 24)⟩,⟨Z2146,Z5817,Z2146,Z2146⟩,⟨(R u127 Z3051 127),Z6438,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z671,Z4254,(R Z7176 u92 92),Z671⟩,⟨Z1478,Z5172,Z1478,Z1478⟩,⟨Z2349,Z5962,Z2349,Z2349⟩,⟨(R u63 Z3238 63),Z6575,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4502 u120 120),Z7396,(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1656 u88 88),Z5306,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2530 113),Z6076,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3465,Z6737,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3758,Z6914,(R u65 Z130 65)⟩,⟨Z1082,(R Z4766 u72 72),Z7719,Z1082⟩,⟨Z2015,Z5607,Z2015,Z2015⟩,⟨(R u63 Z2826 63),(R Z6246 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4044 u72 72),Z7097,(R u65 Z447 65)⟩,⟨(R u26 Z1291 26),(R Z4893 u72 72),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u108 Z2175 108),Z5834,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u108 Z3105 108),(R Z6468 u92 92),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z716,Z4318,Z7226,Z716⟩,⟨Z1503,(R Z5191 u120 120),Z1503,Z1503⟩,⟨(R u102 Z2379 102),Z5994,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3257 127),Z6608,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z940,Z4550,Z7485,Z940⟩,⟨(R u36 Z1770 36),Z5345,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2551 49),Z6108,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3546,Z6761,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,(R Z6828 u92 92),(R u65 Z24 65)⟩,⟨(R u24 Z977 24),Z4657,Z7631,(R u24 Z977 24)⟩,⟨(R (R u36 Z1843 36) u44 44),Z5399,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R u113 Z2633 113),Z6146,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z244,Z3861,(R Z6981 u92 92),Z244⟩,⟨Z1167,(R Z4793 u72 72),Z7763,Z1167⟩,⟨(R u102 Z2058 102),Z5689,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u113 Z2956 113),(R Z6304 u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4169,Z7124,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1343,Z5073,Z1343,Z1343⟩,⟨Z2229,Z5855,Z2229,Z2229⟩,⟨Z3177,Z6520,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z744 79),Z4422,Z7254,(R u79 Z744 79)⟩,⟨Z1530,Z5221,Z1530,Z1530⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6034,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3294 127),Z6651,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3668,Z6852,(R u1 Z41 1)⟩,⟨Z1012,Z4692,(R Z7659 u92 92),Z1012⟩,⟨(R u102 Z1951 102),Z5432,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R Z2697 u100 100),(R Z6186 u92 92),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z300,Z3885,Z7021,Z300⟩,⟨(R u24 Z1190 24),(R (R Z4835 u72 72) u120 120),Z7802,(R u24 Z1190 24)⟩,⟨Z2128,Z5737,Z2128,Z2128⟩,⟨(R Z3013 u90 90),(R Z6404 u92 92),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z622 15),Z4212,Z7146,(R u15 Z622 15)⟩,⟨Z1403,(R Z5135 u120 120),Z1403,Z1403⟩,⟨Z2301,Z5883,Z2301,Z2301⟩,⟨(R u118 Z3218 118),Z6548,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u15 Z766 15),Z4468,Z7291,(R u15 Z766 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5266,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2509 49),Z6059,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3375,Z6708,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z88,Z3721,Z6895,Z88⟩,⟨Z1057,Z4732,Z7694,Z1057⟩,⟨(R u118 (R u102 Z1970 102) 118),(R Z5491 u120 120),(R u118 (R u102 Z1970 102) 118),(R u118 (R u102 Z1970 102) 118)⟩,⟨(R u118 (R u102 Z2787 102) 118),Z6212,(R u118 (R u102 Z2787 102) 118),(R u118 (R u102 Z2787 102) 118)⟩⟩,⟨⟨Z375,(R Z4018 u72 72),Z7050,Z375⟩,⟨(R u26 Z1236 26),(R (R Z4880 u72 72) u120 120),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2156,Z5821,Z2156,Z2156⟩,⟨(R u127 Z3062 127),Z6448,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z691,Z4270,(R Z7190 u92 92),Z691⟩,⟨Z1482,Z5177,Z1482,Z1482⟩,⟨Z2355,Z5968,Z2355,Z2355⟩,⟨(R u63 Z3242 63),Z6587,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z864,Z4512,(R Z7427 u92 92),Z864⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5310 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2534 113),Z6088,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3495,Z6742,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3762,(R Z6934 u92 92),(R u76 Z175 76)⟩,⟨(R u24 Z1090 24),(R Z4771 u72 72),Z7729,(R u24 Z1090 24)⟩,⟨Z2024,Z5636,Z2024,Z2024⟩,⟨(R u127 Z2850 127),Z6254,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z455,Z4124,Z7104,Z455⟩,⟨(R u26 Z1295 26),(R Z4897 u72 72),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2179,Z5838,Z2179,Z2179⟩,⟨(R u108 Z3114 108),(R Z6483 u92 92),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z720,Z4326,(R Z7231 u92 92),Z720⟩,⟨(R u26 Z1507 26),Z5196,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2384,Z6000,Z2384,Z2384⟩,⟨(R u127 Z3261 127),Z6619,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z950,Z4626,(R Z7577 u92 92),Z950⟩,⟨Z1810,Z5350,Z1810,Z1810⟩,⟨(R u113 Z2571 113),Z6120,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3574,Z6782,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3641,Z6833,(R u65 Z28 65)⟩,⟨(R u24 Z982 24),(R Z4664 u120 120),(R Z7639 u92 92),(R u24 Z982 24)⟩,⟨(R Z1893 u38 38),Z5403,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2645,Z6156,Z2645,Z2645⟩⟩,⟨⟨(R Z270 u38 38),Z3868,Z6988,(R Z270 u38 38)⟩,⟨(R Z1176 u88 88),(R Z4798 u72 72),Z7770,(R Z1176 u88 88)⟩,⟨Z2095,Z5694,Z2095,Z2095⟩,⟨Z2977,Z6314,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z555 79),Z4176,Z7130,(R u79 Z555 79)⟩,⟨Z1381,Z5083,Z1381,Z1381⟩,⟨(R u108 Z2271 108),Z5859,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3200,Z6531,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z748 79),Z4438,Z7261,(R u79 Z748 79)⟩,⟨Z1540,Z5245,Z1540,Z1540⟩,⟨Z2454,Z6039,Z2454,Z2454⟩,⟨(R Z3316 u120 120),Z6663,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3684,Z6865,(R u1 Z45 1)⟩,⟨(R Z1020 u92 92),(R Z4700 u120 120),(R Z7670 u92 92),(R Z1020 u92 92)⟩,⟨(R u118 (R u102 Z1956 102) 118),Z5443,(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,⟨(R u49 Z2717 49),Z6194,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u15 Z318 15),(R Z3982 u72 72),Z7035,(R u15 Z318 15)⟩,⟨(R u24 Z1194 24),(R Z4851 u72 72),Z7819,(R u24 Z1194 24)⟩,⟨Z2134,Z5743,Z2134,Z2134⟩,⟨(R Z3017 u90 90),Z6410,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u79 Z647 79),Z4232,Z7154,(R u79 Z647 79)⟩,⟨Z1412,Z5143,Z1412,Z1412⟩,⟨Z2331,Z5911,Z2331,Z2331⟩,⟨Z3222,Z6559,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z787 79),Z4484,(R Z7336 u92 92),(R u79 Z787 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5293,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2515 49),Z6064,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3397,Z6720,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3735,(R Z6905 u92 92),(R u65 Z115 65)⟩,⟨Z1071,(R Z4756 u72 72),Z7702,Z1071⟩,⟨Z1983,Z5499,Z1983,Z1983⟩,⟨(R u118 Z2797 118),Z6222,(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4026 u72 72),Z7058,(R u1 Z421 1)⟩,⟨Z1280,(R Z4884 u72 72),Z1280,Z1280⟩,⟨(R u108 Z2166 108),(R Z5825 u120 120),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3086,(R Z6455 u92 92),Z3086,Z3086⟩⟩,⟨⟨Z697,Z4292,Z7199,Z697⟩,⟨Z1494,Z5183,Z1494,Z1494⟩,⟨Z2364,Z5980,Z2364,Z2364⟩,⟨(R u127 Z3249 127),Z6592,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z903,Z4530,Z7437,Z903⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5316,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2538 113),Z6098,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3501,Z6748,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3808,Z6939,(R u1 Z200 1)⟩,⟨(R u118 Z1109 118),(R Z4777 u72 72),Z7738,(R u118 Z1109 118)⟩,⟨Z2029,(R Z5640 u120 120),Z2029,Z2029⟩,⟨(R u24 Z2878 24),Z6264,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u76 Z486 76),Z4138,(R Z7109 u92 92),(R u76 Z486 76)⟩,⟨(R u26 Z1299 26),(R (R Z4902 u72 72) u120 120),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2189,Z5843,Z2189,Z2189⟩,⟨(R u63 Z3128 63),(R Z6492 u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4344,(R Z7237 u92 92),(R u15 Z727 15)⟩,⟨(R u26 Z1511 26),Z5202,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u102 Z2389 102),Z6008,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3265 63),Z6628,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z961,Z4634,Z7590,Z961⟩,⟨(R Z1815 u100 100),Z5365,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2575 113),Z6127,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3589,Z6790,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3613,Z6817,(R u1 Z9 1)⟩,⟨Z969,Z4646,Z7604,Z969⟩,⟨(R u36 Z1824 36),(R Z5370 u120 120),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u49 Z2598 49),Z6135,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3829,Z6970,(R u65 Z226 65)⟩,⟨(R u118 Z1120 118),(R Z4783 u72 72),Z7748,(R u118 Z1120 118)⟩,⟨Z2038,Z5656,Z2038,Z2038⟩,⟨(R u113 Z2940 113),Z6280,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u76 Z500 76),Z4148,(R Z7115 u92 92),(R u76 Z500 76)⟩,⟨(R u26 Z1304 26),Z5061,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R Z2212 u44 44),Z5848,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3154 127),Z6503,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4356,Z7242,(R u15 Z734 15)⟩,⟨Z1516,Z5207,Z1516,Z1516⟩,⟨(R u102 Z2394 102),Z6020,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3270 63),Z6639,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3652,Z6841,(R u65 Z34 65)⟩,⟨(R u24 Z987 24),Z4676,(R Z7646 u92 92),(R u24 Z987 24)⟩,⟨(R u102 Z1900 102),Z5410,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u36 Z2666 36),Z6167,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u102 Z282 102),Z3877,Z6997,(R u102 Z282 102)⟩,⟨(R u24 Z1183 24),(R Z4807 u72 72),Z7781,(R u24 Z1183 24)⟩,⟨Z2108,Z5725,Z2108,Z2108⟩,⟨Z2994,Z6328,Z2994,Z2994⟩⟩,⟨⟨(R u76 Z602 76),Z4188,Z7137,(R u76 Z602 76)⟩,⟨(R Z1392 u92 92),Z5091,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u108 Z2280 108),Z5865,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3210,Z6538,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z753 79),Z4450,Z7274,(R u79 Z753 79)⟩,⟨(R Z1548 u90 90),Z5256,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R Z2479 u44 44),Z6050,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3326,Z6691,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3703,Z6878,(R u65 Z66 65)⟩,⟨Z1026,Z4716,(R Z7682 u92 92),Z1026⟩,⟨(R u118 (R u102 Z1962 102) 118),Z5460,(R u118 (R u102 Z1962 102) 118),(R u118 (R u102 Z1962 102) 118)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6202,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u79 Z344 79),(R Z3992 u72 72),Z7042,(R u79 Z344 79)⟩,⟨(R u24 Z1199 24),(R (R Z4856 u72 72) u120 120),Z7831,(R u24 Z1199 24)⟩,⟨Z2143,(R Z5750 u120 120),Z2143,Z2143⟩,⟨(R u127 Z3045 127),Z6423,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4248,Z7167,(R u79 Z659 79)⟩,⟨Z1470,Z5167,Z1470,Z1470⟩,⟨Z2345,Z5956,Z2345,Z2345⟩,⟨(R u63 Z3234 63),Z6571,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4494,Z7361,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u24 Z1624 24),(R Z5300 u120 120),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u113 Z2527 113),Z6071,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3456,Z6731,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3746,Z6910,(R u65 Z127 65)⟩,⟨(R u24 Z1077 24),(R Z4763 u72 72),Z7714,(R u24 Z1077 24)⟩,⟨Z2007,Z5601,Z2007,Z2007⟩,⟨(R u63 Z2814 63),Z6234,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4036 u72 72),Z7081,(R u65 Z440 65)⟩,⟨Z1287,(R Z4889 u72 72),Z1287,Z1287⟩,⟨Z2172,Z5831,Z2172,Z2172⟩,⟨(R Z3097 u44 44),(R Z6464 u92 92),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z708,Z4308,Z7218,Z708⟩,⟨Z1500,Z5188,Z1500,Z1500⟩,⟨(R u102 Z2376 102),Z5990,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3254 127),Z6603,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z915 u90 90),(R Z4542 u120 120),Z7454,(R Z915 u90 90)⟩,⟨(R u102 Z1756 102),Z5325,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2545 49),Z6104,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3524,Z6755,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3618,(R Z6822 u92 92),(R u65 Z21 65)⟩,⟨Z974,Z4653,Z7617,Z974⟩,⟨(R u36 Z1831 36),(R Z5394 u120 120),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2623 113),Z6142,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3858,(R Z6975 u92 92),(R u65 Z237 65)⟩,⟨Z1129,(R Z4788 u72 72),Z7755,Z1129⟩,⟨(R u36 Z2048 36),Z5662,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u113 Z2952 113),Z6292,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z531 15),Z4164,Z7120,(R u15 Z531 15)⟩,⟨(R u26 Z1308 26),(R Z5070 u120 120),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u108 Z2219 108),Z5852,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3165 127),Z6508,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4364,Z7248,(R u15 Z741 15)⟩,⟨Z1520,Z5218,Z1520,Z1520⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6030,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3274 63),Z6644,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3663,Z6847,(R u1 Z38 1)⟩,⟨Z999,(R Z4684 u120 120),(R Z7653 u92 92),Z999⟩,⟨(R u102 Z1907 102),(R Z5415 u120 120),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R (R Z2694 u100 100) u120 120),Z6174,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩⟩,⟨⟨(R u102 Z292 102),Z3881,Z7016,(R u102 Z292 102)⟩,⟨(R u24 Z1187 24),(R Z4811 u72 72),Z7791,(R u24 Z1187 24)⟩,⟨Z2116,Z5734,Z2116,Z2116⟩,⟨Z3005,Z6339,Z3005,Z3005⟩⟩,⟨⟨(R (R u76 Z612 76) u92 92),Z4206,Z7142,(R (R u76 Z612 76) u92 92)⟩,⟨(R u26 Z1398 26),Z5127,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z5870 u120 120),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3215,Z6543,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z760 15),(R Z4460 u120 120),Z7282,(R u15 Z760 15)⟩,⟨(R Z1552 u90 90),Z5262,(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u108 Z2497 108),(R Z6055 u92 92),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3357,Z6700,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3716,(R Z6889 u92 92),(R u65 Z70 65)⟩,⟨Z1051,(R Z4724 u120 120),Z7690,Z1051⟩,⟨(R u118 (R u102 Z1966 102) 118),(R Z5485 u120 120),(R u118 (R u102 Z1966 102) 118),(R u118 (R u102 Z1966 102) 118)⟩,⟨(R u113 Z2743 113),Z6207,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z366,(R Z4004 u72 72),Z7046,Z366⟩,⟨(R u24 Z1203 24),(R Z4877 u72 72),Z7850,(R u24 Z1203 24)⟩,⟨Z2153,Z5818,Z2153,Z2153⟩,⟨(R u127 Z3056 127),Z6439,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z688,Z4256,Z7177,Z688⟩,⟨Z1479,Z5173,Z1479,Z1479⟩,⟨Z2351,Z5963,Z2351,Z2351⟩,⟨(R u63 Z3239 63),Z6576,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4504 u120 120),Z7412,(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z5307 u120 120),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2531 113),Z6079,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3467,Z6738,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z139,Z3759,Z6916,Z139⟩,⟨Z1084,(R Z4767 u72 72),Z7720,Z1084⟩,⟨Z2016,Z5633,Z2016,Z2016⟩,⟨(R u127 Z2846 127),(R Z6248 u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4046 u72 72),Z7098,(R u65 Z449 65)⟩,⟨(R u26 Z1292 26),(R Z4894 u72 72),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u108 Z2176 108),(R Z5835 u120 120),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3108,(R Z6472 u92 92),Z3108,Z3108⟩⟩,⟨⟨Z717,Z4320,(R Z7227 u92 92),Z717⟩,⟨Z1504,Z5192,Z1504,Z1504⟩,⟨Z2380,Z5996,Z2380,Z2380⟩,⟨(R u127 Z3258 127),Z6615,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z941,Z4552,(R Z7567 u92 92),Z941⟩,⟨Z1783,Z5347,Z1783,Z1783⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6110,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3547,Z6763,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3635,Z6829,(R u65 Z25 65)⟩,⟨Z978,Z4658,(R Z7633 u92 92),Z978⟩,⟨Z1871,(R Z5400 u120 120),Z1871,Z1871⟩,⟨(R u113 Z2634 113),Z6147,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z247,Z3863,Z6982,Z247⟩,⟨Z1168,(R Z4795 u72 72),Z7765,Z1168⟩,⟨(R (R (R Z2081 u72 72) u100 100) u120 120),(R Z5690 u120 120),(R (R (R Z2081 u72 72) u100 100) u120 120),(R (R (R Z2081 u72 72) u100 100) u120 120)⟩,⟨(R u113 Z2958 113),Z6306,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4170,Z7125,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1357,Z5075,Z1357,Z1357⟩,⟨Z2230,Z5856,Z2230,Z2230⟩,⟨Z3196,Z6522,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z745 79),Z4424,Z7256,(R u79 Z745 79)⟩,⟨Z1534,Z5236,Z1534,Z1534⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6035,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3296 127),Z6652,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3670,Z6853,(R u1 Z42 1)⟩,⟨(R (R Z1017 u88 88) u92 92),Z4694,(R Z7666 u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨(R u102 Z1952 102),Z5436,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R (R Z2698 u100 100) u120 120),(R Z6188 u92 92),(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩⟩,⟨⟨(R u15 Z308 15),Z3886,Z7023,(R u15 Z308 15)⟩,⟨(R u24 Z1191 24),(R Z4836 u72 72),Z7804,(R u24 Z1191 24)⟩,⟨Z2130,Z5738,Z2130,Z2130⟩,⟨(R Z3014 u90 90),Z6406,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u15 Z634 15),Z4224,Z7149,(R u15 Z634 15)⟩,⟨(R u26 Z1405 26),Z5137,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2318,Z5902,Z2318,Z2318⟩,⟨Z3219,Z6555,Z3219,Z3219⟩⟩,⟨⟨(R u15 Z767 15),Z4470,Z7321,(R u15 Z767 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5267,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2510 49),Z6060,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3378,Z6714,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3722,Z6898,(R u1 Z91 1)⟩,⟨Z1058,(R Z4751 u72 72),Z7696,Z1058⟩,⟨(R u102 Z1972 102),Z5493,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u118 Z2788 118),Z6218,(R u118 Z2788 118),(R u118 Z2788 118)⟩⟩,⟨⟨Z406,(R Z4020 u72 72),Z7052,Z406⟩,⟨Z1273,(R Z4881 u72 72),Z1273,Z1273⟩,⟨(R Z2159 u44 44),Z5822,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3063 127),(R Z6450 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z692,Z4272,Z7191,Z692⟩,⟨Z1490,Z5178,Z1490,Z1490⟩,⟨Z2358,Z5970,Z2358,Z2358⟩,⟨(R u63 Z3244 63),Z6588,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u26 Z875 26),Z4522,(R Z7433 u92 92),(R u26 Z875 26)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5311 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2535 113),Z6090,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3496,Z6744,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3763,Z6935,(R u76 Z181 76)⟩,⟨Z1093,(R Z4772 u72 72),Z7731,Z1093⟩,⟨Z2025,Z5637,Z2025,Z2025⟩,⟨(R u127 Z2852 127),Z6256,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z459,Z4128,Z7106,Z459⟩,⟨(R u26 Z1296 26),(R (R Z4898 u72 72) u120 120),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2181,Z5839,Z2181,Z2181⟩,⟨(R Z3119 u92 92),(R Z6484 u92 92),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z721,Z4328,(R Z7232 u92 92),Z721⟩,⟨Z1508,Z5197,Z1508,Z1508⟩,⟨(R u102 Z2385 102),Z6002,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨(R u127 Z3262 127),Z6620,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z951,Z4628,Z7581,Z951⟩,⟨(R Z1812 u100 100),Z5352,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6122 u92 92),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3575,Z6783,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3642,Z6835,(R u65 Z29 65)⟩,⟨(R u24 Z983 24),Z4668,(R Z7640 u92 92),(R u24 Z983 24)⟩,⟨(R Z1894 u38 38),Z5404,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2647,Z6158,Z2647,Z2647⟩⟩,⟨⟨(R Z271 u38 38),Z3873,Z6989,(R Z271 u38 38)⟩,⟨(R Z1177 u88 88),(R Z4800 u72 72),Z7775,(R Z1177 u88 88)⟩,⟨Z2096,Z5701,Z2096,Z2096⟩,⟨(R u26 Z2978 26),Z6318,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4178 u120 120),Z7131,(R u79 Z557 79)⟩,⟨Z1382,Z5084,Z1382,Z1382⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z5860 u120 120),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R Z3201 u54 54),Z6532,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 Z749 79),Z4440,Z7262,(R u79 Z749 79)⟩,⟨Z1541,Z5247,Z1541,Z1541⟩,⟨(R Z2475 u44 44),Z6040,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3317,Z6664,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3686,Z6866,(R u65 Z62 65)⟩,⟨(R (R Z1021 u88 88) u92 92),Z4706,(R Z7672 u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u102 Z1957 102),Z5447,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u49 Z2719 49),Z6195,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z320 15),(R Z3984 u72 72),Z7037,(R u15 Z320 15)⟩,⟨(R u24 Z1195 24),(R Z4852 u72 72),Z7820,(R u24 Z1195 24)⟩,⟨Z2135,(R Z5744 u120 120),Z2135,Z2135⟩,⟨Z3018,Z6412,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z648 79),Z4236,Z7155,(R u79 Z648 79)⟩,⟨Z1447,Z5144,Z1447,Z1447⟩,⟨Z2338,Z5915,Z2338,Z2338⟩,⟨(R u118 Z3223 118),Z6560,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨(R u79 Z788 79),Z4486,(R Z7340 u92 92),(R u79 Z788 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5294,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2518 49),Z6066,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3412,Z6721,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3737,Z6906,(R u65 Z116 65)⟩,⟨Z1072,(R Z4757 u72 72),Z7704,Z1072⟩,⟨Z1989,Z5502,Z1989,Z1989⟩,⟨(R u118 (R u102 Z2798 102) 118),Z6224,(R u118 (R u102 Z2798 102) 118),(R u118 (R u102 Z2798 102) 118)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4028 u72 72),Z7062,(R u1 Z424 1)⟩,⟨(R Z1282 u90 90),(R Z4885 u72 72),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2168,Z5826,Z2168,Z2168⟩,⟨(R Z3092 u44 44),(R Z6456 u92 92),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z702,Z4296,Z7201,Z702⟩,⟨Z1495,(R Z5184 u120 120),Z1495,Z1495⟩,⟨Z2367,(R Z5982 u92 92),Z2367,Z2367⟩,⟨(R u127 Z3250 127),Z6598,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z911 u90 90),Z4532,Z7441,(R Z911 u90 90)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5320,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2540 113),Z6099,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3505,Z6751,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3823,Z6943,(R u1 Z201 1)⟩,⟨Z1110,(R Z4778 u72 72),Z7740,Z1110⟩,⟨Z2030,Z5643,Z2030,Z2030⟩,⟨(R Z2880 u54 54),Z6267,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u76 Z489 76),Z4140,(R Z7110 u92 92),(R u76 Z489 76)⟩,⟨(R u26 Z1300 26),(R Z4903 u72 72),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2203,(R Z5844 u120 120),Z2203,Z2203⟩,⟨(R u63 Z3140 63),Z6494,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4348,Z7238,(R u15 Z728 15)⟩,⟨(R u26 Z1512 26),Z5203,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2390,Z6015,Z2390,Z2390⟩,⟨(R u63 Z3266 63),Z6630,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z964,Z4636,Z7594,Z964⟩,⟨Z1817,Z5366,Z1817,Z1817⟩,⟨(R u113 Z2576 113),Z6128,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3591,Z6808,Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38283 ok38283)
